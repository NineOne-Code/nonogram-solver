import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';
import { solveByDecimation } from './decimation.mjs';
import { solveLarge } from './large.mjs';
import { solveWithLearning } from './learning.mjs';

// Number of compatible arrangements of the first p cells using the first g clues.
function prefixes(cells, groups) {
  const n = cells.length;
  const stride = n + 1;
  const ways = new Float64Array(stride * (groups.length + 1));
  const blanks = new Int16Array(stride);
  ways[0] = 1;
  for (let p = 1; p <= n; p++) {
    blanks[p] = blanks[p - 1] + Number(cells[p - 1] === 1);
    ways[p] = cells[p - 1] === 2 ? 0 : ways[p - 1];
  }
  for (let g = 0; g < groups.length; g++) {
    const prev = g * stride, row = prev + stride, len = groups[g];
    for (let p = 1; p <= n; p++) {
      const start = p - len;
      let total = cells[p - 1] === 2 ? 0 : ways[row + p - 1];
      if (start >= 0 && blanks[p] === blanks[start] && cells[start - 1] !== 2) {
        total += ways[prev + Math.max(0, start - 1)];
      }
      ways[row + p] = total;
    }
  }
  return { ways, blanks };
}

// 0 = unknown, 1 = empty, 2 = painted. Return every forced value and a branching estimate.
function analyze(cells, groups) {
  const n = cells.length, k = groups.length, stride = n + 1;
  const { ways: left, blanks } = prefixes(cells, groups);
  const total = left[k * stride + n];
  if (!total) return null;
  const { ways: right } = prefixes(cells.slice().reverse(), groups.slice().reverse());
  const cover = new Int16Array(stride);
  for (let g = 0; g < k; g++) {
    const len = groups[g];
    for (let start = 0, end = len; end <= n; start++, end++) {
      if (blanks[start] !== blanks[end] || cells[start - 1] === 2 || cells[end] === 2) continue;
      if (left[g * stride + Math.max(0, start - 1)] &&
          right[(k - g - 1) * stride + Math.max(0, n - end - 1)]) {
        cover[start]++;
        cover[end]--;
      }
    }
  }
  const forced = new Uint8Array(n), probability = new Float64Array(n);
  let active = 0;
  for (let i = 0; i < n; i++) {
    active += cover[i];
    if (cells[i]) {
      forced[i] = cells[i];
      continue;
    }
    if (!active) {
      forced[i] = 1;
      continue;
    }
    let white = 0;
    for (let g = 0; g <= k; g++) {
      white += left[g * stride + i] * right[(k - g) * stride + n - i - 1];
    }
    if (!white) forced[i] = 2;
    else probability[i] = Math.max(0, Math.min(1, 1 - white / total));
  }
  return { forced, probability, total };
}

// Messages between crossing lines give the search a whole-board estimate. They only
// affect branching order; the exact line constraints still decide every forced move.
function estimate(lines, clues, height, grid, rounds, feedback, seed = 0, memory = {}) {
  const messages = memory.messages ?? [new Float64Array(grid.length), new Float64Array(grid.length)];
  if (seed && !memory.messages) {
    let state = seed;
    for (const channel of messages) {
      for (let cell = 0; cell < grid.length; cell++) {
        state ^= state << 13;
        state ^= state >>> 17;
        state ^= state << 5;
        channel[cell] = (state >>> 0) / 4294967296 - 0.5;
      }
    }
  }
  memory.messages = messages;
  const models = memory.models ?? clues.map((groups, line) => {
    // At a gap, white loops. Painting enters a fixed-length run. Its last cell
    // must transition through white before the next run can start.
    const empty = [0], paint = [-1];
    let gap = 0;
    for (const length of groups) {
      let at = gap;
      for (let j = 0; j < length; j++) {
        paint[at] = empty.length;
        at = paint[at];
        empty.push(-1);
        paint.push(-1);
      }
      gap = empty.length;
      empty[at] = gap;
      empty.push(gap);
      paint.push(-1);
    }
    const n = lines[line].length, states = empty.length;
    return { empty, paint, states, forward: new Float64Array((n + 1) * states),
      backward: new Float64Array((n + 1) * states), odds: new Float64Array(n) };
  });
  memory.models = models;
  const bounded = Boolean(memory.compact);
  const { field } = memory;
  const cap = field ? 29 : 8;
  for (let round = 0; round < rounds; round++) {
    for (let line = 0; line < lines.length; line++) {
      const cells = lines[line], dir = Number(line >= height);
      const { empty, paint, states, forward, backward, odds } = models[line];
      const last = states - 1;
      const slack = cells.length - Math.max(0, last - 1);
      forward.fill(0);
      forward[0] = 1;
      for (let i = 0; i < cells.length; i++) {
        const cell = cells[i], pos = i * states, next = pos + states;
        const incoming = messages[1 - dir][cell] + (field ? field[cell] : 0);
        const on = grid[cell] ? Number(grid[cell] === 2) : 1 / (1 + Math.exp(-feedback * incoming));
        odds[i] = on;
        let norm = 0;
        const from = bounded ? Math.max(0, i - slack) : 0;
        const to = bounded ? Math.min(last, i) : last;
        for (let s = from; s <= to; s++) {
          const f = forward[pos + s];
          if (empty[s] >= 0) {
            const v = f * (1 - on);
            forward[next + empty[s]] += v;
            norm += v;
          }
          if (paint[s] >= 0) {
            const v = f * on;
            forward[next + paint[s]] += v;
            norm += v;
          }
        }
        if (norm) for (let s = from; s <= Math.min(last, to + 1); s++) forward[next+s] /= norm;
      }
      const end = cells.length * states;
      backward[end+states-1] = 1;
      if (states > 1) backward[end+states-2] = 1;
      if (bounded) backward.fill(0, 0, end);
      for (let i = cells.length-1; i >= 0; i--) {
        const pos = i * states, next = pos + states, on = odds[i];
        let wb = 0, ww = 0, norm = 0;
        const from = bounded ? Math.max(0, i - slack) : 0;
        const to = bounded ? Math.min(last, i) : last;
        for (let s = from; s <= to; s++) {
          const e = empty[s] < 0 ? 0 : backward[next+empty[s]];
          const b = paint[s] < 0 ? 0 : backward[next+paint[s]];
          const f = forward[pos+s];
          ww += e*f;
          wb += b*f;
          const v = e*(1-on)+b*on;
          backward[pos+s] = v;
          norm += v;
        }
        if (norm) for (let s = from; s <= to; s++) backward[pos+s] /= norm;
        const value = Math.min(cap, Math.max(-cap, Math.log((wb+1e-75)/(ww+1e-75))));
        const cell = cells[i];
        messages[dir][cell] = field
          ? 0.38 * messages[dir][cell] + 0.62 * value
          : 0.5 * (messages[dir][cell] + value);
      }
    }
  }
  return messages[0].map((v,i) => v + messages[1][i]);
}

function solve(width, height, clues, budget, rounds, weight, feedback = 1) {
  const lines = clues.map((_, line) => {
    if (line < height) return Array.from({ length: width }, (_, x) => line * width + x);
    return Array.from({ length: height }, (_, y) => y * width + line - height);
  });
  const other = (line, cell) => line < height ? height + cell % width : Math.floor(cell / width);
  const cache = lines.map(() => new Map());
  let spent = 0, prior;

  function search(grid, state, pending) {
    const queued = new Set(pending);
    while (pending.length) {
      const line = pending.pop();
      queued.delete(line);
      const indices = lines[line];
      const values = Uint8Array.from(indices, i => grid[i]);
      const key = String.fromCharCode(...values);
      const memo = cache[line];
      let info = memo.get(key);
      if (info === undefined) {
        spent += values.length * (1 + clues[line].length);
        if (spent > budget) return null;
        info = analyze(values, clues[line]);
        if (memo.size >= 160) memo.clear();
        memo.set(key, info);
      } else spent += values.length;
      if (!info) return null;
      state[line] = info;
      for (let j = 0; j < indices.length; j++) {
        const i = indices[j], v = info.forced[j];
        if (!v || grid[i]) continue;
        grid[i] = v;
        const cross = other(line, i);
        if (!queued.has(cross)) {
          queued.add(cross);
          pending.push(cross);
        }
      }
    }
    if (!grid.includes(0)) return grid;
    if (!prior) prior = estimate(lines, clues, height, grid, rounds, feedback);
    let pick = -1, first = 0, best = -Infinity;
    for (let i = 0; i < grid.length; i++) {
      if (grid[i]) continue;
      const x = i % width, y = Math.floor(i / width);
      const row = state[y], col = state[height + x];
      const a = row.probability[x], b = col.probability[y];
      const on = a * b, off = (1 - a) * (1 - b);
      const odds = Math.log((on + 1e-10) / (off + 1e-10)) + weight * prior[i];
      const score = Math.abs(odds) + 1 / Math.min(row.total, col.total);
      if (score > best) {
        pick = i;
        best = score;
        first = odds >= 0 ? 2 : 1;
      }
    }
    for (const value of [first, 3 - first]) {
      if (spent > budget) break;
      const next = grid.slice();
      next[pick] = value;
      const result = search(next, state.slice(), [Math.floor(pick / width), height + pick % width]);
      if (result) return result;
    }
    return null;
  }
  return search(new Uint8Array(width * height), Array(lines.length), Array.from(lines.keys()));
}

function transposedSearch(width, height, clues) {
  const transposed = clues.slice(height).concat(clues.slice(0, height));
  const solution = solve(height, width, transposed, 9_000_000, 42, 1.5);
  return solution && Uint8Array.from({ length: width * height }, (_, i) =>
    solution[(i % width) * height + Math.floor(i / width)]);
}

const standardLearning = { rounds: 35, feedback: 1, priorWeight: 1.35, refresh: 7, shrink: 5 };
const extendedLearning = { ...standardLearning, restart: 160, updates: 180 };
const higherFeedback = {
  rounds: 44, feedback: 1.07, seed: 83, priorWeight: 2.2, refresh: 9,
  shrink: 7, restart: 75, resetDistance: 10, decay: 0.96, updates: 185,
};

const input = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const output = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
const puzzles = readdirSync(input).sort().map(id => {
  const rows = readFileSync(join(input, id, 'puzzle.txt'), 'utf8').trim().split(/\r?\n/);
  const [width, height] = rows[0].trim().split(/\s+/).map(Number);
  const clues = rows.slice(1).map(line => line.trim().split(/\s+/).map(Number).filter(v => v > 0));
  let solution = solve(width, height, clues, 10_000_000, 40, 2);
  if (!solution) solution = solve(width, height, clues, 6_500_000, 18, 0.7);
  return { id, width, height, clues, solution };
});

const reverseLines = lines => lines.slice().reverse().map(runs => runs.slice().reverse());
function learn(width, height, clues, limit, settings) {
  return solveWithLearning(width, height, clues, estimate, limit, settings);
}

const attempts = [
  {
    largeOnly: true, work: 0,
    run: ({ width, height, clues }) => solveByDecimation(width, height, clues, estimate),
  },
  {
    largeOnly: true, work: 65_000_000,
    run: ({ width, height, clues }, limit) => learn(width, height, clues, limit, higherFeedback),
  },
  {
    work: 0,
    run: ({ width, height, clues }) => transposedSearch(width, height, clues)
      ?? solve(width, height, clues, 9_000_000, 44, 1.4, 1.1),
  },
  {
    largeOnly: true, work: 0,
    run: ({ width, height, clues }) => {
      const reverse = reverseLines(clues.slice(0, height)).concat(reverseLines(clues.slice(height)));
      return solveLarge(width, height, reverse, estimate)?.reverse();
    },
  },
  {
    largeOnly: true, work: 50_000_000,
    run: ({ width, height, clues }, limit) => learn(width, height, clues, limit, standardLearning),
  },
  {
    largeOnly: true, work: 65_000_000,
    run: ({ width, height, clues }, limit) => learn(width, height, clues, limit, extendedLearning),
  },
  {
    largeOnly: true, work: 50_000_000,
    run: ({ width, height, clues }, limit) => {
      const transposed = clues.slice(height).concat(clues.slice(0, height));
      const swapped = learn(height, width, transposed, limit, standardLearning);
      return swapped && Uint8Array.from({ length: width * height }, (_, i) => swapped[(i % width) * height + Math.floor(i / width)]);
    },
  },
];
// Every large puzzle gets an early attempt before any puzzle consumes the
// later fallback budget. Count work deterministically across the whole set.
let remaining = 420_000_000;
for (const { work, run, largeOnly } of attempts) {
  for (const puzzle of puzzles) {
    if (largeOnly && Math.min(puzzle.width, puzzle.height) < 60) continue;
    if (puzzle.solution || work > remaining) continue;
    remaining -= work;
    puzzle.solution = run(puzzle, work);
  }
}
for (const { id, width, height, solution } of puzzles) {
  const answer = [];
  for (let y = 0; y < height; y++) {
    let row = '';
    for (let x = 0; x < width; x++) row += solution?.[y * width + x] === 2 ? '#' : '.';
    answer.push(row);
  }
  mkdirSync(join(output, id), { recursive: true });
  writeFileSync(join(output, id, 'solution.txt'), answer.join('\n') + '\n');
}
