import { lineConstraints, lineSupports } from './lines.mjs';

// Develop a partial grid with two-sided probes. As the number of open cells
// falls, try an exact search from progressively smaller partial grids.
export function solveByDecimation(width, height, clues, estimate) {
  const count = width * height;
  const lines = clues.map((_, line) => line < height
    ? Array.from({ length: width }, (_, x) => line * width + x)
    : Array.from({ length: height }, (_, y) => y * width + line - height));
  const rules = lines.map((cells, l) => lineConstraints(cells.length, clues[l]));
  const buffers = lines.map(cells => new Uint8Array(cells.length));
  const queued = new Uint8Array(lines.length);
  const grid = new Uint8Array(count), trail = [];
  let work = 0;
  const limit = 1_100_000;

  function undo(mark) {
    while (trail.length > mark) grid[trail.pop()] = 0;
  }

  function propagate(pending) {
    queued.fill(0);
    for (const line of pending) queued[line] = 1;
    while (pending.length) {
      if (++work > limit) return false;
      const line = pending.pop(), cells = lines[line], values = buffers[line];
      queued[line] = 0;
      for (let j = 0; j < cells.length; j++) values[j] = grid[cells[j]];
      if (!lineSupports(values, rules[line])) return false;
      for (let j = 0; j < cells.length; j++) {
        const cell = cells[j];
        if (!values[j] || grid[cell]) continue;
        grid[cell] = values[j];
        trail.push(cell);
        const other = line < height ? height + j : j;
        if (!queued[other]) {
          queued[other] = 1;
          pending.push(other);
        }
      }
    }
    return true;
  }

  function tryValue(cell, value) {
    grid[cell] = value;
    trail.push(cell);
    return propagate([Math.floor(cell / width), height + cell % width]);
  }

  // Prefer a cell with few open neighbors on its row or column. A failed
  // subtree restores its trail, so the outer probes can reuse the same grid.
  const unknown = new Uint16Array(lines.length);
  function finish(prior, cutoff) {
    if (trail.length === count) return true;
    if (work >= cutoff) return false;
    unknown.fill(0);
    for (let i = 0; i < count; i++) {
      if (grid[i]) continue;
      unknown[Math.floor(i / width)]++;
      unknown[height + i % width]++;
    }
    let pick = -1, best = -1;
    for (let i = 0; i < count; i++) {
      if (grid[i]) continue;
      const least = Math.min(unknown[Math.floor(i / width)], unknown[height + i % width]);
      const score = 13 / least + 0.24 * Math.min(5, Math.abs(prior[i]));
      if (score > best) { best = score; pick = i; }
    }
    const mark = trail.length, first = prior[pick] >= 0 ? 2 : 1;
    for (const value of [first, 3 - first]) {
      if (tryValue(pick, value) && finish(prior, cutoff)) return true;
      undo(mark);
      if (work >= cutoff) break;
    }
    return false;
  }

  if (!propagate(Array.from(lines.keys()))) return null;
  let state = 17730;
  function random() {
    state ^= state << 13;
    state ^= state >>> 17;
    state ^= state << 5;
    return (state >>> 0) / 4294967296;
  }
  const field = Float64Array.from(grid, () => 0.16 * (random() - 0.5));
  const memory = { compact: true, field };
  estimate(lines, clues, height, grid, 22, 0.88, 0, memory);
  let prior = estimate(lines, clues, height, grid, 41, 0.96, 0, memory);
  let nextFinish = 1400;
  const choices = new Int32Array(10), scores = new Float64Array(10);
  for (let step = 0; step < 1400 && work < limit; step++) {
    if (trail.length === count) return grid;
    if (step % 9 === 0) {
      prior = estimate(lines, clues, height, grid, step ? 3 : 5, 0.96, 0, memory);
    }
    const open = count - trail.length;
    if (open < nextFinish) {
      if (finish(prior, Math.min(limit, work + 45_000))) return grid;
      nextFinish = open - Math.max(12, Math.floor(open * 0.1));
    }

    let length = 0;
    for (let cell = 0; cell < count; cell++) {
      if (grid[cell]) continue;
      const score = Math.abs(prior[cell]) + random();
      if (length === choices.length && score <= scores[length - 1]) continue;
      let slot = Math.min(length, choices.length - 1);
      while (slot > 0 && score > scores[slot - 1]) {
        choices[slot] = choices[slot - 1];
        scores[slot] = scores[slot - 1];
        slot--;
      }
      choices[slot] = cell;
      scores[slot] = score;
      if (length < choices.length) length++;
    }

    let pick = -1, best = -1, forced = false;
    for (let j = 0; j < length; j++) {
      const cell = choices[j], mark = trail.length;
      const first = prior[cell] >= 0 ? 2 : 1;
      const a = tryValue(cell, first), gainA = trail.length - mark;
      if (a && trail.length === count) return grid;
      undo(mark);
      const b = tryValue(cell, 3 - first), gainB = trail.length - mark;
      if (work > limit || (!a && !b)) return null;
      if (b && trail.length === count) return grid;
      if (!a) { forced = true; break; }
      undo(mark);
      if (!b) {
        if (!tryValue(cell, first)) return null;
        forced = true;
        break;
      }
      const strength = Math.min(gainA, gainB) + 0.03 * Math.max(gainA, gainB) + 0.07 * scores[j];
      if (strength > best) { best = strength; pick = cell; }
    }
    if (!forced && !tryValue(pick, prior[pick] >= 0 ? 2 : 1)) return null;
  }
  return null;
}
