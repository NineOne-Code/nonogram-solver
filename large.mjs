import { lineConstraints, lineSupports } from './lines.mjs';

export function solveLarge(width, height, clues, estimate) {
  const count = width * height;
  const lines = clues.map((_, line) => line < height
    ? Array.from({ length: width }, (_, x) => line * width + x)
    : Array.from({ length: height }, (_, y) => y * width + line - height));
  const automata = lines.map((cells, line) => lineConstraints(cells.length, clues[line]));
  const across = new Int16Array(count), down = new Int16Array(count);
  for (let cell = 0; cell < count; cell++) {
    across[cell] = (cell / width) | 0;
    down[cell] = height + cell % width;
  }
  const queued = new Uint8Array(lines.length);
  const lineValues = lines.map(cells => new Uint8Array(cells.length));
  const workLimit = 10_000_000;
  let work = 0;

  function propagate(grid, pending) {
    queued.fill(0);
    for (const line of pending) queued[line] = 1;
    let changed = 0;
    while (pending.length) {
      const line = pending.pop(), cells = lines[line];
      queued[line] = 0;
      work += cells.length;
      if (work > workLimit) return -1;
      const values = lineValues[line];
      for (let i = 0; i < cells.length; i++) values[i] = grid[cells[i]];
      const result = lineSupports(values, automata[line]);
      if (!result) return -1;
      for (let i = 0; i < result.length; i++) {
        const cell = cells[i], value = result[i];
        if (!value || grid[cell]) continue;
        grid[cell] = value;
        changed++;
        const cross = line < height ? down[cell] : across[cell];
        if (!queued[cross]) {
          queued[cross] = 1;
          pending.push(cross);
        }
      }
    }
    return changed;
  }

  function probe(grid, cell, value) {
    const next = grid.slice();
    next[cell] = value;
    const forced = propagate(next, [across[cell], down[cell]]);
    return forced < 0 ? null : { grid: next, forced };
  }

  const initial = new Uint8Array(count);
  const fixed = propagate(initial, Array.from(lines.keys()));
  if (fixed < 0) return null;
  const messages = { compact: true };

  function estimateOrder(grid, rounds) {
    const prior = estimate(lines, clues, height, grid, rounds, 1, 0, messages);
    const order = [];
    for (let cell = 0; cell < count; cell++) {
      if (!grid[cell]) order.push(cell);
    }
    order.sort((a, b) => Math.abs(prior[b]) - Math.abs(prior[a]));
    return { order, prior };
  }

  // Probe both values, preferring decisions that propagate even if the
  // less likely value is chosen. Keep the messages warm as cells are fixed.
  let grid = initial;
  let guide = estimateOrder(grid, 35);
  for (let step = 0; work <= workLimit; step++) {
    let next, strength = -Infinity, checked = 0;
    for (const cell of guide.order) {
      if (grid[cell]) continue;
      work += width + height;
      const value = guide.prior[cell] >= 0 ? 2 : 1;
      const first = probe(grid, cell, value);
      const second = probe(grid, cell, 3 - value);
      if (work > workLimit || (!first && !second)) return null;
      if (!first || !second) {
        next = first ?? second;
        break;
      }
      const impact = 2 * Math.min(first.forced, second.forced)
        + 0.25 * Math.max(first.forced, second.forced);
      if (impact > strength) {
        next = first;
        strength = impact;
      }
      if (++checked === 2) break;
    }
    if (!next) return grid;
    grid = next.grid;
    if ((step + 1) % 5 === 0 && step < 600 && grid.includes(0)) {
      guide = estimateOrder(grid, 2);
    }
  }
  return null;
}
