import { lineConstraints, lineSupports } from './lines.mjs';

export function solveWithLearning(width, height, clues, estimate, limit, options = {}) {
  const count = width * height;
  const lines = clues.map((_, line) => line < height
    ? Array.from({ length: width }, (_, x) => line * width + x)
    : Array.from({ length: height }, (_, y) => y * width + line - height));
  const constraints = lines.map((cells, line) => lineConstraints(cells.length, clues[line]));
  const values = lines.map(cells => new Uint8Array(cells.length));
  const cellLines = Array.from({ length: count }, (_, cell) => [(cell / width) | 0, height + cell % width]);
  const grid = new Uint8Array(count), depth = new Int16Array(count);
  const openCells = Int32Array.from(grid.keys()), location = openCells.slice();
  let openCount = count;
  const reason = Array(count).fill(null);
  const sourceLine = new Int16Array(count).fill(-1);
  const trail = [], decisions = [];
  const watching = Array.from({ length: count * 2 }, () => []);
  const pending = Array.from(lines.keys());
  const queued = new Uint8Array(lines.length).fill(1);
  const activity = new Float64Array(count);
  const touched = new Uint8Array(count);
  let level = 0, work = 0, head = 0, increment = 1, conflicts = 0, restartAt = options.restart ?? 75;
  const cellOf = literal => literal >>> 1;
  const valueOf = literal => (literal & 1) + 1;
  const current = literal => grid[cellOf(literal)] === valueOf(literal);
  const falsified = literal => current(literal ^ 1);
  const literalOf = (cell, value) => cell * 2 + value - 1;

  function assign(literal, clause, line = -1) {
    const cell = cellOf(literal);
    grid[cell] = valueOf(literal);
    const slot = location[cell], last = openCells[--openCount];
    openCells[slot] = last;
    location[last] = slot;
    depth[cell] = level;
    reason[cell] = clause;
    sourceLine[cell] = line;
    trail.push(literal);
    for (const line of cellLines[cell]) {
      if (queued[line]) continue;
      queued[line] = 1;
      pending.push(line);
    }
  }

  function propagate() {
    while (head < trail.length || pending.length) {
      while (head < trail.length) {
        const invalid = trail[head++] ^ 1;
        const clauses = watching[invalid];
        for (let i = 0; i < clauses.length;) {
          const clause = clauses[i];
          if (clause[0] === invalid) [clause[0], clause[1]] = [clause[1], clause[0]];
          const other = clause[0];
          if (current(other)) {
            i++;
            continue;
          }
          let next = 2;
          while (next < clause.length && falsified(clause[next])) next++;
          work += 1 + next;
          if (next < clause.length) {
            const replacement = clause[next];
            clause[next] = invalid;
            clause[1] = replacement;
            watching[replacement].push(clause);
            clauses[i] = clauses.at(-1);
            clauses.pop();
            continue;
          }
          if (falsified(other)) return clause;
          assign(other, clause);
          i++;
        }
      }
      if (!pending.length) break;
      const line = pending.pop();
      queued[line] = 0;
      const cells = lines[line], lineValues = values[line];
      work += cells.length;
      if (work > limit) return null;
      for (let i = 0; i < cells.length; i++) lineValues[i] = grid[cells[i]];
      const supports = lineSupports(lineValues, constraints[line]);
      if (!supports || supports.some((value, i) => value && !grid[cells[i]])) {
        const premises = [];
        for (const cell of cells) if (grid[cell]) premises.push(literalOf(cell, grid[cell]) ^ 1);
        if (!supports) return options.shrink ? trim(line, premises, -1) : premises;
        for (let i = 0; i < cells.length; i++) {
          const cell = cells[i], value = supports[i];
          if (!value || grid[cell]) continue;
          const literal = literalOf(cell, value);
          assign(literal, [literal, ...premises], line);
        }
      }
    }
    return null;
  }

  function trim(line, clause, implied) {
    const cells = lines[line], observed = new Uint8Array(cells.length);
    const location = cell => line < height ? cell % width : (cell / width) | 0;
    const retained = clause.filter(literal => literal !== implied);
    for (const literal of retained) observed[location(cellOf(literal))] = valueOf(literal ^ 1);
    if (implied >= 0) observed[location(cellOf(implied))] = valueOf(implied ^ 1);
    retained.sort((a, b) => depth[cellOf(b)] - depth[cellOf(a)]);
    for (let later = 0; later < retained.length && later < options.shrink; later++) {
      const slot = location(cellOf(retained[later]));
      const previous = observed[slot];
      observed[slot] = 0;
      work += cells.length;
      if (lineSupports(observed.slice(), constraints[line])) observed[slot] = previous;
    }
    return retained.filter(literal => observed[location(cellOf(literal))]);
  }

  // Resolve the conflict along the trail until a single literal from this
  // decision level remains. The learned clause can then force it after a jump.
  function learn(conflict) {
    const learned = [0], visited = [];
    let outstanding = 0, index = trail.length, skip = -1;
    do {
      for (const literal of conflict) {
        const cell = cellOf(literal);
        if (cell === skip || touched[cell] || !depth[cell]) continue;
        touched[cell] = 1;
        visited.push(cell);
        activity[cell] += increment;
        if (depth[cell] === level) outstanding++;
        else learned.push(literal);
      }
      if (!outstanding) {
        for (const cell of visited) touched[cell] = 0;
        return null;
      }
      do { skip = cellOf(trail[--index]); } while (!touched[skip]);
      outstanding--;
      if (outstanding) {
        conflict = reason[skip];
        if (options.shrink && sourceLine[skip] >= 0) conflict = trim(sourceLine[skip], conflict, trail[index]);
      }
    } while (outstanding);
    learned[0] = trail[index] ^ 1;
    let back = 0;
    for (let i = 1; i < learned.length; i++) {
      const previous = depth[cellOf(learned[i])];
      if (previous > back) {
        back = previous;
        [learned[1], learned[i]] = [learned[i], learned[1]];
      }
    }
    for (const cell of visited) touched[cell] = 0;
    return { learned, back };
  }

  function undo(back) {
    while (level > back) {
      const point = decisions.pop();
      while (trail.length > point) {
        const cell = cellOf(trail.pop());
        grid[cell] = 0;
        location[cell] = openCount;
        openCells[openCount++] = cell;
        depth[cell] = 0;
        reason[cell] = null;
      }
      level--;
    }
    head = trail.length;
    pending.length = 0;
    queued.fill(0);
  }

  if (propagate() || work > limit) return null;
  let memory = { compact: true };
  let prior = estimate(lines, clues, height, grid, options.rounds ?? 38, options.feedback ?? 1,
    options.seed ?? 0, memory);
  let decisionsMade = 0, updates = 0;
  while (work <= limit) {
    const conflict = propagate();
    if (work > limit) return null;
    if (conflict) {
      if (!level) return null;
      const result = learn(conflict);
      if (!result) return null;
      const { learned, back } = result;
      if (level - back > (options.resetDistance ?? 18)) memory = { compact: true };
      undo(back);
      if (learned.length > 1) {
        watching[learned[0]].push(learned);
        watching[learned[1]].push(learned);
      }
      assign(learned[0], learned);
      conflicts++;
      increment /= options.decay ?? 0.97;
      if (increment > 1e60) {
        increment *= 1e-60;
        for (let cell = 0; cell < count; cell++) {
          activity[cell] *= 1e-60;
        }
      }
      continue;
    }
    if (conflicts >= restartAt) {
      undo(0);
      restartAt += (restartAt / 2) | 0;
    }
    if (decisionsMade && decisionsMade % options.refresh === 0 && updates < (options.updates ?? 150)) {
      prior = estimate(lines, clues, height, grid, memory.messages ? 3 : 12,
        options.feedback ?? 1, options.seed ?? 0, memory);
      updates++;
    }
    let best = -1, pick = -1;
    for (let i = 0; i < openCount; i++) {
      const cell = openCells[i];
      const score = activity[cell] / increment + Math.abs(prior[cell]) * options.priorWeight;
      if (score > best || (score === best && cell < pick)) {
        best = score;
        pick = cell;
      }
    }
    if (pick < 0) return grid;
    work += count >>> 3;
    decisions.push(trail.length);
    level++;
    decisionsMade++;
    const value = prior[pick] >= 0 ? 2 : 1;
    assign(literalOf(pick, value), null);
  }
  return null;
}
