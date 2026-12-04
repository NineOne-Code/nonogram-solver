// A line has one automaton state per required painted cell and separator,
// plus its final gap. Three 32-bit words cover every competition line.
export function lineConstraints(length, clues) {
  const gaps = new Uint32Array(3);
  const on = new Uint32Array(3);
  const separator = new Uint32Array(3);
  const accepting = new Uint32Array(3);
  const mark = (mask, state) => { mask[state >>> 5] |= 1 << (state & 31); };
  let state = 0;
  for (const size of clues) {
    mark(gaps, state);
    for (let i = 0; i < size; i++) mark(on, state++);
    mark(separator, state++);
  }
  mark(gaps, state);
  mark(accepting, state);
  if (state) mark(accepting, state - 1);
  const lanes = state < 64 ? 2 : 3;
  return { gaps, on, separator, accepting, lanes, forward: new Int32Array((length + 1) * lanes) };
}

// Intersect reachable prefixes with valid suffixes to find which values have
// a legal path. The caller supplies a reusable line buffer, updated in place.
export function lineSupports(cells, constraints) {
  if (constraints.lanes === 2) return supports64(cells, constraints);
  const { gaps, on, separator, accepting, forward } = constraints;
  let a = 1, b = 0, c = 0;
  for (let i = 0; i < cells.length; i++) {
    const pos = i * 3;
    forward[pos] = a;
    forward[pos + 1] = b;
    forward[pos + 2] = c;
    const cell = cells[i];
    const moveA = a & ((cell === 1 ? 0 : on[0]) | (cell === 2 ? 0 : separator[0]));
    const moveB = b & ((cell === 1 ? 0 : on[1]) | (cell === 2 ? 0 : separator[1]));
    const moveC = c & ((cell === 1 ? 0 : on[2]) | (cell === 2 ? 0 : separator[2]));
    a = (moveA << 1) | (cell === 2 ? 0 : a & gaps[0]);
    b = (moveB << 1) | (moveA >>> 31) | (cell === 2 ? 0 : b & gaps[1]);
    c = (moveC << 1) | (moveB >>> 31) | (cell === 2 ? 0 : c & gaps[2]);
    if (!(a | b | c)) return null;
  }
  if (!((a & accepting[0]) | (b & accepting[1]) | (c & accepting[2]))) return null;
  const forced = cells;
  a = accepting[0];
  b = accepting[1];
  c = accepting[2];
  for (let i = cells.length - 1; i >= 0; i--) {
    const pos = i * 3;
    const cell = cells[i];
    const advanceA = (a >>> 1) | (b << 31);
    const advanceB = (b >>> 1) | (c << 31);
    const advanceC = c >>> 1;
    const emptyA = (a & gaps[0]) | (advanceA & separator[0]);
    const emptyB = (b & gaps[1]) | (advanceB & separator[1]);
    const emptyC = (c & gaps[2]) | (advanceC & separator[2]);
    const filledA = advanceA & on[0];
    const filledB = advanceB & on[1];
    const filledC = advanceC & on[2];
    if (cell === 0) {
      const empty = (forward[pos] & emptyA) | (forward[pos + 1] & emptyB) | (forward[pos + 2] & emptyC);
      const filled = (forward[pos] & filledA) | (forward[pos + 1] & filledB) | (forward[pos + 2] & filledC);
      if (!empty) forced[i] = 2;
      else if (!filled) forced[i] = 1;
    }
    a = (cell === 2 ? 0 : emptyA) | (cell === 1 ? 0 : filledA);
    b = (cell === 2 ? 0 : emptyB) | (cell === 1 ? 0 : filledB);
    c = (cell === 2 ? 0 : emptyC) | (cell === 1 ? 0 : filledC);
  }
  return forced;
}

function supports64(cells, { gaps, on, separator, accepting, forward }) {
  const gap0 = gaps[0], gap1 = gaps[1];
  const on0 = on[0], on1 = on[1];
  const sep0 = separator[0], sep1 = separator[1];
  let a = 1, b = 0;
  for (let i = 0; i < cells.length; i++) {
    forward[2 * i] = a;
    forward[2 * i + 1] = b;
    const cell = cells[i];
    const moveA = a & ((cell === 1 ? 0 : on0) | (cell === 2 ? 0 : sep0));
    const moveB = b & ((cell === 1 ? 0 : on1) | (cell === 2 ? 0 : sep1));
    a = (moveA << 1) | (cell === 2 ? 0 : a & gap0);
    b = (moveB << 1) | (moveA >>> 31) | (cell === 2 ? 0 : b & gap1);
    if (!(a | b)) return null;
  }
  if (!((a & accepting[0]) | (b & accepting[1]))) return null;
  a = accepting[0];
  b = accepting[1];
  for (let i = cells.length - 1; i >= 0; i--) {
    const cell = cells[i];
    const advanceA = (a >>> 1) | (b << 31), advanceB = b >>> 1;
    const emptyA = (a & gap0) | (advanceA & sep0), emptyB = (b & gap1) | (advanceB & sep1);
    const filledA = advanceA & on0, filledB = advanceB & on1;
    if (cell === 0) {
      const prefixA = forward[2 * i], prefixB = forward[2 * i + 1];
      if (!((prefixA & emptyA) | (prefixB & emptyB))) cells[i] = 2;
      else if (!((prefixA & filledA) | (prefixB & filledB))) cells[i] = 1;
    }
    a = (cell === 2 ? 0 : emptyA) | (cell === 1 ? 0 : filledA);
    b = (cell === 2 ? 0 : emptyB) | (cell === 1 ? 0 : filledB);
  }
  return cells;
}
