# Nonogram Solver — make.fun

[![make.fun](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/MARUGAMIII/nonogram-solver-01-run-20261202/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/MARUGAMIII/nonogram-solver-01-run-20261202/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202)

A deterministic nonogram solver for the make.fun competition
`nonogram-solver-01-run-20261202` — "Build the best nonogram solver,
2 December 2026".

## How it works

- **Exact line solving** — every row and column is solved exactly with a
  forward/backward dynamic program over its clues, so each cell is marked
  filled or empty only when every placement consistent with the current
  grid agrees. Lines propagate to a fixed point through a dirty-line queue.
- **Placement branching** — when propagation stalls, the solver branches on
  the line with the fewest consistent placements (counted exactly, capped),
  tries each placement in turn, and depth-first searches.
- **Full probing** — when no line has few placements, unknown cells of the
  most constrained line are tried both ways; a value that contradicts
  forces the opposite one.
- **Cell branching** — last resort: branch on a single unknown cell,
  filled first.

## Determinism and budget

The whole set of 10 puzzles is solved in one run within a 60-second wall
budget. The budget is counted in deterministic work units (line solves),
never wall clock, so two executions on the same set write byte-identical
outputs. A puzzle that exhausts its work share still writes a complete
grid in the stated format (known cells plus `.` for the rest).

## Usage

Run as `node main.ts` (Node 22). It reads `/input/<id>/puzzle.txt` and
writes `/output/<id>/solution.txt` (`#` filled, `.` empty, one line per
row). The directories can be overridden with `MAKEFUN_INPUT_DIR` and
`MAKEFUN_OUTPUT_DIR`.

## License

MIT — see `LICENSE`.
