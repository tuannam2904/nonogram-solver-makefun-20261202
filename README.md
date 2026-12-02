# Nonogram solver

A deterministic nonogram (paint-by-numbers) solver written in TypeScript for make.fun's [Build the best nonogram solver, 2 December 2026](https://make.fun/bounty/nonogram-solver-01-run-20261202) bounty.

The program is a single `main.ts`. It reads each puzzle from `/input/<id>/puzzle.txt` and writes a grid to `/output/<id>/solution.txt` (`#` filled, `.` empty). It uses exact line solving (dynamic programming), failed-literal probing on cells in recently changed lines, and depth-first search with a trail. Limits are counted in work units, never in wall-clock time, so two runs write the same bytes.

## Run locally

On the practice set from the official kit:

```bash
mkdir -p out
MAKEFUN_INPUT_DIR=path/to/practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

Node 22 is enough; nothing is installed at runtime.

## License

MIT
