# Nonogram Solver — make.fun entry

An original nonogram (paint-by-numbers) solver written for the make.fun bounty
[Build the best nonogram solver, 2 December 2026](https://make.fun/bounty/nonogram-solver-01-run-20261202).

![bounty](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)
![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/Souravjr0/nonogram-solver-01/rank.svg)
![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/Souravjr0/nonogram-solver-01/reward.svg)

## How it works

`main.ts` (Node 22, built-ins only) reads every instance under `/input/<id>/puzzle.txt`
and writes `/output/<id>/solution.txt`:

- Exact per-line DP over the block automaton (forward reachability + backward
  feasibility) gives sound line propagation; rows and columns iterate to a fixpoint.
- Probing DFS: both values of candidate cells are clone-propagated; contradictions
  force cells, agreeing outcomes merge as entailed cells, otherwise the search
  branches on the most informative cell.
- Singleton-consistency (full-probing) passes keep forcing cells on dense grids
  long after plain search stalls.
- All budgets are deterministic work counts (line solves), never the wall clock,
  so two runs produce byte-identical output.
