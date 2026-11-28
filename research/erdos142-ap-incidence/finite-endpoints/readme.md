# A 172-point maximum set avoiding 15-term progressions on [1,190]

The explicit set has 172 points. Its complement has 18 points and meets every 15-term progression. Any larger set on [1,190] would restrict to at least 172 points on [1,189]. The upper-bound induction from width 0 proves that [1,189] admits at most 171 points. Together these give r₁₅(190) = 172.

The caps through width 189 were taken as candidate values from Oliver Kullmann’s OKlibrary. The induction verifies each upper bound by dropping one point, partitioning an interval, partitioning into residue classes, or certifying that the next size is impossible. Seventeen widths need SAT refutations. All 17 passed the Lean standard-library LRAT checker. The last input has 157,102 clauses and its trace has 2,293,365 actions. The endpoint lower witness and the final one-point upper-bound implication also passed the pinned Lean kernel. The meaning of the finite encodings uses the prefix-count argument documented with the common generator. [OKlibrary table](https://github.com/OKullmann/oklibrary/blob/master/Experimentation/Investigations/RamseyTheory/VanderWaerdenProblems/Transversals/plans/Datak15.hpp) · [Common generator and counting argument](../seven-uniqueness/README.md) · [Lean endpoint theorems](../high-endpoints.lean)

From a pinned Lean project with Python and python-sat installed, run the following command with the path to this directory. It regenerates each certificate and replays it. The optional flag `--hash-only` checks the inductive arithmetic, canonical CNF hashes, and the endpoint witness without rerunning the solver.

```sh
python /path/to/finite-endpoints/verify.py --cadical "$(lean --print-prefix)/bin/cadical"
```
