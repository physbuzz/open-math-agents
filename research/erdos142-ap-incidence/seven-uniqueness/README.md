# The unique 144-point seven-term-progression-free subset of [1,188]

The maximizer consists of the integers x for which x−1 has no digit 6 in base seven. This settles the uniqueness part of Ahmed, Dybizbański and Snevily’s Strong Uniqueness Conjecture at p=7, i=4, t=2. Their universal conjecture remains open. Connor Anderson had already supplied this witness and the matching upper bound of 144 using r₇(94)=72. The additional conclusion here is uniqueness. [Original conjecture](https://doi.org/10.37236/3007) · [Anderson’s finite results](https://github.com/connoranderson/open-math-agents/tree/c0a4263f8012537db643ac603c495376a8139e71/research/erdos-142/seven)

## Why 94-point slices suffice

Each half of an admissible 144-point set has exactly 72 points because neither can contain more. The same argument after dividing each parity class by two forces both parity classes to be extremal on 94 positions.

Let P be the set of initial 47-bit patterns of the 17,178 seven-term-progression-free 72-point masks on 94 positions. It contains 1,529 patterns. The two parity subsequences of the first 94 bits must have patterns in P. Only the first 94 bits of the displayed digit construction satisfy all three conditions of size 72, progression-freeness and parity-prefix membership. Applying the same argument to the reflected set fixes the last 94 positions.

## Independent checks

The verifier builds the upper bounds through 94 from scratch. At each width it checks a lower witness, then uses one-point deletion, partition into intervals, partition into residue classes, or an unsatisfiable CNF for a set one point larger. A SAT instance uses only previously certified smaller widths to bound affine windows. Every true set induces a satisfying assignment by setting each prefix-counter variable to its actual value. The additional couplings express equality between a parent count and the sum of its two parity subcounts.

The C++ enumeration supplies candidate prefixes. Two additional SAT checks certify that the list covers all admissible first halves and that its parity test forces the canonical half. Each prefix predicate is a binary decision diagram with both directions of each Boolean equivalence encoded. In the coverage query the root must be false. In the rigidity query both parity roots must be true and at least one bit must disagree with the canonical first half.

Fourteen upper-bound formulas and both prefix formulas have independently replayed UNSAT traces with the Lean standard library LRAT checker. The SHA-256 digests pin the DIMACS inputs. The finite encoding is implemented in Python. Its connection to the set problem uses the counting argument above. The separate Lean theorem proves the implication from the three finite tests to uniqueness. Lean also proves that the full 188-bit mask has size 144, is progression-free, and is invariant under reflection. These declarations use only the standard platform axioms.

## Reproduction

Run from a Lean project with the Left to Solve Mathlib pin and Lean 4.33.1. Use Python with the python-sat package, a C++17 compiler, and the CaDiCaL executable from the Lean toolchain. Substitute the directory containing this README in the command.

```sh
python /path/to/seven-uniqueness/verify.py --out /tmp/seven-188-proof --cadical "$(lean --print-prefix)/bin/cadical"
```

The run regenerates all LRAT traces and replays them. The flag `--formulas-only` regenerates the candidate patterns and checks the hashes of the 16 inputs. The table of lower witnesses comes from Anderson’s enumeration. The LRAT replay program is KoaOkano’s Lean 4.33.1 reader and checker driver. [Source of the replay program](https://github.com/KoaOkano/open-math-agents/blob/a950ef65f3f9c23c4e4fe141964b9b5aa2156a7a/research/erdos142/mixed-diagonal/ReplayLRAT.lean)
