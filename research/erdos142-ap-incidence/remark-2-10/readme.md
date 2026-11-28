# The structure of optimal mixed van der Waerden colorings at prime length

For every prime p ≥ 7, the optimal unlabelled sets of exceptional points on the interval of length p(p−1)+1 are exactly the sets proposed in Remark 2.10. The general converse uses a long sequence of holes in adjacent blocks for p ≥ 59 and certified finite calculations through p = 53. [Proof and finite verification](general-converse.md) The question appears on page 896 of Maran, Reddy, Sharma and Tripathi (2018). [Original paper](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf)

In the paper's one-based coordinates, one solution is the entire class 1 modulo p. Every other solution consists of one entire residue class different from 1, plus any one point congruent to 1. Each solution has p holes and meets every p-term positive-step progression. Their complements are the maximum progression-free sets. This gives 1+p(p−1) solutions. Permuting the colors of singleton classes leaves the same set of holes.

## Results for all primes

The Lean file uses the translated interval [0,p(p−1)], whose distinguished residue is zero. If a progression has step smaller than p, it visits every residue modulo p. The only progression with step p goes through all the multiples of p. Hence every member of the proposed family covers the progressions. The file proves that the sets have the claimed cardinality, lie in the interval and are pairwise distinct. Any covering with at most p holes that contains a full residue class belongs to this family.

There is also a necessary condition on potential exceptions for arbitrary primes. The multiples of p that are holes form a single interval of multiples. If an absent multiple is followed by q present multiples, then one integer r with 0 < r < p is divisible by every positive integer through q. Thus lcm(1,…,q) < p. Lean also gives 2^⌊q/2⌋ < p for p ≥ 7. By reflecting the interval, the bound applies at either end of any proper run. The full distinguished class is itself a member of the proposed family.

To see the divisibility, write the absent multiple as mp. The later hole at (m+q)p forces exactly one hole in each preceding p-block. The first block starting at mp has its hole at mp+r, and each of the subsequent q−1 blocks has its hole at its starting multiple. For every 1 ≤ d ≤ q, the progression from mp with step d fits into these q blocks. Its only term divisible by p is mp. It must therefore hit mp+r, which gives d divides r. No finite enumeration enters this argument.

## Finite converse

The verifier tests whether at most p holes can meet the progressions while omitting a point in every residue class. Membership variables are the possible holes, and the final p clauses each block one complete residue class. Disjoint p-blocks in each residue row give elementary lower bounds for prefix counts and upper bounds from the global budget. The associated unary-counter clauses and the progression clauses are adapted from KoaOkano's generator, which credits Deldor14's row method. Every true cover satisfying the exclusions induces a satisfying assignment by giving each auxiliary variable its actual prefix-count value. For the smaller inputs, constraints from just the five common differences 1, p−3, p−2, p−1 and p suffice. The manifest records the directions used in each query. [Counter generator and replay driver](https://github.com/KoaOkano/open-math-agents/tree/a950ef65f3f9c23c4e4fe141964b9b5aa2156a7a/research/erdos142/mixed-diagonal)

For each recorded prime, CaDiCaL returned UNSAT and the Lean 4.33.1 standard-library LRAT checker accepted its trace against the generated DIMACS input. The manifest pins the input hashes and reports the original trace hashes. The relationship between the Python encoding and coverings uses the counting argument above. The independent Lean declarations establish the family and the structural restrictions with standard axioms.

## Reproduce

Run from a Lean project using the Left to Solve Mathlib pin. Python 3.11 or later suffices. Substitute the path to this directory.

```sh
lake env lean /path/to/remark-2-10/rigidity.lean
lake env python /path/to/remark-2-10/verify.py --cadical "$(lean --print-prefix)/bin/cadical" 7 11
```

Omit the primes to run all recorded cases. Use `--hash-only` to regenerate the formulas, verify both positive controls and compare all input hashes without running a solver.
