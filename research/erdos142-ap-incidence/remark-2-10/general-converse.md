# The converse in Remark 2.10

Consider the interval [0,p(p−1)], with p prime and p ≥ 7. A set of at most p holes intersects every positive-step p-term arithmetic progression precisely when it consists of a full residue class modulo p together with a multiple of p. When the full class is the multiples of p, the additional point is already in that class. Translation by one gives the assertion of Maran, Reddy, Sharma and Tripathi in their one-based coordinates. [Original question, Remark 2.10](https://web.iitd.ac.in/~atripath/publications/mixed_van_der_Waerden.pdf)

The argument below proves the converse for p ≥ 59. The finite certificates in this directory cover all smaller primes in the statement. The Lean theorem `MixedRigidity.general_converse` proves the converse for every prime p ≥ 59 directly from the covering definition. Its axiom audit reports propositional extensionality, classical choice and quotient soundness. The same source proves the forward direction and the count.

## The long side of a pivot

The progression of multiples of p contains a hole tp. On either side of tp split the interval into disjoint blocks of p consecutive points. Each of the p−1 blocks contains a hole, hence exactly one. Reflect the interval if necessary so that the left side has s = t ≥ (p−1)/2 blocks. Write its holes as xᵢ = ip+rᵢ for 0 ≤ i < s, where 0 ≤ rᵢ < p. The offsets are nonincreasing. An increase would make the consecutive holes more than p apart and leave a whole p-block uncovered.

In any window of d consecutive blocks the d holes represent every residue modulo d. Indeed, the dp points of the window split into d disjoint progressions of length p and common difference d. Comparing two windows one block apart shows xᵢ₊d ≡ xᵢ modulo d. In particular the offsets preserve every congruence between row indices.

Put N = s−1 and f(i) = r₀−rᵢ. The function is nondecreasing, takes values from 0 through p−1 and preserves congruences. Choose an index a maximizing f(i)−4i on [0,N]. Since f(0) = 0, we have a ≤ (p−1)/4. For 0 ≤ j ≤ N−a, the increment u(j) = f(a+j)−f(a) lies between 0 and 4j. Set b = u(1), so 0 ≤ b ≤ 4.

For every j ≥ 6 in this range, both j and j−1 divide u(j)−bj, by using indices a and a+1 respectively. These are coprime and their product exceeds 4j. Hence u(j) = bj. This gives an affine terminal interval of length m = N−a−5. Since p ≥ 59, m ≥ (p−25)/4 and m(m−1) > p+3. The latter follows at p = 59 and the quadratic lower bound increases faster than p thereafter.

Extend this interval one position to the left. The error between the observed value and the affine prediction is divisible by both m and m−1, by comparison with the last two positions of the interval. Its absolute value is at most p+3, since the adjacent value lies in [0,p−1] and b ≤ 4. The error vanishes. Iteration gives f(i) = bi on the whole side.

The side now consists of s holes in an arithmetic progression with difference d = p−b. If b > 0, then d ≤ p−1. The initial dp points of the ground interval contain a full p-term progression in each residue modulo d. The s holes on the side represent only one residue, so at most p−s+1 residues can be represented altogether. But d ≥ p−4 > p−s+1. Thus b = 0 and one column modulo p contains s consecutive holes.

## From a long run to a full column

Suppose the column is incomplete. Take the maximal run containing these s holes, and an adjacent missing column position. Reflect if necessary to place it before the run. Write q = (p−1)/2. The first q holes after the missing position satisfy the hypotheses of `MixedRigidity.column_lcm_bound` in `rigidity.lean`, which gives lcm(1,…,q) ≤ (qp)². The argument finds at most two exceptional holes at offsets at most qp. Each common difference from 1 through q divides one of those offsets, so the lcm divides their product.

Every binomial coefficient in row q divides lcm(1,…,q+1), and in fact divides lcm(1,…,q) for q ≥ 1. Hence 2^q ≤ (q+1) lcm(1,…,q). This contradicts 2^q > 18q⁵ ≥ (q+1)(qp)² for q ≥ 29 and p = 2q+1. The strict exponential inequality holds at 29 and persists since (1+1/q)⁵ < 2.

We have obtained a whole column. The pivot is a multiple of p. If the column is the multiples of p it already contains p holes. Otherwise the column has p−1 holes and the pivot supplies the last one. Conversely each proposed set meets every required progression. Steps below p visit every residue, and a progression of step p consists of all the multiples.

## Finite certificates

For primes 7 through 37 use `verify.py` and `cases.json`; the accompanying readme describes the counter encoding. For 41, 43, 47 and 53 use `verify_pivots.py` and `pivots.json`. Each pivot and its reflection have equivalent covering conditions. The latter verifier checks every pivot up to reflection. It fixes one hole per block on the two sides of the pivot and excludes each full column. A pair of blocks whose indices differ by g can be included in a common window of any d consecutive blocks on that side when g < d ≤ the side length. Their holes therefore cannot coincide modulo d. The generator uses these exclusions for g ≤ 3 and a subset of the progression clauses. Every counterexample would satisfy the resulting formula.

All 94 fixed-pivot formulas for the last four primes were refuted by CaDiCaL, and the standard Lean LRAT checker accepted every refutation. The verifier regenerates the inputs and tests two explicit coverings against their positive clauses. Run it like `verify.py`, using `--hash-only` to check inputs and positive controls separately.
