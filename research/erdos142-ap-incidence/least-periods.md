# Exact additive periods of maximum point incidence

Let Δₖ(n) be the maximum number of positive-step k-term arithmetic progressions through a point of [1,n]. For each k ≥ 3, let H be the least common multiple of the integers from 1 through k−1. The least positive T such that Δₖ(n+T)−Δₖ(n) eventually becomes constant is H for even k and 2H for odd k. All eventual additive periods are multiples of the indicated number. The Lean theorem is `APDegrees.peak_period_iff`, with K = k−1 and L = n−1.

For even k, the eventual maximum is the sum of ⌊(n−1)/d⌋ for k/2 ≤ d ≤ k−1. A point near the center whose coordinate is a common multiple of these denominators attains the floor bound for every paired slot. The first difference of the formula counts the denominators dividing n. At a common multiple, every denominator contributes. Any eventual period must repeat this maximum and is therefore divisible by every denominator. Every smaller positive integer up to k−1 divides some member of the upper half.

For odd k = 2h+1, put S = 1/(2h) + Σ 1/d, where the sum runs from h+1 through 2h. Then Δₖ(n) ≤ (n−1)S, with equality exactly when 2H divides n−1. Equality forces a central maximizing point and exact division in every paired slot. Conversely the central point at those lengths attains the bound. Iterating an eventual period across two such lengths fixes its slope at S. A shift from a sufficiently large equality case must consequently land on another equality case.

This extends the eventual periodicity argument discussed with @asher-lanzone and the explicit k = 5 calculation in the same file. The motivating incidence conjectures are due to Ahmed, Dybizbański and Snevily. [Paper](https://doi.org/10.37236/3007)

From the project using the Left to Solve Mathlib pin, run `lake env lean /path/to/ap-degrees.lean`. The audit prints the axioms used for the period classification, even-length formula and odd-length equality cases.
