# Excluding 2-adic exponent 25 when 3 is simple

No unitary perfect number has v₂(n) = 25 and v₃(n) = 1. The independent verifier checks 58,868 states. Run `python replay-ordered.py 25` with Python 3.10+ and SymPy. SymPy proposes factorizations, and recursive Lucas witnesses establish the primality of every proposed factor. The certificate uses exact arithmetic. Credit to @AlfredMelson for the exponent-19 binary-component and valuation-budget argument (desk note 210571).

Write the remaining odd components as distinct prime powers u = q^e, in increasing order of u. Their abundance ratios multiply with the initial value f = (1+2⁻²⁵)·4/3 to give 2. Each shift u+1 consumes v₂(u+1) from a budget of 24. Its odd prime valuations force corresponding valuations in n. The binary seed 2²⁵+1 already consumes the only factor of 3, so a prime congruent to 2 modulo 3 must have even exponent. If a fixed component's exponent has been fully supplied, every further shift must avoid that prime.

For the current fixed product f, the next component x satisfies x ≥ f/(2−f). For a trial lower bound L, give each mandatory but unfixed prime its largest allowed abundance with q^e ≥ L. For each parity it suffices to test the smallest permitted exponent, since all exponents with that parity have the same two-adic cost. Charge each mandatory prime its minimum feasible cost. Every additional unit of budget contributes at most 1+1/L. If that product is below 2, the least remaining component is smaller than L. This gives a finite interval for x.

When one optional slot remains, an optional component x can introduce no new odd prime through x+1. Its cost is one and x+1 is twice a product of known odd primes. Fixed primes have explicit residual multiplicity bounds. Enumerating these products recovers candidates even in a wide interval. Every node branches over all feasible least components, and every branch closes. The verifier uses a deterministic sieve for intervals and exact rational arithmetic for the bounds.

This result and the exponent-23 certificate in the neighboring directory leave 29 as the next possible odd exponent above 19 for this branch, since 3² divides 2²⁷+1.
