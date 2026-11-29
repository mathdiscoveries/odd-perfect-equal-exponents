# Odd Perfect Numbers: Equal Non-Special Exponents for Every Odd Prime `3 ≤ r ≤ 83`

Companion paper, verification archive, and prior-work search logs: https://mathdiscoveries.org/results/odd-perfect-equal-exponents.

Unconditional Lean 4 (`v4.35.0`) + Mathlib formalization ruling out odd perfect
numbers $N = \pi^\alpha q_1^{r-1} \cdots q_t^{r-1}$ with equal non-special
exponents $r - 1$ (`2β = r - 1`) for **every odd prime $3 \le r \le 83$**
(all 22 odd primes, $1 \le \beta \le 41$), together with Theorem 1 of the
companion paper (implied by Kanold's 1941 congruence): for every odd prime
$r \ge 3$, in an odd perfect number whose prime exponents are each odd or equal
to $r - 1$, the prime $r$ does not have an odd exponent, so $r$ is not the
special prime of a number of this shape (`notSpecial_of_prime`).

This covers all 9 prime cases through $r = 83$ excluded in earlier work
(Steuerwald 1937, Kanold 1941, McDaniel 1970, Hagis–McDaniel 1972,
McDaniel–Hagis 1975, Cohen–Williams 1985), proved again here, and the 13
other prime cases in this range, among them all five cases
$\beta \in \{9, 15, 20, 21, 23\}$ ($r \in \{19, 31, 41, 43, 47\}$) that
Cohen and Williams (1985) attempted without success, as well as
$r \in \{53, 59, 61, 67, 71, 73, 79, 83\}$. This package formalizes the
companion paper's proofs of Theorem 1 and Theorem 2 in full ($3 \le r \le 83$).
Larger cases ($89 \le r \le 167$, Theorem 3, checked by external factor-tree
certificates with written soundness) are documented separately at
https://mathdiscoveries.org/results/odd-perfect-equal-exponents.

Main results: 2 of 3 in pure-kernel Lean 4 (67%, both compared in Palomar: Theorem 1 and Theorem 2 for all 22 odd primes 3 <= r <= 83; 1 of 3 certificate-only, Theorem 3 for 16 primes 89 <= r <= 167 via 16.3 MB of factor-tree certificates; 0 written-only). Abstract claims: 2 of 3 in pure-kernel Lean 4 (67%), 1 by certificate only.

## Build & Verify

```bash
lake build Challenge Solution Opn
lake env lean Opn/Verify.lean
lake comparator --paranoid --inadvisably-no-sandbox
```

## Disclosure & License

Generated and checked by AI research agents built and directed by **Tyler B. Hughes**. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline. Licensed under Apache-2.0.
