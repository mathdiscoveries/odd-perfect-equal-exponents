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

Generated and checked by AI systems built and directed by **Tyler B. Hughes**. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review are performed through the Palomar submission pipeline. Licensed under Apache-2.0.

## Prior Work and Antecedents

- **Graeme L. Cohen, R. J. Williams**, *"Extensions of some results concerning odd perfect numbers"* ([doi:10.1080/00150517.1985.12429857](https://doi.org/10.1080/00150517.1985.12429857)) — Excludes beta = 6, 8, 11, 14, 18 (including prime cases r = 13, 17, 23, 29, 37 independently proved here), states Kanold's (1941) fact p != r (proved unconditionally for all odd primes r >= 3 in notSpecial_of_prime), and describes unsuccessful attempts at beta = 9, 15, 20, 21, 23 (r = 19, 31, 41, 43, 47, treated in Theorem 2 of the companion paper). The companion paper reports reading it in full (pp. 70-76).
- **Wayne L. McDaniel, Peter Hagis Jr.**, *"Some results concerning the non-existence of odd perfect numbers of the form p^alpha M^{2beta}"* ([doi:10.1080/00150517.1975.12430680](https://doi.org/10.1080/00150517.1975.12430680)) — Excludes beta = 5, 12, 17, 24, 62 (including prime case r = 11 independently proved here), following Steuerwald (1937, beta = 1), Kanold (1941, beta = 2), McDaniel (1970, beta = 1 mod 3), and Hagis and McDaniel (1972, beta = 3). The companion paper reports reading it in full (pp. 25-28); McDaniel (1970) is unread [to check].
- **Patrick A. Brown**, *"More on the Nonexistence of Odd Perfect Numbers of a Certain Form"* ([arXiv:1512.01270](https://arxiv.org/abs/1512.01270), [arXiv:2312.17059](https://arxiv.org/abs/2312.17059), [arXiv:2304.04109](https://arxiv.org/abs/2304.04109)) — Excludes beta = 2 (mod 5) (following Fletcher-Nielsen-Ochem 2012), consulted in the prior-work check alongside Yamada (arXiv:2312.17059) and Gallardo-Rahavandrainy (arXiv:2304.04109). Read in full (pp. 1-9).
- **Tomohiro Yamada**, *"Odd perfect numbers of a special form"* ([doi:10.4064/cm103-2-13](https://doi.org/10.4064/cm103-2-13)) — Lemma 3.1 (p. 305) gives the prime-power form of the counting bound for non-special primes congruent to 1 mod r. Read in full (pp. 303-307).
- **Tomohiro Yamada**, *"On a theorem of Kanold on odd perfect numbers"* ([arXiv:2312.17059](https://arxiv.org/abs/2312.17059)) — Improves Kanold's fourth-power divisibility to t^5 | N for a common divisor t of all 2 beta_i + 1 (Theorem 1); published in Indian J. Pure Appl. Math. 56 (2025), 1278-1284. Read in full (arXiv v2, pp. 1-8).
- **Hans-Joachim Kanold**, *"Untersuchungen über ungerade vollkommene Zahlen"* ([doi:10.1515/crll.1941.183.98](https://doi.org/10.1515/crll.1941.183.98)) — Section IV proves the congruence pi = 1 (mod r) for the special prime when every non-special exponent plus one is a positive power of the same prime r, which implies Theorem 1 of the companion paper (notSpecial_of_prime), and excludes the case in which every non-special exponent is 4 (r = 5). Both are proved here independently (notSpecial_of_prime by a congruence for the divisor sum). The companion paper reports reading it in full (pp. 98-109).
- **R. Steuerwald**, *"Verschärfung einer notwendigen Bedingung für die Existenz einer ungeraden vollkommenen Zahl"* — Its condition, that at least one ordinary exponent be at least four, excludes the case r = 3, which is proved here independently. The companion paper reports reading it in full (pp. 69-72).
- **Peter Hagis Jr., Wayne L. McDaniel**, *"A new result concerning the structure of odd perfect numbers"* ([doi:10.1090/S0002-9939-1972-0292740-5](https://doi.org/10.1090/S0002-9939-1972-0292740-5)) — Excludes the case in which every non-special exponent is 6 (r = 7), which is proved here independently. The companion paper reports reading it in full (pp. 13-15).
