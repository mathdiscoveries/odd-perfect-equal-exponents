# Informal Mathematical Statements for `Opn` (`odd-perfect-equal-exponents`)

Source: Companion paper *"Odd Perfect Numbers with Equal Non-Special Exponents r - 1: Exclusion Through 167"* (`draft3`, `hughes-odd-perfect-equal-exponents-draft3.tex`, Definitions and Main Results).

## Definitions

1. **Equal exponents (`OpnChallenge.EqualExponents r N`):** Let `r` and `N` be natural numbers. `N` has equal non-special exponents `r - 1` when there exists a prime `π` such that every prime `q ≠ π` dividing `N` has `p`-adic valuation `v_q(N) = r - 1` (`N.factorization q = r - 1`). In Mathlib, `N.Perfect` means `N > 0` and the sum of proper divisors of `N` equals `N` (equivalently `σ(N) = 2N` for `N > 0`).
2. **Not special (`OpnChallenge.NotSpecial r`):** In any odd perfect number `N` such that every prime `q` dividing `N` has either `v_q(N)` odd or `v_q(N) = r - 1`, the prime `r` does not have an odd exponent (`¬ Odd (N.factorization r)`).
3. **Open problem (`OpnChallenge.NoOddPerfectOddOrEqualPrimePred`):** Does there exist an odd perfect number `N` whose prime exponents are each odd or equal to `r - 1` for some odd prime `r ≥ 3`? (Equivalently, `NoOddPerfectOddOrEqualPrimePred` asserts that no such odd perfect number exists; whether any odd perfect number exists — or any equal-exponent odd perfect number for odd primes `r ≥ 173` — remains open.)

## Compared Statements (`Challenge.lean` / `Solution.lean` / `comparator.json`)

1. **`OpnChallenge.notSpecial_of_prime` (Theorem 1, `thm:kanold`):** For every prime `r ≥ 3`, `NotSpecial r` holds: in any odd perfect number `N` whose prime exponents are each odd or equal to `r - 1`, `v_r(N)` is not odd.
2. **`OpnChallenge.no_odd_perfect_equal_exponents_all_primes_le_73` (Sub-range of Theorem 2):** For every prime `r` with `3 ≤ r ≤ 73` (all 20 odd primes through `73`, i.e., `β = (r - 1)/2 ≤ 36`), there is no odd perfect number `N` with equal non-special exponents `r - 1`.
3. **`OpnChallenge.no_odd_perfect_equal_exponents_all_primes_le_83` (Theorem 2, `thm:kernel`):** For every prime `r` with `3 ≤ r ≤ 83` (all 22 odd primes through `83`, i.e., `β ≤ 41`), there is no odd perfect number `N` with equal non-special exponents `r - 1`.
4. **`OpnChallenge.no_odd_perfect_equal_exponents_89_to_167` (Theorem 3, `thm:main167`):** For every prime `r` with `89 ≤ r ≤ 167` (all 16 odd primes in `[89, 167]`, i.e., `44 ≤ β ≤ 83`), there is no odd perfect number `N` with equal non-special exponents `r - 1`.
5. **`OpnChallenge.no_odd_perfect_equal_exponents_all_primes_le_167` (Unified Main Theorem, Theorems 2 + 3 combined):** For every prime `r` with `3 ≤ r ≤ 167` (all 38 odd primes through `167`, i.e., `1 ≤ β ≤ 83`), there is no odd perfect number `N` with equal non-special exponents `r - 1`.
6. **`OpnChallenge.perfect_six` (Section 2 predicate example):** The natural number `6` is perfect (`Nat.Perfect 6`, since `1 + 2 + 3 = 6`).
7. **`OpnChallenge.equalExponents_3_2205` (Section 2 predicate example, existence-only):** `2205 = 3^2 · 5 · 7^2` satisfies `EqualExponents 3 2205` (existential statement: there exists a special prime `π`, witnessed by `π = 5` in the implementation proof `Opn/Certs3To73.lean`).
8. **`OpnChallenge.equalExponents_19_1937102445` (Section 2 predicate example, existence-only):** `1937102445 = 3^18 · 5` satisfies `EqualExponents 19 1937102445` (existential statement: there exists a special prime `π`, witnessed by `π = 5` in the implementation proof `Opn/Certs3To73.lean`).

## Additional Non-Compared Library Results (`Opn/ForcedDivisor.lean`, `Opn/LemmaR.lean`)

- `Opn.r_dvd`: Under `H(r)`, `r ∣ N`.
- `EqualExponentCompanion.forcedDivisor`: Under `H(r)`, `r ^ (r - 1) * (∑ i ∈ Finset.range r, r ^ i) ∣ N`.
- `EqualExponentCompanion.primeAtFirstPower`: For every prime `r ≥ 3`, there exists a prime `q` dividing `∑ i ∈ Finset.range r, r ^ i` with `q ≡ 1 (mod r)` and `q ≢ 1 (mod r^2)`.
