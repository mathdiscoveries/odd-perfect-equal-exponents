/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Solution

/-!
Hypothesis-satisfiability witnesses, conditional open-problem receipt, and affirmative/negative
(planted-mutant) definition tests for `OpnChallenge`.
-/

@[expose] public section

namespace Opn.Sanity

/-- Conditional open-problem receipt for `OpnChallenge.notSpecial_of_prime`:
its hypotheses are inhabited if and only if `OpnChallenge.NoOddPerfectOddOrEqualPrimePred`
fails. -/
theorem cond_notSpecial_of_prime :
    (∃ (r : ℕ) (_ : Nat.Prime r) (_ : 3 ≤ r) (N : ℕ) (_ : Odd N) (_ : N.Perfect)
      (_ : ∀ (q : ℕ), Nat.Prime q → q ∣ N → Odd (N.factorization q) ∨ N.factorization q = r - 1),
      True) ↔ ¬ OpnChallenge.NoOddPerfectOddOrEqualPrimePred := by
  constructor
  · rintro ⟨r, hr, hr3, N, hodd, hperf, hexp, _⟩ hne
    exact hne ⟨r, hr, hr3, N, hodd, hperf, hexp⟩
  · intro h
    obtain ⟨r, hr, hr3, N, hodd, hperf, hexp⟩ := not_not.mp h
    exact ⟨r, hr, hr3, N, hodd, hperf, hexp, trivial⟩

/-- Hypothesis-satisfiability witness for `OpnChallenge.no_odd_perfect_equal_exponents_all_primes_le_73` (`r = 3`). -/
theorem no_odd_perfect_equal_exponents_all_primes_le_73_nonvacuous :
    ∃ (r : ℕ) (_ : Nat.Prime r) (_ : 3 ≤ r) (_ : r ≤ 73), True :=
  ⟨3, by decide, by decide, by decide, trivial⟩

/-- Hypothesis-satisfiability witness for `OpnChallenge.no_odd_perfect_equal_exponents_all_primes_le_83` (`r = 79`). -/
theorem no_odd_perfect_equal_exponents_all_primes_le_83_nonvacuous :
    ∃ (r : ℕ) (_ : Nat.Prime r) (_ : 3 ≤ r) (_ : r ≤ 83), True :=
  ⟨79, by decide, by decide, by decide, trivial⟩

/-- Hypothesis-satisfiability witness for `OpnChallenge.no_odd_perfect_equal_exponents_89_to_167` (`r = 89`). -/
theorem no_odd_perfect_equal_exponents_89_to_167_nonvacuous :
    ∃ (r : ℕ) (_ : Nat.Prime r) (_ : 89 ≤ r) (_ : r ≤ 167), True :=
  ⟨89, by decide, by decide, by decide, trivial⟩

/-- Hypothesis-satisfiability witness for `OpnChallenge.no_odd_perfect_equal_exponents_all_primes_le_167` (`r = 3`). -/
theorem no_odd_perfect_equal_exponents_all_primes_le_167_nonvacuous :
    ∃ (r : ℕ) (_ : Nat.Prime r) (_ : 3 ≤ r) (_ : r ≤ 167), True :=
  ⟨3, by decide, by decide, by decide, trivial⟩

/-- Affirmative test: `OpnChallenge.NotSpecial 3` holds. -/
theorem affirmative_notSpecial_3 : OpnChallenge.NotSpecial 3 :=
  OpnChallenge.notSpecial_of_prime (by decide) (by decide)

/-- Negative test: `OpnChallenge.NotSpecial 3` is not equivalent to `False`. -/
theorem negative_notSpecial_3_ne_false : OpnChallenge.NotSpecial 3 ≠ False := by
  intro h
  have : False := h ▸ affirmative_notSpecial_3
  exact this

/-- Affirmative test: `2205 = 3^2 * 5 * 7^2` satisfies `EqualExponents 3 2205`. -/
theorem affirmative_equalExponents_3_2205 : OpnChallenge.EqualExponents 3 2205 :=
  OpnChallenge.equalExponents_3_2205

/-- Affirmative test: `1937102445 = 3^18 * 5` satisfies `EqualExponents 19 1937102445`. -/
theorem affirmative_equalExponents_19_1937102445 : OpnChallenge.EqualExponents 19 1937102445 :=
  OpnChallenge.equalExponents_19_1937102445

/-- Affirmative test at the upper endpoint `r = 167`: `N = 3^166 * 5` is odd, `> 1`,
and satisfies `EqualExponents 167 N` with special prime `π = 5`. -/
theorem affirmative_equalExponents_167 :
    ∃ N : ℕ, Odd N ∧ 1 < N ∧ OpnChallenge.EqualExponents 167 N := by
  refine ⟨3 ^ 166 * 5, ?_, ?_, 5, by decide, ?_⟩
  · exact (Odd.pow (by decide : Odd 3)).mul (by decide : Odd 5)
  · have h1 : 1 ≤ 3 ^ 166 := Nat.one_le_pow _ _ (by omega)
    omega
  · intro q hq hqd hq5
    have hq3 : q = 3 := by
      rcases hq.dvd_mul.mp hqd with h1 | h2
      · exact (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp
          (hq.dvd_of_dvd_pow h1)
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 5)).mp h2) hq5
    subst hq3
    rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
      Nat.Prime.factorization_pow (by decide : Nat.Prime 3), Finsupp.single_eq_same,
      Nat.Prime.factorization (by decide : Nat.Prime 5),
      Finsupp.single_eq_of_ne (by decide : (3 : ℕ) ≠ 5)]
    rfl

/-- Planted-mutant negative test: `105 = 3 * 5 * 7` does not satisfy `EqualExponents 3 105`
(at least two prime divisors different from any single `π` have exponent `1 ≠ 2`). -/
theorem mutant_not_equalExponents_3_105 : ¬ OpnChallenge.EqualExponents 3 105 := by
  rintro ⟨π, -, h⟩
  by_cases h3 : (3 : ℕ) = π
  · have h5 := h 5 (by decide) (by decide) (by omega)
    have hv5 : (105 : ℕ).factorization 5 = 1 := by
      have : (105 : ℕ) = 5 * 21 := by norm_num
      rw [this, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
        Nat.Prime.factorization_self (by decide : Nat.Prime 5)]
      have hnd : ¬ (5 : ℕ) ∣ 21 := by decide
      rw [Nat.factorization_eq_zero_of_not_dvd hnd]
    omega
  · have h3' := h 3 (by decide) (by decide) h3
    have hv3 : (105 : ℕ).factorization 3 = 1 := by
      have : (105 : ℕ) = 3 * 35 := by norm_num
      rw [this, Nat.factorization_mul (by omega) (by omega), Finsupp.add_apply,
        Nat.Prime.factorization_self (by decide : Nat.Prime 3)]
      have hnd : ¬ (3 : ℕ) ∣ 35 := by decide
      rw [Nat.factorization_eq_zero_of_not_dvd hnd]
    omega

end Opn.Sanity
