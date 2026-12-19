/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Data.Nat.Factorization.Basic
public import Opn

@[expose] public section

namespace OpnChallenge

/-- Every prime divisor of `N` other than one prime `π` has exponent `r - 1`. -/
def EqualExponents (r N : ℕ) : Prop :=
  ∃ π : ℕ, π.Prime ∧
    ∀ q : ℕ, q.Prime → q ∣ N → q ≠ π → N.factorization q = r - 1

/-- In an odd perfect number whose prime exponents are each odd or `r - 1`,
the prime `r` does not have an odd exponent. -/
def NotSpecial (r : ℕ) : Prop :=
  ∀ N : ℕ, Odd N → N.Perfect →
    (∀ q : ℕ, q.Prime → q ∣ N →
      Odd (N.factorization q) ∨ N.factorization q = r - 1) →
    ¬ Odd (N.factorization r)

/-- Open problem (Euler / Steuerwald / Kanold): no odd perfect number exists
whose prime exponents are each odd or equal to `r - 1` for some odd prime `r ≥ 3`.
Nothing in this package asserts or refutes this proposition. -/
def NoOddPerfectOddOrEqualPrimePred : Prop :=
  ¬ ∃ (r : ℕ), r.Prime ∧ 3 ≤ r ∧ ∃ N : ℕ, Odd N ∧ N.Perfect ∧
      ∀ q : ℕ, q.Prime → q ∣ N → Odd (N.factorization q) ∨ N.factorization q = r - 1

/-- For every odd prime `r ≥ 3`, `r` is not the special prime of an odd
perfect number whose prime exponents are each odd or `r - 1`. -/
theorem notSpecial_of_prime {r : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) :
    NotSpecial r :=
  Opn.notSpecial_of_prime hr hr3

/-- No odd perfect number has equal non-special exponents `r - 1` for any odd
prime `3 ≤ r ≤ 73` (all 20 odd primes through `r = 73`, i.e., `β ≤ 36`). -/
theorem no_odd_perfect_equal_exponents_all_primes_le_73
    (r : ℕ) (hr : r.Prime) (h3 : 3 ≤ r) (h73 : r ≤ 73) :
    ¬ ∃ N : ℕ, Odd N ∧ N.Perfect ∧ EqualExponents r N :=
  Opn.no_odd_perfect_equal_exponents_all_primes_le_73 r hr h3 h73

/-- No odd perfect number has equal non-special exponents `r - 1` for any odd
prime `3 ≤ r ≤ 83` (all 22 odd primes through `r = 83`, i.e., `β ≤ 41`). -/
theorem no_odd_perfect_equal_exponents_all_primes_le_83
    (r : ℕ) (hr : r.Prime) (h3 : 3 ≤ r) (h83 : r ≤ 83) :
    ¬ ∃ N : ℕ, Odd N ∧ N.Perfect ∧ EqualExponents r N :=
  Opn.no_odd_perfect_equal_exponents_all_primes_le_83 r hr h3 h83

/-- No odd perfect number has equal non-special exponents `r - 1` for any odd
prime `89 ≤ r ≤ 167` (all 16 odd primes in `[89, 167]`, i.e., `44 ≤ β ≤ 83`). -/
theorem no_odd_perfect_equal_exponents_89_to_167
    (r : ℕ) (hr : r.Prime) (h89 : 89 ≤ r) (h167 : r ≤ 167) :
    ¬ ∃ N : ℕ, Odd N ∧ N.Perfect ∧ EqualExponents r N :=
  Opn.no_odd_perfect_equal_exponents_89_to_167 r hr h89 h167

/-- No odd perfect number has equal non-special exponents `r - 1` for any odd
prime `3 ≤ r ≤ 167` (all 38 odd primes through `r = 167`, i.e., `β ≤ 83`). -/
theorem no_odd_perfect_equal_exponents_all_primes_le_167
    (r : ℕ) (hr : r.Prime) (h3 : 3 ≤ r) (h167 : r ≤ 167) :
    ¬ ∃ N : ℕ, Odd N ∧ N.Perfect ∧ EqualExponents r N :=
  Opn.no_odd_perfect_equal_exponents_all_primes_le_167 r hr h3 h167

theorem perfect_six : Nat.Perfect 6 := OpnCerts.perfect_six

theorem equalExponents_3_2205 : EqualExponents 3 2205 := OpnCerts.equalExponents_3_2205

theorem equalExponents_19_1937102445 : EqualExponents 19 1937102445 :=
  OpnCerts.equalExponents_19_1937102445

end OpnChallenge
