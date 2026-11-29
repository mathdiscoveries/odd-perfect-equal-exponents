/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Kanold
public import Mathlib.Algebra.BigOperators.ModEq

@[expose] public section

namespace EqualExponentCompanion

/-- For an odd prime parameter, the power of the parameter and its
geometric sum occur together as a single divisor. -/
theorem forcedDivisor {r N : ℕ}
    (hr : r.Prime) (hr3 : 3 ≤ r) (hN : Odd N) (hperf : N.Perfect)
    (hexp : Opn.EqualExponents r N) :
    r ^ (r - 1) * (∑ i ∈ Finset.range r, r ^ i) ∣ N := by
  obtain ⟨π, hπ, h⟩ := hexp
  have hodd : r % 2 = 1 := by
    rcases hr.eq_two_or_odd with ht | ho
    · omega
    · exact ho
  have heven : ∀ q, q.Prime → q ∣ N → q ≠ π → Even (N.factorization q) := by
    intro q hq hqN hneq
    rw [h q hq hqN hneq]
    exact ⟨(r - 1) / 2, by omega⟩
  have hπodd := (Opn.special_prime hN hperf hπ heven).2.1
  have hrN := Opn.r_dvd hN hperf hπ hr hr3 h
  have hrπ : r ≠ π := by
    rintro rfl
    apply Opn.notSpecial_of_prime hr hr3 N hN hperf _ hπodd
    intro q hq hqN
    by_cases heq : q = r
    · exact Or.inl (heq ▸ hπodd)
    · exact Or.inr (h q hq hqN heq)
  have hval := h r hr hrN hrπ
  have hpow : r ^ (r - 1) ∣ N := by
    rw [← hval]
    exact Nat.ordProj_dvd N r
  have hgeom := Opn.geom_dvd hN hperf hr hrN (by omega : 1 ≤ r) hodd hval
  have hcop : r.Coprime (∑ i ∈ Finset.range r, r ^ i) := by
    apply hr.coprime_iff_not_dvd.mpr
    rw [Nat.dvd_iff_mod_eq_zero, Opn.geom_mod_self (by omega) hr.two_le]
    decide
  exact (hcop.pow_left _).mul_dvd_of_dvd_of_dvd hpow hgeom

private theorem geom_split (r k : ℕ) :
    ∃ c, (∑ i ∈ Finset.range (k + 2), r ^ i) = 1 + r + r ^ 2 * c := by
  induction k with
  | zero =>
    exact ⟨0, by simp [Finset.sum_range_succ]⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c + r ^ k, ?_⟩
    rw [show k + 1 + 2 = (k + 2) + 1 by omega, Finset.sum_range_succ, hc,
      pow_add]
    ring

/-- Some prime divisor of the geometric sum is one modulo r but
ceases to be one modulo the square of r. This is a statement about
the integer geometric sum itself and needs no perfect-number hypothesis. -/
theorem primeAtFirstPower {r : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r) :
    ∃ q : ℕ, q.Prime ∧ q ∣ (∑ i ∈ Finset.range r, r ^ i) ∧
      q % r = 1 ∧ q % (r ^ 2) ≠ 1 := by
  classical
  let S := ∑ i ∈ Finset.range r, r ^ i
  obtain ⟨c, hc⟩ := geom_split r (r - 2)
  rw [show r - 2 + 2 = r by omega] at hc
  have hS : S = 1 + r + r ^ 2 * c := hc
  have hpos : S ≠ 0 := by omega
  have hlt : 1 + r < r ^ 2 := by nlinarith
  have hrem : S % r ^ 2 = 1 + r := by
    rw [hS, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have hrrem : S % r = 1 := Opn.geom_mod_self (by omega) hr.two_le
  by_contra! hall
  have hone : S ≡ 1 [MOD r ^ 2] := by
    conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hpos]
    apply Nat.ModEq.prod_one
    intro q hq
    have hp := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    have hneq : q ≠ r := by
      rintro rfl
      exact (by omega : S % q ≠ 0) (Nat.dvd_iff_mod_eq_zero.mp hd)
    have hq1 := (Opn.prime_dvd_geom hr hp hd).resolve_left hneq
    have hq2 : q ≡ 1 [MOD r ^ 2] := by
      show q % r ^ 2 = 1 % r ^ 2
      rw [Nat.mod_eq_of_lt (by omega : 1 < r ^ 2)]
      exact hall q hp hd hq1
    simpa using hq2.pow (S.factorization q)
  have hbad : S % r ^ 2 = 1 % r ^ 2 := hone
  rw [hrem, Nat.mod_eq_of_lt (by omega : 1 < r ^ 2)] at hbad
  omega

/-- In the equal-exponent setting that prime divides the putative perfect number. -/
theorem forcedPrimeAtFirstPower {r N : ℕ}
    (hr : r.Prime) (hr3 : 3 ≤ r) (hN : Odd N) (hperf : N.Perfect)
    (hexp : Opn.EqualExponents r N) :
    ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ q % r = 1 ∧ q % (r ^ 2) ≠ 1 := by
  obtain ⟨q, hq, hd, h₁, h₂⟩ := primeAtFirstPower hr hr3
  have hprod := forcedDivisor hr hr3 hN hperf hexp
  exact ⟨q, hq, (hd.trans (dvd_mul_left _ _)).trans hprod, h₁, h₂⟩

end EqualExponentCompanion
