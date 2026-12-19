/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Window83
public import Opn.Ext167.R89
public import Opn.Ext167.R97
public import Opn.Ext167.R101
public import Opn.Ext167.R103
public import Opn.Ext167.R107
public import Opn.Ext167.R109
public import Opn.Ext167.R113
public import Opn.Ext167.R127
public import Opn.Ext167.R131
public import Opn.Ext167.R137
public import Opn.Ext167.R139
public import Opn.Ext167.R149
public import Opn.Ext167.R151
public import Opn.Ext167.R157
public import Opn.Ext167.R163
public import Opn.Ext167.R167

/-!
Assembles the pure-kernel equal-exponent exclusion across all 16 odd primes
`89 ≤ r ≤ 167` and across the full contiguous range of all 38 odd primes
`3 ≤ r ≤ 167` (`1 ≤ β ≤ 83`).
-/

@[expose] public section

namespace Opn

private def primes89To167 : List ℕ :=
  [89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167]

private theorem primes89To167_check :
    T2.allRange (fun n => !T2.trialPrime n || primes89To167.contains n) 89 79 = true := by
  decide +kernel

private theorem prime_mem_89_to_167 (r : ℕ) (hr : r.Prime) (h89 : 89 ≤ r) (h167 : r ≤ 167) :
    r ∈ primes89To167 := by
  have h1 := T2.allRange_spec
    (fun n => !T2.trialPrime n || primes89To167.contains n) 89 79 primes89To167_check r h89 (by omega)
  have htp : T2.trialPrime r = true := T2.trialPrime_of_prime hr (by show r < 1000000; omega)
  simp only [htp, Bool.not_true, Bool.false_or, List.contains_eq_mem, decide_eq_true_eq] at h1
  exact h1

/-- No odd perfect number has equal non-special exponents `r - 1` for any of
the 16 odd primes `89 ≤ r ≤ 167` (`44 ≤ β ≤ 83`). -/
theorem no_odd_perfect_equal_exponents_89_to_167
    (r : ℕ) (hr : r.Prime) (h89 : 89 ≤ r) (h167 : r ≤ 167) :
    ¬ ∃ N : ℕ, Odd N ∧ N.Perfect ∧ EqualExponents r N := by
  have hmem := prime_mem_89_to_167 r hr h89 h167
  simp only [primes89To167, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Ext167.R89.no_odd_perfect_equal_exponents_89
  · exact Ext167.R97.no_odd_perfect_equal_exponents_97
  · exact Ext167.R101.no_odd_perfect_equal_exponents_101
  · exact Ext167.R103.no_odd_perfect_equal_exponents_103
  · exact Ext167.R107.no_odd_perfect_equal_exponents_107
  · exact Ext167.R109.no_odd_perfect_equal_exponents_109
  · exact Ext167.R113.no_odd_perfect_equal_exponents_113
  · exact Ext167.R127.no_odd_perfect_equal_exponents_127
  · exact Ext167.R131.no_odd_perfect_equal_exponents_131
  · exact Ext167.R137.no_odd_perfect_equal_exponents_137
  · exact Ext167.R139.no_odd_perfect_equal_exponents_139
  · exact Ext167.R149.no_odd_perfect_equal_exponents_149
  · exact Ext167.R151.no_odd_perfect_equal_exponents_151
  · exact Ext167.R157.no_odd_perfect_equal_exponents_157
  · exact Ext167.R163.no_odd_perfect_equal_exponents_163
  · exact Ext167.R167.no_odd_perfect_equal_exponents_167

/-- No odd perfect number has equal non-special exponents `r - 1` for any of
the 38 odd primes `3 ≤ r ≤ 167` (`1 ≤ β ≤ 83`). -/
theorem no_odd_perfect_equal_exponents_all_primes_le_167
    (r : ℕ) (hr : r.Prime) (h3 : 3 ≤ r) (h167 : r ≤ 167) :
    ¬ ∃ N : ℕ, Odd N ∧ N.Perfect ∧ EqualExponents r N := by
  by_cases h83 : r ≤ 83
  · exact no_odd_perfect_equal_exponents_all_primes_le_83 r hr h3 h83
  by_cases h89 : 89 ≤ r
  · exact no_odd_perfect_equal_exponents_89_to_167 r hr h89 h167
  have hlo : 84 ≤ r := by omega
  have hhi : r ≤ 88 := by omega
  interval_cases r <;> exact absurd hr (by decide)

end Opn
