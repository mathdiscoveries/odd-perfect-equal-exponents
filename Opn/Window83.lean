/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Certs3To73
public import Opn.C71All
public import Opn.Prime79
public import Opn.Prime83

@[expose] public section

namespace Opn

private theorem no_odd_perfect_equal_exponents_71 :
    ¬ ∃ N : ℕ, Odd N ∧ N.Perfect ∧ EqualExponents 71 N :=
  Opn.sound _root_.cert71 _root_.cert71_checked rfl

/-- No odd perfect number has equal non-special exponents `r - 1` for any odd
prime `3 ≤ r ≤ 73` (all 20 odd primes through `r = 73`, i.e., `β ≤ 36`). -/
theorem no_odd_perfect_equal_exponents_all_primes_le_73
    (r : ℕ) (hr : r.Prime) (h3 : 3 ≤ r) (h73 : r ≤ 73) :
    ¬ ∃ N : ℕ, Odd N ∧ N.Perfect ∧ EqualExponents r N := by
  interval_cases r
  · exact OpnCerts.no_odd_perfect_equal_exponents_3
  · exact absurd hr (by decide)
  · exact OpnCerts.no_odd_perfect_equal_exponents_5
  · exact absurd hr (by decide)
  · exact OpnCerts.no_odd_perfect_equal_exponents_7
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact OpnCerts.no_odd_perfect_equal_exponents_11
  · exact absurd hr (by decide)
  · exact OpnCerts.no_odd_perfect_equal_exponents_13
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact OpnCerts.no_odd_perfect_equal_exponents_17
  · exact absurd hr (by decide)
  · exact OpnCerts.no_odd_perfect_equal_exponents_19
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact OpnCerts.no_odd_perfect_equal_exponents_23
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact OpnCerts.no_odd_perfect_equal_exponents_29
  · exact absurd hr (by decide)
  · exact OpnCerts.no_odd_perfect_equal_exponents_31
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact OpnCerts.no_odd_perfect_equal_exponents_37
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact OpnCerts.no_odd_perfect_equal_exponents_41
  · exact absurd hr (by decide)
  · exact OpnCerts.no_odd_perfect_equal_exponents_43
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact OpnCerts.no_odd_perfect_equal_exponents_47
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact OpnCerts.no_odd_perfect_equal_exponents_53
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact OpnCerts.no_odd_perfect_equal_exponents_59
  · exact absurd hr (by decide)
  · exact OpnCerts.no_odd_perfect_equal_exponents_61
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact OpnCerts.no_odd_perfect_equal_exponents_67
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact absurd hr (by decide)
  · exact no_odd_perfect_equal_exponents_71
  · exact absurd hr (by decide)
  · exact OpnCerts.no_odd_perfect_equal_exponents_73

/-- The certified interval, extended by the two successive primes `79` and `83`
(all 22 odd primes `3 ≤ r ≤ 83`, i.e., `1 ≤ β ≤ 41`). -/
theorem no_odd_perfect_equal_exponents_all_primes_le_83
    (r : ℕ) (hr : r.Prime) (h3 : 3 ≤ r) (h83 : r ≤ 83) :
    ¬ ∃ N : ℕ, Odd N ∧ N.Perfect ∧ EqualExponents r N := by
  by_cases h73 : r ≤ 73
  · exact no_odd_perfect_equal_exponents_all_primes_le_73 r hr h3 h73
  have h74 : 74 ≤ r := by omega
  interval_cases r <;> first
    | exact Extension79.no_odd_perfect_equal_exponents_79
    | exact Extension83.no_odd_perfect_equal_exponents_83
    | exact absurd hr (by decide)

end Opn
