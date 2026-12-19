/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Ext167.R97Base
public import Opn.Ext167.R97W0
public import Opn.Ext167.R97W1
public import Opn.Ext167.R97W2
public import Opn.Ext167.R97W3

@[expose] public section

namespace Ext167.R97

open T2

theorem w2_ok (i : Nat) (hi : i < cert.w2Indices.size) : fastW2At cert i = true := by
  rw [w2_size] at hi
  by_cases h0 : i < 25
  · exact allRange_spec (fastW2At cert) 0 25 w2_chunk_0 i (by omega) (by omega)
  by_cases h1 : i < 50
  · exact allRange_spec (fastW2At cert) 25 25 w2_chunk_1 i (by omega) (by omega)
  by_cases h2 : i < 75
  · exact allRange_spec (fastW2At cert) 50 25 w2_chunk_2 i (by omega) (by omega)
  exact allRange_spec (fastW2At cert) 75 25 w2_chunk_3 i (by omega) (by omega)

/-- No odd perfect number has equal non-special exponents `97 - 1`. -/
theorem no_odd_perfect_equal_exponents_97 :
    ¬ ∃ N : ℕ, Odd N ∧ N.Perfect ∧ Opn.EqualExponents 97 N :=
  Opn.fastCert_sound cert head_ok primes_ok phi_ok w2_ok cases_ok owed_ok

end Ext167.R97
