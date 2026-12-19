/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Ext167.R103Base
public import Opn.Ext167.R103W0
public import Opn.Ext167.R103W1
public import Opn.Ext167.R103W2
public import Opn.Ext167.R103W3
public import Opn.Ext167.R103W4

@[expose] public section

namespace Ext167.R103

open T2

theorem w2_ok (i : Nat) (hi : i < cert.w2Indices.size) : fastW2At cert i = true := by
  rw [w2_size] at hi
  by_cases h0 : i < 25
  · exact allRange_spec (fastW2At cert) 0 25 w2_chunk_0 i (by omega) (by omega)
  by_cases h1 : i < 50
  · exact allRange_spec (fastW2At cert) 25 25 w2_chunk_1 i (by omega) (by omega)
  by_cases h2 : i < 75
  · exact allRange_spec (fastW2At cert) 50 25 w2_chunk_2 i (by omega) (by omega)
  by_cases h3 : i < 100
  · exact allRange_spec (fastW2At cert) 75 25 w2_chunk_3 i (by omega) (by omega)
  exact allRange_spec (fastW2At cert) 100 5 w2_chunk_4 i (by omega) (by omega)

/-- No odd perfect number has equal non-special exponents `103 - 1`. -/
theorem no_odd_perfect_equal_exponents_103 :
    ¬ ∃ N : ℕ, Odd N ∧ N.Perfect ∧ Opn.EqualExponents 103 N :=
  Opn.fastCert_sound cert head_ok primes_ok phi_ok w2_ok cases_ok owed_ok

end Ext167.R103
