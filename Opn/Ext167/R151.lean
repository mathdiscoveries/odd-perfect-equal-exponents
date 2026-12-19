/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Ext167.R151Base
public import Opn.Ext167.R151W0
public import Opn.Ext167.R151W1
public import Opn.Ext167.R151W2
public import Opn.Ext167.R151W3
public import Opn.Ext167.R151W4
public import Opn.Ext167.R151W5
public import Opn.Ext167.R151W6

@[expose] public section

namespace Ext167.R151

open T2

theorem w2_ok (i : Nat) (hi : i < cert.w2Indices.size) : fastW2At cert i = true := by
  rw [w2_size] at hi
  by_cases h0 : i < 25
  · exact allRange_spec (fastW2At cert) 0 25 w2_chunk_0 i (by omega) (by omega)
  by_cases h1 : i < 36
  · exact allRange_spec (fastW2At cert) 25 11 w2_chunk_1 i (by omega) (by omega)
  by_cases h2 : i < 61
  · exact allRange_spec (fastW2At cert) 36 25 w2_chunk_2 i (by omega) (by omega)
  by_cases h3 : i < 86
  · exact allRange_spec (fastW2At cert) 61 25 w2_chunk_3 i (by omega) (by omega)
  by_cases h4 : i < 109
  · exact allRange_spec (fastW2At cert) 86 23 w2_chunk_4 i (by omega) (by omega)
  by_cases h5 : i < 134
  · exact allRange_spec (fastW2At cert) 109 25 w2_chunk_5 i (by omega) (by omega)
  exact allRange_spec (fastW2At cert) 134 19 w2_chunk_6 i (by omega) (by omega)

/-- No odd perfect number has equal non-special exponents `151 - 1`. -/
theorem no_odd_perfect_equal_exponents_151 :
    ¬ ∃ N : ℕ, Odd N ∧ N.Perfect ∧ Opn.EqualExponents 151 N :=
  Opn.fastCert_sound cert head_ok primes_ok phi_ok w2_ok cases_ok owed_ok

end Ext167.R151
