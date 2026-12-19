/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Ext167.R109Base
public import Opn.Ext167.R109W0
public import Opn.Ext167.R109W1
public import Opn.Ext167.R109W2
public import Opn.Ext167.R109W3
public import Opn.Ext167.R109W4
public import Opn.Ext167.R109W5
public import Opn.Ext167.R109W6
public import Opn.Ext167.R109W7
public import Opn.Ext167.R109W8
public import Opn.Ext167.R109W9
public import Opn.Ext167.R109W10

@[expose] public section

namespace Ext167.R109

open T2

theorem w2_ok (i : Nat) (hi : i < cert.w2Indices.size) : fastW2At cert i = true := by
  rw [w2_size] at hi
  by_cases h0 : i < 25
  · exact allRange_spec (fastW2At cert) 0 25 w2_chunk_0 i (by omega) (by omega)
  by_cases h1 : i < 50
  · exact allRange_spec (fastW2At cert) 25 25 w2_chunk_1 i (by omega) (by omega)
  by_cases h2 : i < 75
  · exact allRange_spec (fastW2At cert) 50 25 w2_chunk_2 i (by omega) (by omega)
  by_cases h3 : i < 78
  · exact allRange_spec (fastW2At cert) 75 3 w2_chunk_3 i (by omega) (by omega)
  by_cases h4 : i < 79
  · exact allRange_spec (fastW2At cert) 78 1 w2_chunk_4 i (by omega) (by omega)
  by_cases h5 : i < 103
  · exact allRange_spec (fastW2At cert) 79 24 w2_chunk_5 i (by omega) (by omega)
  by_cases h6 : i < 128
  · exact allRange_spec (fastW2At cert) 103 25 w2_chunk_6 i (by omega) (by omega)
  by_cases h7 : i < 153
  · exact allRange_spec (fastW2At cert) 128 25 w2_chunk_7 i (by omega) (by omega)
  by_cases h8 : i < 178
  · exact allRange_spec (fastW2At cert) 153 25 w2_chunk_8 i (by omega) (by omega)
  by_cases h9 : i < 203
  · exact allRange_spec (fastW2At cert) 178 25 w2_chunk_9 i (by omega) (by omega)
  exact allRange_spec (fastW2At cert) 203 11 w2_chunk_10 i (by omega) (by omega)

/-- No odd perfect number has equal non-special exponents `109 - 1`. -/
theorem no_odd_perfect_equal_exponents_109 :
    ¬ ∃ N : ℕ, Odd N ∧ N.Perfect ∧ Opn.EqualExponents 109 N :=
  Opn.fastCert_sound cert head_ok primes_ok phi_ok w2_ok cases_ok owed_ok

end Ext167.R109
