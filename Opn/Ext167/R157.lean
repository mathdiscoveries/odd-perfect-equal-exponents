/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Ext167.R157Base
public import Opn.Ext167.R157W0
public import Opn.Ext167.R157W1
public import Opn.Ext167.R157W2
public import Opn.Ext167.R157W3
public import Opn.Ext167.R157W4
public import Opn.Ext167.R157W5
public import Opn.Ext167.R157W6
public import Opn.Ext167.R157W7
public import Opn.Ext167.R157W8
public import Opn.Ext167.R157W9
public import Opn.Ext167.R157W10
public import Opn.Ext167.R157W11

@[expose] public section

namespace Ext167.R157

open T2

theorem w2_ok (i : Nat) (hi : i < cert.w2Indices.size) : fastW2At cert i = true := by
  rw [w2_size] at hi
  by_cases h0 : i < 18
  · exact allRange_spec (fastW2At cert) 0 18 w2_chunk_0 i (by omega) (by omega)
  by_cases h1 : i < 31
  · exact allRange_spec (fastW2At cert) 18 13 w2_chunk_1 i (by omega) (by omega)
  by_cases h2 : i < 54
  · exact allRange_spec (fastW2At cert) 31 23 w2_chunk_2 i (by omega) (by omega)
  by_cases h3 : i < 79
  · exact allRange_spec (fastW2At cert) 54 25 w2_chunk_3 i (by omega) (by omega)
  by_cases h4 : i < 96
  · exact allRange_spec (fastW2At cert) 79 17 w2_chunk_4 i (by omega) (by omega)
  by_cases h5 : i < 118
  · exact allRange_spec (fastW2At cert) 96 22 w2_chunk_5 i (by omega) (by omega)
  by_cases h6 : i < 135
  · exact allRange_spec (fastW2At cert) 118 17 w2_chunk_6 i (by omega) (by omega)
  by_cases h7 : i < 155
  · exact allRange_spec (fastW2At cert) 135 20 w2_chunk_7 i (by omega) (by omega)
  by_cases h8 : i < 180
  · exact allRange_spec (fastW2At cert) 155 25 w2_chunk_8 i (by omega) (by omega)
  by_cases h9 : i < 205
  · exact allRange_spec (fastW2At cert) 180 25 w2_chunk_9 i (by omega) (by omega)
  by_cases h10 : i < 224
  · exact allRange_spec (fastW2At cert) 205 19 w2_chunk_10 i (by omega) (by omega)
  exact allRange_spec (fastW2At cert) 224 8 w2_chunk_11 i (by omega) (by omega)

/-- No odd perfect number has equal non-special exponents `157 - 1`. -/
theorem no_odd_perfect_equal_exponents_157 :
    ¬ ∃ N : ℕ, Odd N ∧ N.Perfect ∧ Opn.EqualExponents 157 N :=
  Opn.fastCert_sound cert head_ok primes_ok phi_ok w2_ok cases_ok owed_ok

end Ext167.R157
