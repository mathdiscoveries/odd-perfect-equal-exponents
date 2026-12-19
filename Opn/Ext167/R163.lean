/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Ext167.R163Base
public import Opn.Ext167.R163W0
public import Opn.Ext167.R163W1
public import Opn.Ext167.R163W2
public import Opn.Ext167.R163W3
public import Opn.Ext167.R163W4
public import Opn.Ext167.R163W5
public import Opn.Ext167.R163W6
public import Opn.Ext167.R163W7
public import Opn.Ext167.R163W8
public import Opn.Ext167.R163W9
public import Opn.Ext167.R163W10
public import Opn.Ext167.R163W11

@[expose] public section

namespace Ext167.R163

open T2

theorem w2_ok (i : Nat) (hi : i < cert.w2Indices.size) : fastW2At cert i = true := by
  rw [w2_size] at hi
  by_cases h0 : i < 25
  · exact allRange_spec (fastW2At cert) 0 25 w2_chunk_0 i (by omega) (by omega)
  by_cases h1 : i < 41
  · exact allRange_spec (fastW2At cert) 25 16 w2_chunk_1 i (by omega) (by omega)
  by_cases h2 : i < 62
  · exact allRange_spec (fastW2At cert) 41 21 w2_chunk_2 i (by omega) (by omega)
  by_cases h3 : i < 75
  · exact allRange_spec (fastW2At cert) 62 13 w2_chunk_3 i (by omega) (by omega)
  by_cases h4 : i < 84
  · exact allRange_spec (fastW2At cert) 75 9 w2_chunk_4 i (by omega) (by omega)
  by_cases h5 : i < 104
  · exact allRange_spec (fastW2At cert) 84 20 w2_chunk_5 i (by omega) (by omega)
  by_cases h6 : i < 120
  · exact allRange_spec (fastW2At cert) 104 16 w2_chunk_6 i (by omega) (by omega)
  by_cases h7 : i < 139
  · exact allRange_spec (fastW2At cert) 120 19 w2_chunk_7 i (by omega) (by omega)
  by_cases h8 : i < 164
  · exact allRange_spec (fastW2At cert) 139 25 w2_chunk_8 i (by omega) (by omega)
  by_cases h9 : i < 188
  · exact allRange_spec (fastW2At cert) 164 24 w2_chunk_9 i (by omega) (by omega)
  by_cases h10 : i < 209
  · exact allRange_spec (fastW2At cert) 188 21 w2_chunk_10 i (by omega) (by omega)
  exact allRange_spec (fastW2At cert) 209 18 w2_chunk_11 i (by omega) (by omega)

/-- No odd perfect number has equal non-special exponents `163 - 1`. -/
theorem no_odd_perfect_equal_exponents_163 :
    ¬ ∃ N : ℕ, Odd N ∧ N.Perfect ∧ Opn.EqualExponents 163 N :=
  Opn.fastCert_sound cert head_ok primes_ok phi_ok w2_ok cases_ok owed_ok

end Ext167.R163
