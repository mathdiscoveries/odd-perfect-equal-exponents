/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Ext167.R167Base
public import Opn.Ext167.R167W0
public import Opn.Ext167.R167W1
public import Opn.Ext167.R167W2
public import Opn.Ext167.R167W3
public import Opn.Ext167.R167W4
public import Opn.Ext167.R167W5
public import Opn.Ext167.R167W6
public import Opn.Ext167.R167W7
public import Opn.Ext167.R167W8
public import Opn.Ext167.R167W9
public import Opn.Ext167.R167W10
public import Opn.Ext167.R167W11
public import Opn.Ext167.R167W12
public import Opn.Ext167.R167W13
public import Opn.Ext167.R167W14
public import Opn.Ext167.R167W15

@[expose] public section

namespace Ext167.R167

open T2

theorem w2_ok (i : Nat) (hi : i < cert.w2Indices.size) : fastW2At cert i = true := by
  rw [w2_size] at hi
  by_cases h0 : i < 16
  · exact allRange_spec (fastW2At cert) 0 16 w2_chunk_0 i (by omega) (by omega)
  by_cases h1 : i < 36
  · exact allRange_spec (fastW2At cert) 16 20 w2_chunk_1 i (by omega) (by omega)
  by_cases h2 : i < 52
  · exact allRange_spec (fastW2At cert) 36 16 w2_chunk_2 i (by omega) (by omega)
  by_cases h3 : i < 60
  · exact allRange_spec (fastW2At cert) 52 8 w2_chunk_3 i (by omega) (by omega)
  by_cases h4 : i < 72
  · exact allRange_spec (fastW2At cert) 60 12 w2_chunk_4 i (by omega) (by omega)
  by_cases h5 : i < 90
  · exact allRange_spec (fastW2At cert) 72 18 w2_chunk_5 i (by omega) (by omega)
  by_cases h6 : i < 106
  · exact allRange_spec (fastW2At cert) 90 16 w2_chunk_6 i (by omega) (by omega)
  by_cases h7 : i < 114
  · exact allRange_spec (fastW2At cert) 106 8 w2_chunk_7 i (by omega) (by omega)
  by_cases h8 : i < 124
  · exact allRange_spec (fastW2At cert) 114 10 w2_chunk_8 i (by omega) (by omega)
  by_cases h9 : i < 135
  · exact allRange_spec (fastW2At cert) 124 11 w2_chunk_9 i (by omega) (by omega)
  by_cases h10 : i < 155
  · exact allRange_spec (fastW2At cert) 135 20 w2_chunk_10 i (by omega) (by omega)
  by_cases h11 : i < 179
  · exact allRange_spec (fastW2At cert) 155 24 w2_chunk_11 i (by omega) (by omega)
  by_cases h12 : i < 204
  · exact allRange_spec (fastW2At cert) 179 25 w2_chunk_12 i (by omega) (by omega)
  by_cases h13 : i < 225
  · exact allRange_spec (fastW2At cert) 204 21 w2_chunk_13 i (by omega) (by omega)
  by_cases h14 : i < 239
  · exact allRange_spec (fastW2At cert) 225 14 w2_chunk_14 i (by omega) (by omega)
  exact allRange_spec (fastW2At cert) 239 1 w2_chunk_15 i (by omega) (by omega)

/-- No odd perfect number has equal non-special exponents `167 - 1`. -/
theorem no_odd_perfect_equal_exponents_167 :
    ¬ ∃ N : ℕ, Odd N ∧ N.Perfect ∧ Opn.EqualExponents 167 N :=
  Opn.fastCert_sound cert head_ok primes_ok phi_ok w2_ok cases_ok owed_ok

end Ext167.R167
