/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Ext167.R149Base
public import Opn.Ext167.R149W0
public import Opn.Ext167.R149W1
public import Opn.Ext167.R149W2
public import Opn.Ext167.R149W3
public import Opn.Ext167.R149W4
public import Opn.Ext167.R149W5
public import Opn.Ext167.R149W6
public import Opn.Ext167.R149W7

@[expose] public section

namespace Ext167.R149

open T2

theorem w2_ok (i : Nat) (hi : i < cert.w2Indices.size) : fastW2At cert i = true := by
  rw [w2_size] at hi
  by_cases h0 : i < 25
  · exact allRange_spec (fastW2At cert) 0 25 w2_chunk_0 i (by omega) (by omega)
  by_cases h1 : i < 42
  · exact allRange_spec (fastW2At cert) 25 17 w2_chunk_1 i (by omega) (by omega)
  by_cases h2 : i < 52
  · exact allRange_spec (fastW2At cert) 42 10 w2_chunk_2 i (by omega) (by omega)
  by_cases h3 : i < 53
  · exact allRange_spec (fastW2At cert) 52 1 w2_chunk_3 i (by omega) (by omega)
  by_cases h4 : i < 69
  · exact allRange_spec (fastW2At cert) 53 16 w2_chunk_4 i (by omega) (by omega)
  by_cases h5 : i < 94
  · exact allRange_spec (fastW2At cert) 69 25 w2_chunk_5 i (by omega) (by omega)
  by_cases h6 : i < 119
  · exact allRange_spec (fastW2At cert) 94 25 w2_chunk_6 i (by omega) (by omega)
  exact allRange_spec (fastW2At cert) 119 11 w2_chunk_7 i (by omega) (by omega)

/-- No odd perfect number has equal non-special exponents `149 - 1`. -/
theorem no_odd_perfect_equal_exponents_149 :
    ¬ ∃ N : ℕ, Odd N ∧ N.Perfect ∧ Opn.EqualExponents 149 N :=
  Opn.fastCert_sound cert head_ok primes_ok phi_ok w2_ok cases_ok owed_ok

end Ext167.R149
