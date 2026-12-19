/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Ext167.R137Base
public import Opn.Ext167.R137W0
public import Opn.Ext167.R137W1
public import Opn.Ext167.R137W2
public import Opn.Ext167.R137W3
public import Opn.Ext167.R137W4
public import Opn.Ext167.R137W5
public import Opn.Ext167.R137W6
public import Opn.Ext167.R137W7

@[expose] public section

namespace Ext167.R137

open T2

theorem w2_ok (i : Nat) (hi : i < cert.w2Indices.size) : fastW2At cert i = true := by
  rw [w2_size] at hi
  by_cases h0 : i < 25
  · exact allRange_spec (fastW2At cert) 0 25 w2_chunk_0 i (by omega) (by omega)
  by_cases h1 : i < 49
  · exact allRange_spec (fastW2At cert) 25 24 w2_chunk_1 i (by omega) (by omega)
  by_cases h2 : i < 74
  · exact allRange_spec (fastW2At cert) 49 25 w2_chunk_2 i (by omega) (by omega)
  by_cases h3 : i < 99
  · exact allRange_spec (fastW2At cert) 74 25 w2_chunk_3 i (by omega) (by omega)
  by_cases h4 : i < 118
  · exact allRange_spec (fastW2At cert) 99 19 w2_chunk_4 i (by omega) (by omega)
  by_cases h5 : i < 142
  · exact allRange_spec (fastW2At cert) 118 24 w2_chunk_5 i (by omega) (by omega)
  by_cases h6 : i < 167
  · exact allRange_spec (fastW2At cert) 142 25 w2_chunk_6 i (by omega) (by omega)
  exact allRange_spec (fastW2At cert) 167 7 w2_chunk_7 i (by omega) (by omega)

/-- No odd perfect number has equal non-special exponents `137 - 1`. -/
theorem no_odd_perfect_equal_exponents_137 :
    ¬ ∃ N : ℕ, Odd N ∧ N.Perfect ∧ Opn.EqualExponents 137 N :=
  Opn.fastCert_sound cert head_ok primes_ok phi_ok w2_ok cases_ok owed_ok

end Ext167.R137
