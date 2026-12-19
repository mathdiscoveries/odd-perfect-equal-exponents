/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Ext167.R131Base
public import Opn.Ext167.R131W0
public import Opn.Ext167.R131W1
public import Opn.Ext167.R131W2
public import Opn.Ext167.R131W3
public import Opn.Ext167.R131W4
public import Opn.Ext167.R131W5
public import Opn.Ext167.R131W6
public import Opn.Ext167.R131W7
public import Opn.Ext167.R131W8
public import Opn.Ext167.R131W9

@[expose] public section

namespace Ext167.R131

open T2

theorem w2_ok (i : Nat) (hi : i < cert.w2Indices.size) : fastW2At cert i = true := by
  rw [w2_size] at hi
  by_cases h0 : i < 25
  · exact allRange_spec (fastW2At cert) 0 25 w2_chunk_0 i (by omega) (by omega)
  by_cases h1 : i < 47
  · exact allRange_spec (fastW2At cert) 25 22 w2_chunk_1 i (by omega) (by omega)
  by_cases h2 : i < 72
  · exact allRange_spec (fastW2At cert) 47 25 w2_chunk_2 i (by omega) (by omega)
  by_cases h3 : i < 97
  · exact allRange_spec (fastW2At cert) 72 25 w2_chunk_3 i (by omega) (by omega)
  by_cases h4 : i < 102
  · exact allRange_spec (fastW2At cert) 97 5 w2_chunk_4 i (by omega) (by omega)
  by_cases h5 : i < 103
  · exact allRange_spec (fastW2At cert) 102 1 w2_chunk_5 i (by omega) (by omega)
  by_cases h6 : i < 126
  · exact allRange_spec (fastW2At cert) 103 23 w2_chunk_6 i (by omega) (by omega)
  by_cases h7 : i < 151
  · exact allRange_spec (fastW2At cert) 126 25 w2_chunk_7 i (by omega) (by omega)
  by_cases h8 : i < 176
  · exact allRange_spec (fastW2At cert) 151 25 w2_chunk_8 i (by omega) (by omega)
  exact allRange_spec (fastW2At cert) 176 3 w2_chunk_9 i (by omega) (by omega)

/-- No odd perfect number has equal non-special exponents `131 - 1`. -/
theorem no_odd_perfect_equal_exponents_131 :
    ¬ ∃ N : ℕ, Odd N ∧ N.Perfect ∧ Opn.EqualExponents 131 N :=
  Opn.fastCert_sound cert head_ok primes_ok phi_ok w2_ok cases_ok owed_ok

end Ext167.R131
