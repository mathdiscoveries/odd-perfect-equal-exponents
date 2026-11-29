/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.TheoremS
public import Opn.Extension79.Case0
public import Opn.Extension79.Case1
public import Opn.Extension79.Case2
public import Opn.Extension79.Case3
public import Opn.Extension79.Case4
public import Opn.Extension79.Case5
public import Opn.Extension79.Case6
public import Opn.Extension79.Case7
public import Opn.Extension79.Case8
public import Opn.Extension79.Case9
public import Opn.Extension79.Case10
public import Opn.Extension79.Case11
public import Opn.Extension79.Case12

@[expose] public section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

open T2

namespace Extension79

theorem allSteps (i : Nat) (hi : i < cert.cases.length) : ∀ k, k < stepsLen cert i → sAt cert i k = true :=
  match i, hi with
  | 0, _ => stepPass0
  | 1, _ => stepPass1
  | 2, _ => stepPass2
  | 3, _ => stepPass3
  | 4, _ => stepPass4
  | 5, _ => stepPass5
  | 6, _ => stepPass6
  | 7, _ => stepPass7
  | 8, _ => stepPass8
  | 9, _ => stepPass9
  | 10, _ => stepPass10
  | 11, _ => stepPass11
  | 12, _ => stepPass12
  | m + 13, h => absurd h (by rw [nc]; omega)

theorem allRows (i : Nat) (hi : i < cert.cases.length) : ∀ k, k < countedLen cert i → kAt cert i k = true :=
  match i, hi with
  | 0, _ => rowPass0
  | 1, _ => rowPass1
  | 2, _ => rowPass2
  | 3, _ => rowPass3
  | 4, _ => rowPass4
  | 5, _ => rowPass5
  | 6, _ => rowPass6
  | 7, _ => rowPass7
  | 8, _ => rowPass8
  | 9, _ => rowPass9
  | 10, _ => rowPass10
  | 11, _ => rowPass11
  | 12, _ => rowPass12
  | m + 13, h => absurd h (by rw [nc]; omega)

theorem allNeeds (i : Nat) (hi : i < cert.cases.length) : nAt cert i = true :=
  match i, hi with
  | 0, _ => need0
  | 1, _ => need1
  | 2, _ => need2
  | 3, _ => need3
  | 4, _ => need4
  | 5, _ => need5
  | 6, _ => need6
  | 7, _ => need7
  | 8, _ => need8
  | 9, _ => need9
  | 10, _ => need10
  | 11, _ => need11
  | 12, _ => need12
  | m + 13, h => absurd h (by rw [nc]; omega)

theorem accepted : checkCert cert = true :=
  checkCert_of_parts cert head primesPass shape allSteps allRows allNeeds owed

theorem no_odd_perfect_equal_exponents_79 :
    ¬ ∃ N : ℕ, Odd N ∧ N.Perfect ∧ Opn.EqualExponents 79 N :=
  Opn.sound cert accepted rfl

end Extension79
