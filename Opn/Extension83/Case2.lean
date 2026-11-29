/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Extension83.Data
import Opn.Extension79.Case10

@[expose] public section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

open T2

namespace Extension83

theorem need2 : nAt cert 2 = true := by decide +kernel

theorem stepLen2 : stepsLen cert 2 = 29 := by decide +kernel

theorem step2_0 : sAt cert 2 0 = true := by decide +kernel

theorem step2_1 : sAt cert 2 1 = true := by decide +kernel

theorem step2_2 : sAt cert 2 2 = true := by decide +kernel

theorem step2_3 : sAt cert 2 3 = true := by decide +kernel

theorem step2_4 : sAt cert 2 4 = true := by decide +kernel

theorem step2_5 : sAt cert 2 5 = true := by decide +kernel

theorem step2_6 : sAt cert 2 6 = true := by decide +kernel

theorem step2_7 : sAt cert 2 7 = true := by decide +kernel

theorem step2_8 : sAt cert 2 8 = true := by decide +kernel

theorem step2_9 : sAt cert 2 9 = true := by decide +kernel

theorem step2_10 : sAt cert 2 10 = true := by decide +kernel

theorem step2_11 : sAt cert 2 11 = true := by decide +kernel

theorem step2_12 : sAt cert 2 12 = true := by decide +kernel

theorem step2_13 : sAt cert 2 13 = true := by decide +kernel

theorem step2_14 : sAt cert 2 14 = true := by decide +kernel

theorem step2_15 : sAt cert 2 15 = true := by decide +kernel

theorem step2_16 : sAt cert 2 16 = true := by decide +kernel

theorem step2_17 : sAt cert 2 17 = true := by decide +kernel

theorem step2_18 : sAt cert 2 18 = true := by decide +kernel

theorem step2_19 : sAt cert 2 19 = true := by decide +kernel

theorem step2_20 : sAt cert 2 20 = true := by decide +kernel

theorem step2_21 : sAt cert 2 21 = true := by decide +kernel

theorem step2_22 : sAt cert 2 22 = true := by decide +kernel

theorem step2_23 : sAt cert 2 23 = true := by decide +kernel

theorem step2_24 : sAt cert 2 24 = true := by decide +kernel

theorem step2_25 : sAt cert 2 25 = true := by decide +kernel

theorem step2_26 : sAt cert 2 26 = true := by decide +kernel

theorem step2_27 : sAt cert 2 27 = true := by decide +kernel

theorem step2_28 : sAt cert 2 28 = true := by decide +kernel

theorem stepPass2 (i : Nat) (hi : i < stepsLen cert 2) : sAt cert 2 i = true :=
  match i, hi with
  | 0, _ => step2_0
  | 1, _ => step2_1
  | 2, _ => step2_2
  | 3, _ => step2_3
  | 4, _ => step2_4
  | 5, _ => step2_5
  | 6, _ => step2_6
  | 7, _ => step2_7
  | 8, _ => step2_8
  | 9, _ => step2_9
  | 10, _ => step2_10
  | 11, _ => step2_11
  | 12, _ => step2_12
  | 13, _ => step2_13
  | 14, _ => step2_14
  | 15, _ => step2_15
  | 16, _ => step2_16
  | 17, _ => step2_17
  | 18, _ => step2_18
  | 19, _ => step2_19
  | 20, _ => step2_20
  | 21, _ => step2_21
  | 22, _ => step2_22
  | 23, _ => step2_23
  | 24, _ => step2_24
  | 25, _ => step2_25
  | 26, _ => step2_26
  | 27, _ => step2_27
  | 28, _ => step2_28
  | m + 29, h => absurd h (by rw [stepLen2]; omega)

theorem rowLen2 : countedLen cert 2 = 57 := by decide +kernel

theorem row2_0 : kAt cert 2 0 = true := by decide +kernel

theorem row2_1 : kAt cert 2 1 = true := by decide +kernel

theorem row2_2 : kAt cert 2 2 = true := by decide +kernel

theorem row2_3 : kAt cert 2 3 = true := by decide +kernel

theorem row2_4 : kAt cert 2 4 = true := by decide +kernel

theorem row2_5 : kAt cert 2 5 = true := by decide +kernel

theorem row2_6 : kAt cert 2 6 = true := by decide +kernel

theorem row2_7 : kAt cert 2 7 = true := by decide +kernel

theorem row2_8 : kAt cert 2 8 = true := by decide +kernel

theorem row2_9 : kAt cert 2 9 = true := by decide +kernel

theorem row2_10 : kAt cert 2 10 = true := by decide +kernel

theorem row2_11 : kAt cert 2 11 = true := by decide +kernel

theorem row2_12 : kAt cert 2 12 = true := by decide +kernel

theorem row2_13 : kAt cert 2 13 = true := by decide +kernel

theorem row2_14 : kAt cert 2 14 = true := by decide +kernel

theorem row2_15 : kAt cert 2 15 = true := by decide +kernel

theorem row2_16 : kAt cert 2 16 = true := by decide +kernel

theorem row2_17 : kAt cert 2 17 = true := by decide +kernel

theorem row2_18 : kAt cert 2 18 = true := by decide +kernel

theorem row2_19 : kAt cert 2 19 = true := by decide +kernel

theorem row2_20 : kAt cert 2 20 = true := by decide +kernel

theorem row2_21 : kAt cert 2 21 = true := by decide +kernel

theorem row2_22 : kAt cert 2 22 = true := by decide +kernel

theorem row2_23 : kAt cert 2 23 = true := by decide +kernel

theorem row2_24 : kAt cert 2 24 = true := by decide +kernel

theorem row2_25 : kAt cert 2 25 = true := by decide +kernel

theorem row2_26 : kAt cert 2 26 = true := by decide +kernel

theorem row2_27 : kAt cert 2 27 = true := by decide +kernel

theorem row2_28 : kAt cert 2 28 = true := by decide +kernel

theorem row2_29 : kAt cert 2 29 = true := by decide +kernel

theorem row2_30 : kAt cert 2 30 = true := by decide +kernel

theorem row2_31 : kAt cert 2 31 = true := by decide +kernel

theorem row2_32 : kAt cert 2 32 = true := by decide +kernel

theorem row2_33 : kAt cert 2 33 = true := by decide +kernel

theorem row2_34 : kAt cert 2 34 = true := by decide +kernel

theorem row2_35 : kAt cert 2 35 = true := by decide +kernel

theorem row2_36 : kAt cert 2 36 = true := by decide +kernel

theorem row2_37 : kAt cert 2 37 = true := by decide +kernel

theorem row2_38 : kAt cert 2 38 = true := by decide +kernel

theorem row2_39 : kAt cert 2 39 = true := by decide +kernel

theorem row2_40 : kAt cert 2 40 = true := by decide +kernel

theorem row2_41 : kAt cert 2 41 = true := by decide +kernel

theorem row2_42 : kAt cert 2 42 = true := by decide +kernel

theorem row2_43 : kAt cert 2 43 = true := by decide +kernel

theorem row2_44 : kAt cert 2 44 = true := by decide +kernel

theorem row2_45 : kAt cert 2 45 = true := by decide +kernel

theorem row2_46 : kAt cert 2 46 = true := by decide +kernel

theorem row2_47 : kAt cert 2 47 = true := by decide +kernel

theorem row2_48 : kAt cert 2 48 = true := by decide +kernel

theorem row2_49 : kAt cert 2 49 = true := by decide +kernel

theorem row2_50 : kAt cert 2 50 = true := by decide +kernel

theorem row2_51 : kAt cert 2 51 = true := by decide +kernel

theorem row2_52 : kAt cert 2 52 = true := by decide +kernel

theorem row2_53 : kAt cert 2 53 = true := by decide +kernel

theorem row2_54 : kAt cert 2 54 = true := by decide +kernel

theorem row2_55 : kAt cert 2 55 = true := by decide +kernel

theorem row2_56 : kAt cert 2 56 = true := by decide +kernel

theorem rowPass2 (i : Nat) (hi : i < countedLen cert 2) : kAt cert 2 i = true :=
  match i, hi with
  | 0, _ => row2_0
  | 1, _ => row2_1
  | 2, _ => row2_2
  | 3, _ => row2_3
  | 4, _ => row2_4
  | 5, _ => row2_5
  | 6, _ => row2_6
  | 7, _ => row2_7
  | 8, _ => row2_8
  | 9, _ => row2_9
  | 10, _ => row2_10
  | 11, _ => row2_11
  | 12, _ => row2_12
  | 13, _ => row2_13
  | 14, _ => row2_14
  | 15, _ => row2_15
  | 16, _ => row2_16
  | 17, _ => row2_17
  | 18, _ => row2_18
  | 19, _ => row2_19
  | 20, _ => row2_20
  | 21, _ => row2_21
  | 22, _ => row2_22
  | 23, _ => row2_23
  | 24, _ => row2_24
  | 25, _ => row2_25
  | 26, _ => row2_26
  | 27, _ => row2_27
  | 28, _ => row2_28
  | 29, _ => row2_29
  | 30, _ => row2_30
  | 31, _ => row2_31
  | 32, _ => row2_32
  | 33, _ => row2_33
  | 34, _ => row2_34
  | 35, _ => row2_35
  | 36, _ => row2_36
  | 37, _ => row2_37
  | 38, _ => row2_38
  | 39, _ => row2_39
  | 40, _ => row2_40
  | 41, _ => row2_41
  | 42, _ => row2_42
  | 43, _ => row2_43
  | 44, _ => row2_44
  | 45, _ => row2_45
  | 46, _ => row2_46
  | 47, _ => row2_47
  | 48, _ => row2_48
  | 49, _ => row2_49
  | 50, _ => row2_50
  | 51, _ => row2_51
  | 52, _ => row2_52
  | 53, _ => row2_53
  | 54, _ => row2_54
  | 55, _ => row2_55
  | 56, _ => row2_56
  | m + 57, h => absurd h (by rw [rowLen2]; omega)

end Extension83
