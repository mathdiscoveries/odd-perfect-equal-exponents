/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Extension83.Data
import Opn.Extension83.Case5

@[expose] public section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

open T2

namespace Extension83

theorem need9 : nAt cert 9 = true := by decide +kernel

theorem stepLen9 : stepsLen cert 9 = 27 := by decide +kernel

theorem step9_0 : sAt cert 9 0 = true := by decide +kernel

theorem step9_1 : sAt cert 9 1 = true := by decide +kernel

theorem step9_2 : sAt cert 9 2 = true := by decide +kernel

theorem step9_3 : sAt cert 9 3 = true := by decide +kernel

theorem step9_4 : sAt cert 9 4 = true := by decide +kernel

theorem step9_5 : sAt cert 9 5 = true := by decide +kernel

theorem step9_6 : sAt cert 9 6 = true := by decide +kernel

theorem step9_7 : sAt cert 9 7 = true := by decide +kernel

theorem step9_8 : sAt cert 9 8 = true := by decide +kernel

theorem step9_9 : sAt cert 9 9 = true := by decide +kernel

theorem step9_10 : sAt cert 9 10 = true := by decide +kernel

theorem step9_11 : sAt cert 9 11 = true := by decide +kernel

theorem step9_12 : sAt cert 9 12 = true := by decide +kernel

theorem step9_13 : sAt cert 9 13 = true := by decide +kernel

theorem step9_14 : sAt cert 9 14 = true := by decide +kernel

theorem step9_15 : sAt cert 9 15 = true := by decide +kernel

theorem step9_16 : sAt cert 9 16 = true := by decide +kernel

theorem step9_17 : sAt cert 9 17 = true := by decide +kernel

theorem step9_18 : sAt cert 9 18 = true := by decide +kernel

theorem step9_19 : sAt cert 9 19 = true := by decide +kernel

theorem step9_20 : sAt cert 9 20 = true := by decide +kernel

theorem step9_21 : sAt cert 9 21 = true := by decide +kernel

theorem step9_22 : sAt cert 9 22 = true := by decide +kernel

theorem step9_23 : sAt cert 9 23 = true := by decide +kernel

theorem step9_24 : sAt cert 9 24 = true := by decide +kernel

theorem step9_25 : sAt cert 9 25 = true := by decide +kernel

theorem step9_26 : sAt cert 9 26 = true := by decide +kernel

theorem stepPass9 (i : Nat) (hi : i < stepsLen cert 9) : sAt cert 9 i = true :=
  match i, hi with
  | 0, _ => step9_0
  | 1, _ => step9_1
  | 2, _ => step9_2
  | 3, _ => step9_3
  | 4, _ => step9_4
  | 5, _ => step9_5
  | 6, _ => step9_6
  | 7, _ => step9_7
  | 8, _ => step9_8
  | 9, _ => step9_9
  | 10, _ => step9_10
  | 11, _ => step9_11
  | 12, _ => step9_12
  | 13, _ => step9_13
  | 14, _ => step9_14
  | 15, _ => step9_15
  | 16, _ => step9_16
  | 17, _ => step9_17
  | 18, _ => step9_18
  | 19, _ => step9_19
  | 20, _ => step9_20
  | 21, _ => step9_21
  | 22, _ => step9_22
  | 23, _ => step9_23
  | 24, _ => step9_24
  | 25, _ => step9_25
  | 26, _ => step9_26
  | m + 27, h => absurd h (by rw [stepLen9]; omega)

theorem rowLen9 : countedLen cert 9 = 59 := by decide +kernel

theorem row9_0 : kAt cert 9 0 = true := by decide +kernel

theorem row9_1 : kAt cert 9 1 = true := by decide +kernel

theorem row9_2 : kAt cert 9 2 = true := by decide +kernel

theorem row9_3 : kAt cert 9 3 = true := by decide +kernel

theorem row9_4 : kAt cert 9 4 = true := by decide +kernel

theorem row9_5 : kAt cert 9 5 = true := by decide +kernel

theorem row9_6 : kAt cert 9 6 = true := by decide +kernel

theorem row9_7 : kAt cert 9 7 = true := by decide +kernel

theorem row9_8 : kAt cert 9 8 = true := by decide +kernel

theorem row9_9 : kAt cert 9 9 = true := by decide +kernel

theorem row9_10 : kAt cert 9 10 = true := by decide +kernel

theorem row9_11 : kAt cert 9 11 = true := by decide +kernel

theorem row9_12 : kAt cert 9 12 = true := by decide +kernel

theorem row9_13 : kAt cert 9 13 = true := by decide +kernel

theorem row9_14 : kAt cert 9 14 = true := by decide +kernel

theorem row9_15 : kAt cert 9 15 = true := by decide +kernel

theorem row9_16 : kAt cert 9 16 = true := by decide +kernel

theorem row9_17 : kAt cert 9 17 = true := by decide +kernel

theorem row9_18 : kAt cert 9 18 = true := by decide +kernel

theorem row9_19 : kAt cert 9 19 = true := by decide +kernel

theorem row9_20 : kAt cert 9 20 = true := by decide +kernel

theorem row9_21 : kAt cert 9 21 = true := by decide +kernel

theorem row9_22 : kAt cert 9 22 = true := by decide +kernel

theorem row9_23 : kAt cert 9 23 = true := by decide +kernel

theorem row9_24 : kAt cert 9 24 = true := by decide +kernel

theorem row9_25 : kAt cert 9 25 = true := by decide +kernel

theorem row9_26 : kAt cert 9 26 = true := by decide +kernel

theorem row9_27 : kAt cert 9 27 = true := by decide +kernel

theorem row9_28 : kAt cert 9 28 = true := by decide +kernel

theorem row9_29 : kAt cert 9 29 = true := by decide +kernel

theorem row9_30 : kAt cert 9 30 = true := by decide +kernel

theorem row9_31 : kAt cert 9 31 = true := by decide +kernel

theorem row9_32 : kAt cert 9 32 = true := by decide +kernel

theorem row9_33 : kAt cert 9 33 = true := by decide +kernel

theorem row9_34 : kAt cert 9 34 = true := by decide +kernel

theorem row9_35 : kAt cert 9 35 = true := by decide +kernel

theorem row9_36 : kAt cert 9 36 = true := by decide +kernel

theorem row9_37 : kAt cert 9 37 = true := by decide +kernel

theorem row9_38 : kAt cert 9 38 = true := by decide +kernel

theorem row9_39 : kAt cert 9 39 = true := by decide +kernel

theorem row9_40 : kAt cert 9 40 = true := by decide +kernel

theorem row9_41 : kAt cert 9 41 = true := by decide +kernel

theorem row9_42 : kAt cert 9 42 = true := by decide +kernel

theorem row9_43 : kAt cert 9 43 = true := by decide +kernel

theorem row9_44 : kAt cert 9 44 = true := by decide +kernel

theorem row9_45 : kAt cert 9 45 = true := by decide +kernel

theorem row9_46 : kAt cert 9 46 = true := by decide +kernel

theorem row9_47 : kAt cert 9 47 = true := by decide +kernel

theorem row9_48 : kAt cert 9 48 = true := by decide +kernel

theorem row9_49 : kAt cert 9 49 = true := by decide +kernel

theorem row9_50 : kAt cert 9 50 = true := by decide +kernel

theorem row9_51 : kAt cert 9 51 = true := by decide +kernel

theorem row9_52 : kAt cert 9 52 = true := by decide +kernel

theorem row9_53 : kAt cert 9 53 = true := by decide +kernel

theorem row9_54 : kAt cert 9 54 = true := by decide +kernel

theorem row9_55 : kAt cert 9 55 = true := by decide +kernel

theorem row9_56 : kAt cert 9 56 = true := by decide +kernel

theorem row9_57 : kAt cert 9 57 = true := by decide +kernel

theorem row9_58 : kAt cert 9 58 = true := by decide +kernel

theorem rowPass9 (i : Nat) (hi : i < countedLen cert 9) : kAt cert 9 i = true :=
  match i, hi with
  | 0, _ => row9_0
  | 1, _ => row9_1
  | 2, _ => row9_2
  | 3, _ => row9_3
  | 4, _ => row9_4
  | 5, _ => row9_5
  | 6, _ => row9_6
  | 7, _ => row9_7
  | 8, _ => row9_8
  | 9, _ => row9_9
  | 10, _ => row9_10
  | 11, _ => row9_11
  | 12, _ => row9_12
  | 13, _ => row9_13
  | 14, _ => row9_14
  | 15, _ => row9_15
  | 16, _ => row9_16
  | 17, _ => row9_17
  | 18, _ => row9_18
  | 19, _ => row9_19
  | 20, _ => row9_20
  | 21, _ => row9_21
  | 22, _ => row9_22
  | 23, _ => row9_23
  | 24, _ => row9_24
  | 25, _ => row9_25
  | 26, _ => row9_26
  | 27, _ => row9_27
  | 28, _ => row9_28
  | 29, _ => row9_29
  | 30, _ => row9_30
  | 31, _ => row9_31
  | 32, _ => row9_32
  | 33, _ => row9_33
  | 34, _ => row9_34
  | 35, _ => row9_35
  | 36, _ => row9_36
  | 37, _ => row9_37
  | 38, _ => row9_38
  | 39, _ => row9_39
  | 40, _ => row9_40
  | 41, _ => row9_41
  | 42, _ => row9_42
  | 43, _ => row9_43
  | 44, _ => row9_44
  | 45, _ => row9_45
  | 46, _ => row9_46
  | 47, _ => row9_47
  | 48, _ => row9_48
  | 49, _ => row9_49
  | 50, _ => row9_50
  | 51, _ => row9_51
  | 52, _ => row9_52
  | 53, _ => row9_53
  | 54, _ => row9_54
  | 55, _ => row9_55
  | 56, _ => row9_56
  | 57, _ => row9_57
  | 58, _ => row9_58
  | m + 59, h => absurd h (by rw [rowLen9]; omega)

end Extension83
