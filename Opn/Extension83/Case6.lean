/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Extension83.Data
import Opn.Extension83.Case2

@[expose] public section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

open T2

namespace Extension83

theorem need6 : nAt cert 6 = true := by decide +kernel

theorem stepLen6 : stepsLen cert 6 = 28 := by decide +kernel

theorem step6_0 : sAt cert 6 0 = true := by decide +kernel

theorem step6_1 : sAt cert 6 1 = true := by decide +kernel

theorem step6_2 : sAt cert 6 2 = true := by decide +kernel

theorem step6_3 : sAt cert 6 3 = true := by decide +kernel

theorem step6_4 : sAt cert 6 4 = true := by decide +kernel

theorem step6_5 : sAt cert 6 5 = true := by decide +kernel

theorem step6_6 : sAt cert 6 6 = true := by decide +kernel

theorem step6_7 : sAt cert 6 7 = true := by decide +kernel

theorem step6_8 : sAt cert 6 8 = true := by decide +kernel

theorem step6_9 : sAt cert 6 9 = true := by decide +kernel

theorem step6_10 : sAt cert 6 10 = true := by decide +kernel

theorem step6_11 : sAt cert 6 11 = true := by decide +kernel

theorem step6_12 : sAt cert 6 12 = true := by decide +kernel

theorem step6_13 : sAt cert 6 13 = true := by decide +kernel

theorem step6_14 : sAt cert 6 14 = true := by decide +kernel

theorem step6_15 : sAt cert 6 15 = true := by decide +kernel

theorem step6_16 : sAt cert 6 16 = true := by decide +kernel

theorem step6_17 : sAt cert 6 17 = true := by decide +kernel

theorem step6_18 : sAt cert 6 18 = true := by decide +kernel

theorem step6_19 : sAt cert 6 19 = true := by decide +kernel

theorem step6_20 : sAt cert 6 20 = true := by decide +kernel

theorem step6_21 : sAt cert 6 21 = true := by decide +kernel

theorem step6_22 : sAt cert 6 22 = true := by decide +kernel

theorem step6_23 : sAt cert 6 23 = true := by decide +kernel

theorem step6_24 : sAt cert 6 24 = true := by decide +kernel

theorem step6_25 : sAt cert 6 25 = true := by decide +kernel

theorem step6_26 : sAt cert 6 26 = true := by decide +kernel

theorem step6_27 : sAt cert 6 27 = true := by decide +kernel

theorem stepPass6 (i : Nat) (hi : i < stepsLen cert 6) : sAt cert 6 i = true :=
  match i, hi with
  | 0, _ => step6_0
  | 1, _ => step6_1
  | 2, _ => step6_2
  | 3, _ => step6_3
  | 4, _ => step6_4
  | 5, _ => step6_5
  | 6, _ => step6_6
  | 7, _ => step6_7
  | 8, _ => step6_8
  | 9, _ => step6_9
  | 10, _ => step6_10
  | 11, _ => step6_11
  | 12, _ => step6_12
  | 13, _ => step6_13
  | 14, _ => step6_14
  | 15, _ => step6_15
  | 16, _ => step6_16
  | 17, _ => step6_17
  | 18, _ => step6_18
  | 19, _ => step6_19
  | 20, _ => step6_20
  | 21, _ => step6_21
  | 22, _ => step6_22
  | 23, _ => step6_23
  | 24, _ => step6_24
  | 25, _ => step6_25
  | 26, _ => step6_26
  | 27, _ => step6_27
  | m + 28, h => absurd h (by rw [stepLen6]; omega)

theorem rowLen6 : countedLen cert 6 = 59 := by decide +kernel

theorem row6_0 : kAt cert 6 0 = true := by decide +kernel

theorem row6_1 : kAt cert 6 1 = true := by decide +kernel

theorem row6_2 : kAt cert 6 2 = true := by decide +kernel

theorem row6_3 : kAt cert 6 3 = true := by decide +kernel

theorem row6_4 : kAt cert 6 4 = true := by decide +kernel

theorem row6_5 : kAt cert 6 5 = true := by decide +kernel

theorem row6_6 : kAt cert 6 6 = true := by decide +kernel

theorem row6_7 : kAt cert 6 7 = true := by decide +kernel

theorem row6_8 : kAt cert 6 8 = true := by decide +kernel

theorem row6_9 : kAt cert 6 9 = true := by decide +kernel

theorem row6_10 : kAt cert 6 10 = true := by decide +kernel

theorem row6_11 : kAt cert 6 11 = true := by decide +kernel

theorem row6_12 : kAt cert 6 12 = true := by decide +kernel

theorem row6_13 : kAt cert 6 13 = true := by decide +kernel

theorem row6_14 : kAt cert 6 14 = true := by decide +kernel

theorem row6_15 : kAt cert 6 15 = true := by decide +kernel

theorem row6_16 : kAt cert 6 16 = true := by decide +kernel

theorem row6_17 : kAt cert 6 17 = true := by decide +kernel

theorem row6_18 : kAt cert 6 18 = true := by decide +kernel

theorem row6_19 : kAt cert 6 19 = true := by decide +kernel

theorem row6_20 : kAt cert 6 20 = true := by decide +kernel

theorem row6_21 : kAt cert 6 21 = true := by decide +kernel

theorem row6_22 : kAt cert 6 22 = true := by decide +kernel

theorem row6_23 : kAt cert 6 23 = true := by decide +kernel

theorem row6_24 : kAt cert 6 24 = true := by decide +kernel

theorem row6_25 : kAt cert 6 25 = true := by decide +kernel

theorem row6_26 : kAt cert 6 26 = true := by decide +kernel

theorem row6_27 : kAt cert 6 27 = true := by decide +kernel

theorem row6_28 : kAt cert 6 28 = true := by decide +kernel

theorem row6_29 : kAt cert 6 29 = true := by decide +kernel

theorem row6_30 : kAt cert 6 30 = true := by decide +kernel

theorem row6_31 : kAt cert 6 31 = true := by decide +kernel

theorem row6_32 : kAt cert 6 32 = true := by decide +kernel

theorem row6_33 : kAt cert 6 33 = true := by decide +kernel

theorem row6_34 : kAt cert 6 34 = true := by decide +kernel

theorem row6_35 : kAt cert 6 35 = true := by decide +kernel

theorem row6_36 : kAt cert 6 36 = true := by decide +kernel

theorem row6_37 : kAt cert 6 37 = true := by decide +kernel

theorem row6_38 : kAt cert 6 38 = true := by decide +kernel

theorem row6_39 : kAt cert 6 39 = true := by decide +kernel

theorem row6_40 : kAt cert 6 40 = true := by decide +kernel

theorem row6_41 : kAt cert 6 41 = true := by decide +kernel

theorem row6_42 : kAt cert 6 42 = true := by decide +kernel

theorem row6_43 : kAt cert 6 43 = true := by decide +kernel

theorem row6_44 : kAt cert 6 44 = true := by decide +kernel

theorem row6_45 : kAt cert 6 45 = true := by decide +kernel

theorem row6_46 : kAt cert 6 46 = true := by decide +kernel

theorem row6_47 : kAt cert 6 47 = true := by decide +kernel

theorem row6_48 : kAt cert 6 48 = true := by decide +kernel

theorem row6_49 : kAt cert 6 49 = true := by decide +kernel

theorem row6_50 : kAt cert 6 50 = true := by decide +kernel

theorem row6_51 : kAt cert 6 51 = true := by decide +kernel

theorem row6_52 : kAt cert 6 52 = true := by decide +kernel

theorem row6_53 : kAt cert 6 53 = true := by decide +kernel

theorem row6_54 : kAt cert 6 54 = true := by decide +kernel

theorem row6_55 : kAt cert 6 55 = true := by decide +kernel

theorem row6_56 : kAt cert 6 56 = true := by decide +kernel

theorem row6_57 : kAt cert 6 57 = true := by decide +kernel

theorem row6_58 : kAt cert 6 58 = true := by decide +kernel

theorem rowPass6 (i : Nat) (hi : i < countedLen cert 6) : kAt cert 6 i = true :=
  match i, hi with
  | 0, _ => row6_0
  | 1, _ => row6_1
  | 2, _ => row6_2
  | 3, _ => row6_3
  | 4, _ => row6_4
  | 5, _ => row6_5
  | 6, _ => row6_6
  | 7, _ => row6_7
  | 8, _ => row6_8
  | 9, _ => row6_9
  | 10, _ => row6_10
  | 11, _ => row6_11
  | 12, _ => row6_12
  | 13, _ => row6_13
  | 14, _ => row6_14
  | 15, _ => row6_15
  | 16, _ => row6_16
  | 17, _ => row6_17
  | 18, _ => row6_18
  | 19, _ => row6_19
  | 20, _ => row6_20
  | 21, _ => row6_21
  | 22, _ => row6_22
  | 23, _ => row6_23
  | 24, _ => row6_24
  | 25, _ => row6_25
  | 26, _ => row6_26
  | 27, _ => row6_27
  | 28, _ => row6_28
  | 29, _ => row6_29
  | 30, _ => row6_30
  | 31, _ => row6_31
  | 32, _ => row6_32
  | 33, _ => row6_33
  | 34, _ => row6_34
  | 35, _ => row6_35
  | 36, _ => row6_36
  | 37, _ => row6_37
  | 38, _ => row6_38
  | 39, _ => row6_39
  | 40, _ => row6_40
  | 41, _ => row6_41
  | 42, _ => row6_42
  | 43, _ => row6_43
  | 44, _ => row6_44
  | 45, _ => row6_45
  | 46, _ => row6_46
  | 47, _ => row6_47
  | 48, _ => row6_48
  | 49, _ => row6_49
  | 50, _ => row6_50
  | 51, _ => row6_51
  | 52, _ => row6_52
  | 53, _ => row6_53
  | 54, _ => row6_54
  | 55, _ => row6_55
  | 56, _ => row6_56
  | 57, _ => row6_57
  | 58, _ => row6_58
  | m + 59, h => absurd h (by rw [rowLen6]; omega)

end Extension83
