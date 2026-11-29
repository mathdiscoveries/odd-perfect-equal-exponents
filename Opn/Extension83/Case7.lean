/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Extension83.Data
import Opn.Extension83.Case3

@[expose] public section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

open T2

namespace Extension83

theorem need7 : nAt cert 7 = true := by decide +kernel

theorem stepLen7 : stepsLen cert 7 = 28 := by decide +kernel

theorem step7_0 : sAt cert 7 0 = true := by decide +kernel

theorem step7_1 : sAt cert 7 1 = true := by decide +kernel

theorem step7_2 : sAt cert 7 2 = true := by decide +kernel

theorem step7_3 : sAt cert 7 3 = true := by decide +kernel

theorem step7_4 : sAt cert 7 4 = true := by decide +kernel

theorem step7_5 : sAt cert 7 5 = true := by decide +kernel

theorem step7_6 : sAt cert 7 6 = true := by decide +kernel

theorem step7_7 : sAt cert 7 7 = true := by decide +kernel

theorem step7_8 : sAt cert 7 8 = true := by decide +kernel

theorem step7_9 : sAt cert 7 9 = true := by decide +kernel

theorem step7_10 : sAt cert 7 10 = true := by decide +kernel

theorem step7_11 : sAt cert 7 11 = true := by decide +kernel

theorem step7_12 : sAt cert 7 12 = true := by decide +kernel

theorem step7_13 : sAt cert 7 13 = true := by decide +kernel

theorem step7_14 : sAt cert 7 14 = true := by decide +kernel

theorem step7_15 : sAt cert 7 15 = true := by decide +kernel

theorem step7_16 : sAt cert 7 16 = true := by decide +kernel

theorem step7_17 : sAt cert 7 17 = true := by decide +kernel

theorem step7_18 : sAt cert 7 18 = true := by decide +kernel

theorem step7_19 : sAt cert 7 19 = true := by decide +kernel

theorem step7_20 : sAt cert 7 20 = true := by decide +kernel

theorem step7_21 : sAt cert 7 21 = true := by decide +kernel

theorem step7_22 : sAt cert 7 22 = true := by decide +kernel

theorem step7_23 : sAt cert 7 23 = true := by decide +kernel

theorem step7_24 : sAt cert 7 24 = true := by decide +kernel

theorem step7_25 : sAt cert 7 25 = true := by decide +kernel

theorem step7_26 : sAt cert 7 26 = true := by decide +kernel

theorem step7_27 : sAt cert 7 27 = true := by decide +kernel

theorem stepPass7 (i : Nat) (hi : i < stepsLen cert 7) : sAt cert 7 i = true :=
  match i, hi with
  | 0, _ => step7_0
  | 1, _ => step7_1
  | 2, _ => step7_2
  | 3, _ => step7_3
  | 4, _ => step7_4
  | 5, _ => step7_5
  | 6, _ => step7_6
  | 7, _ => step7_7
  | 8, _ => step7_8
  | 9, _ => step7_9
  | 10, _ => step7_10
  | 11, _ => step7_11
  | 12, _ => step7_12
  | 13, _ => step7_13
  | 14, _ => step7_14
  | 15, _ => step7_15
  | 16, _ => step7_16
  | 17, _ => step7_17
  | 18, _ => step7_18
  | 19, _ => step7_19
  | 20, _ => step7_20
  | 21, _ => step7_21
  | 22, _ => step7_22
  | 23, _ => step7_23
  | 24, _ => step7_24
  | 25, _ => step7_25
  | 26, _ => step7_26
  | 27, _ => step7_27
  | m + 28, h => absurd h (by rw [stepLen7]; omega)

theorem rowLen7 : countedLen cert 7 = 59 := by decide +kernel

theorem row7_0 : kAt cert 7 0 = true := by decide +kernel

theorem row7_1 : kAt cert 7 1 = true := by decide +kernel

theorem row7_2 : kAt cert 7 2 = true := by decide +kernel

theorem row7_3 : kAt cert 7 3 = true := by decide +kernel

theorem row7_4 : kAt cert 7 4 = true := by decide +kernel

theorem row7_5 : kAt cert 7 5 = true := by decide +kernel

theorem row7_6 : kAt cert 7 6 = true := by decide +kernel

theorem row7_7 : kAt cert 7 7 = true := by decide +kernel

theorem row7_8 : kAt cert 7 8 = true := by decide +kernel

theorem row7_9 : kAt cert 7 9 = true := by decide +kernel

theorem row7_10 : kAt cert 7 10 = true := by decide +kernel

theorem row7_11 : kAt cert 7 11 = true := by decide +kernel

theorem row7_12 : kAt cert 7 12 = true := by decide +kernel

theorem row7_13 : kAt cert 7 13 = true := by decide +kernel

theorem row7_14 : kAt cert 7 14 = true := by decide +kernel

theorem row7_15 : kAt cert 7 15 = true := by decide +kernel

theorem row7_16 : kAt cert 7 16 = true := by decide +kernel

theorem row7_17 : kAt cert 7 17 = true := by decide +kernel

theorem row7_18 : kAt cert 7 18 = true := by decide +kernel

theorem row7_19 : kAt cert 7 19 = true := by decide +kernel

theorem row7_20 : kAt cert 7 20 = true := by decide +kernel

theorem row7_21 : kAt cert 7 21 = true := by decide +kernel

theorem row7_22 : kAt cert 7 22 = true := by decide +kernel

theorem row7_23 : kAt cert 7 23 = true := by decide +kernel

theorem row7_24 : kAt cert 7 24 = true := by decide +kernel

theorem row7_25 : kAt cert 7 25 = true := by decide +kernel

theorem row7_26 : kAt cert 7 26 = true := by decide +kernel

theorem row7_27 : kAt cert 7 27 = true := by decide +kernel

theorem row7_28 : kAt cert 7 28 = true := by decide +kernel

theorem row7_29 : kAt cert 7 29 = true := by decide +kernel

theorem row7_30 : kAt cert 7 30 = true := by decide +kernel

theorem row7_31 : kAt cert 7 31 = true := by decide +kernel

theorem row7_32 : kAt cert 7 32 = true := by decide +kernel

theorem row7_33 : kAt cert 7 33 = true := by decide +kernel

theorem row7_34 : kAt cert 7 34 = true := by decide +kernel

theorem row7_35 : kAt cert 7 35 = true := by decide +kernel

theorem row7_36 : kAt cert 7 36 = true := by decide +kernel

theorem row7_37 : kAt cert 7 37 = true := by decide +kernel

theorem row7_38 : kAt cert 7 38 = true := by decide +kernel

theorem row7_39 : kAt cert 7 39 = true := by decide +kernel

theorem row7_40 : kAt cert 7 40 = true := by decide +kernel

theorem row7_41 : kAt cert 7 41 = true := by decide +kernel

theorem row7_42 : kAt cert 7 42 = true := by decide +kernel

theorem row7_43 : kAt cert 7 43 = true := by decide +kernel

theorem row7_44 : kAt cert 7 44 = true := by decide +kernel

theorem row7_45 : kAt cert 7 45 = true := by decide +kernel

theorem row7_46 : kAt cert 7 46 = true := by decide +kernel

theorem row7_47 : kAt cert 7 47 = true := by decide +kernel

theorem row7_48 : kAt cert 7 48 = true := by decide +kernel

theorem row7_49 : kAt cert 7 49 = true := by decide +kernel

theorem row7_50 : kAt cert 7 50 = true := by decide +kernel

theorem row7_51 : kAt cert 7 51 = true := by decide +kernel

theorem row7_52 : kAt cert 7 52 = true := by decide +kernel

theorem row7_53 : kAt cert 7 53 = true := by decide +kernel

theorem row7_54 : kAt cert 7 54 = true := by decide +kernel

theorem row7_55 : kAt cert 7 55 = true := by decide +kernel

theorem row7_56 : kAt cert 7 56 = true := by decide +kernel

theorem row7_57 : kAt cert 7 57 = true := by decide +kernel

theorem row7_58 : kAt cert 7 58 = true := by decide +kernel

theorem rowPass7 (i : Nat) (hi : i < countedLen cert 7) : kAt cert 7 i = true :=
  match i, hi with
  | 0, _ => row7_0
  | 1, _ => row7_1
  | 2, _ => row7_2
  | 3, _ => row7_3
  | 4, _ => row7_4
  | 5, _ => row7_5
  | 6, _ => row7_6
  | 7, _ => row7_7
  | 8, _ => row7_8
  | 9, _ => row7_9
  | 10, _ => row7_10
  | 11, _ => row7_11
  | 12, _ => row7_12
  | 13, _ => row7_13
  | 14, _ => row7_14
  | 15, _ => row7_15
  | 16, _ => row7_16
  | 17, _ => row7_17
  | 18, _ => row7_18
  | 19, _ => row7_19
  | 20, _ => row7_20
  | 21, _ => row7_21
  | 22, _ => row7_22
  | 23, _ => row7_23
  | 24, _ => row7_24
  | 25, _ => row7_25
  | 26, _ => row7_26
  | 27, _ => row7_27
  | 28, _ => row7_28
  | 29, _ => row7_29
  | 30, _ => row7_30
  | 31, _ => row7_31
  | 32, _ => row7_32
  | 33, _ => row7_33
  | 34, _ => row7_34
  | 35, _ => row7_35
  | 36, _ => row7_36
  | 37, _ => row7_37
  | 38, _ => row7_38
  | 39, _ => row7_39
  | 40, _ => row7_40
  | 41, _ => row7_41
  | 42, _ => row7_42
  | 43, _ => row7_43
  | 44, _ => row7_44
  | 45, _ => row7_45
  | 46, _ => row7_46
  | 47, _ => row7_47
  | 48, _ => row7_48
  | 49, _ => row7_49
  | 50, _ => row7_50
  | 51, _ => row7_51
  | 52, _ => row7_52
  | 53, _ => row7_53
  | 54, _ => row7_54
  | 55, _ => row7_55
  | 56, _ => row7_56
  | 57, _ => row7_57
  | 58, _ => row7_58
  | m + 59, h => absurd h (by rw [rowLen7]; omega)

end Extension83
