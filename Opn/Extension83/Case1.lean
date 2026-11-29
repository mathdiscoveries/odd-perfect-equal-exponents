/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Extension83.Data
import Opn.Extension79.Case9

@[expose] public section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

open T2

namespace Extension83

theorem need1 : nAt cert 1 = true := by decide +kernel

theorem stepLen1 : stepsLen cert 1 = 29 := by decide +kernel

theorem step1_0 : sAt cert 1 0 = true := by decide +kernel

theorem step1_1 : sAt cert 1 1 = true := by decide +kernel

theorem step1_2 : sAt cert 1 2 = true := by decide +kernel

theorem step1_3 : sAt cert 1 3 = true := by decide +kernel

theorem step1_4 : sAt cert 1 4 = true := by decide +kernel

theorem step1_5 : sAt cert 1 5 = true := by decide +kernel

theorem step1_6 : sAt cert 1 6 = true := by decide +kernel

theorem step1_7 : sAt cert 1 7 = true := by decide +kernel

theorem step1_8 : sAt cert 1 8 = true := by decide +kernel

theorem step1_9 : sAt cert 1 9 = true := by decide +kernel

theorem step1_10 : sAt cert 1 10 = true := by decide +kernel

theorem step1_11 : sAt cert 1 11 = true := by decide +kernel

theorem step1_12 : sAt cert 1 12 = true := by decide +kernel

theorem step1_13 : sAt cert 1 13 = true := by decide +kernel

theorem step1_14 : sAt cert 1 14 = true := by decide +kernel

theorem step1_15 : sAt cert 1 15 = true := by decide +kernel

theorem step1_16 : sAt cert 1 16 = true := by decide +kernel

theorem step1_17 : sAt cert 1 17 = true := by decide +kernel

theorem step1_18 : sAt cert 1 18 = true := by decide +kernel

theorem step1_19 : sAt cert 1 19 = true := by decide +kernel

theorem step1_20 : sAt cert 1 20 = true := by decide +kernel

theorem step1_21 : sAt cert 1 21 = true := by decide +kernel

theorem step1_22 : sAt cert 1 22 = true := by decide +kernel

theorem step1_23 : sAt cert 1 23 = true := by decide +kernel

theorem step1_24 : sAt cert 1 24 = true := by decide +kernel

theorem step1_25 : sAt cert 1 25 = true := by decide +kernel

theorem step1_26 : sAt cert 1 26 = true := by decide +kernel

theorem step1_27 : sAt cert 1 27 = true := by decide +kernel

theorem step1_28 : sAt cert 1 28 = true := by decide +kernel

theorem stepPass1 (i : Nat) (hi : i < stepsLen cert 1) : sAt cert 1 i = true :=
  match i, hi with
  | 0, _ => step1_0
  | 1, _ => step1_1
  | 2, _ => step1_2
  | 3, _ => step1_3
  | 4, _ => step1_4
  | 5, _ => step1_5
  | 6, _ => step1_6
  | 7, _ => step1_7
  | 8, _ => step1_8
  | 9, _ => step1_9
  | 10, _ => step1_10
  | 11, _ => step1_11
  | 12, _ => step1_12
  | 13, _ => step1_13
  | 14, _ => step1_14
  | 15, _ => step1_15
  | 16, _ => step1_16
  | 17, _ => step1_17
  | 18, _ => step1_18
  | 19, _ => step1_19
  | 20, _ => step1_20
  | 21, _ => step1_21
  | 22, _ => step1_22
  | 23, _ => step1_23
  | 24, _ => step1_24
  | 25, _ => step1_25
  | 26, _ => step1_26
  | 27, _ => step1_27
  | 28, _ => step1_28
  | m + 29, h => absurd h (by rw [stepLen1]; omega)

theorem rowLen1 : countedLen cert 1 = 61 := by decide +kernel

theorem row1_0 : kAt cert 1 0 = true := by decide +kernel

theorem row1_1 : kAt cert 1 1 = true := by decide +kernel

theorem row1_2 : kAt cert 1 2 = true := by decide +kernel

theorem row1_3 : kAt cert 1 3 = true := by decide +kernel

theorem row1_4 : kAt cert 1 4 = true := by decide +kernel

theorem row1_5 : kAt cert 1 5 = true := by decide +kernel

theorem row1_6 : kAt cert 1 6 = true := by decide +kernel

theorem row1_7 : kAt cert 1 7 = true := by decide +kernel

theorem row1_8 : kAt cert 1 8 = true := by decide +kernel

theorem row1_9 : kAt cert 1 9 = true := by decide +kernel

theorem row1_10 : kAt cert 1 10 = true := by decide +kernel

theorem row1_11 : kAt cert 1 11 = true := by decide +kernel

theorem row1_12 : kAt cert 1 12 = true := by decide +kernel

theorem row1_13 : kAt cert 1 13 = true := by decide +kernel

theorem row1_14 : kAt cert 1 14 = true := by decide +kernel

theorem row1_15 : kAt cert 1 15 = true := by decide +kernel

theorem row1_16 : kAt cert 1 16 = true := by decide +kernel

theorem row1_17 : kAt cert 1 17 = true := by decide +kernel

theorem row1_18 : kAt cert 1 18 = true := by decide +kernel

theorem row1_19 : kAt cert 1 19 = true := by decide +kernel

theorem row1_20 : kAt cert 1 20 = true := by decide +kernel

theorem row1_21 : kAt cert 1 21 = true := by decide +kernel

theorem row1_22 : kAt cert 1 22 = true := by decide +kernel

theorem row1_23 : kAt cert 1 23 = true := by decide +kernel

theorem row1_24 : kAt cert 1 24 = true := by decide +kernel

theorem row1_25 : kAt cert 1 25 = true := by decide +kernel

theorem row1_26 : kAt cert 1 26 = true := by decide +kernel

theorem row1_27 : kAt cert 1 27 = true := by decide +kernel

theorem row1_28 : kAt cert 1 28 = true := by decide +kernel

theorem row1_29 : kAt cert 1 29 = true := by decide +kernel

theorem row1_30 : kAt cert 1 30 = true := by decide +kernel

theorem row1_31 : kAt cert 1 31 = true := by decide +kernel

theorem row1_32 : kAt cert 1 32 = true := by decide +kernel

theorem row1_33 : kAt cert 1 33 = true := by decide +kernel

theorem row1_34 : kAt cert 1 34 = true := by decide +kernel

theorem row1_35 : kAt cert 1 35 = true := by decide +kernel

theorem row1_36 : kAt cert 1 36 = true := by decide +kernel

theorem row1_37 : kAt cert 1 37 = true := by decide +kernel

theorem row1_38 : kAt cert 1 38 = true := by decide +kernel

theorem row1_39 : kAt cert 1 39 = true := by decide +kernel

theorem row1_40 : kAt cert 1 40 = true := by decide +kernel

theorem row1_41 : kAt cert 1 41 = true := by decide +kernel

theorem row1_42 : kAt cert 1 42 = true := by decide +kernel

theorem row1_43 : kAt cert 1 43 = true := by decide +kernel

theorem row1_44 : kAt cert 1 44 = true := by decide +kernel

theorem row1_45 : kAt cert 1 45 = true := by decide +kernel

theorem row1_46 : kAt cert 1 46 = true := by decide +kernel

theorem row1_47 : kAt cert 1 47 = true := by decide +kernel

theorem row1_48 : kAt cert 1 48 = true := by decide +kernel

theorem row1_49 : kAt cert 1 49 = true := by decide +kernel

theorem row1_50 : kAt cert 1 50 = true := by decide +kernel

theorem row1_51 : kAt cert 1 51 = true := by decide +kernel

theorem row1_52 : kAt cert 1 52 = true := by decide +kernel

theorem row1_53 : kAt cert 1 53 = true := by decide +kernel

theorem row1_54 : kAt cert 1 54 = true := by decide +kernel

theorem row1_55 : kAt cert 1 55 = true := by decide +kernel

theorem row1_56 : kAt cert 1 56 = true := by decide +kernel

theorem row1_57 : kAt cert 1 57 = true := by decide +kernel

theorem row1_58 : kAt cert 1 58 = true := by decide +kernel

theorem row1_59 : kAt cert 1 59 = true := by decide +kernel

theorem row1_60 : kAt cert 1 60 = true := by decide +kernel

theorem rowPass1 (i : Nat) (hi : i < countedLen cert 1) : kAt cert 1 i = true :=
  match i, hi with
  | 0, _ => row1_0
  | 1, _ => row1_1
  | 2, _ => row1_2
  | 3, _ => row1_3
  | 4, _ => row1_4
  | 5, _ => row1_5
  | 6, _ => row1_6
  | 7, _ => row1_7
  | 8, _ => row1_8
  | 9, _ => row1_9
  | 10, _ => row1_10
  | 11, _ => row1_11
  | 12, _ => row1_12
  | 13, _ => row1_13
  | 14, _ => row1_14
  | 15, _ => row1_15
  | 16, _ => row1_16
  | 17, _ => row1_17
  | 18, _ => row1_18
  | 19, _ => row1_19
  | 20, _ => row1_20
  | 21, _ => row1_21
  | 22, _ => row1_22
  | 23, _ => row1_23
  | 24, _ => row1_24
  | 25, _ => row1_25
  | 26, _ => row1_26
  | 27, _ => row1_27
  | 28, _ => row1_28
  | 29, _ => row1_29
  | 30, _ => row1_30
  | 31, _ => row1_31
  | 32, _ => row1_32
  | 33, _ => row1_33
  | 34, _ => row1_34
  | 35, _ => row1_35
  | 36, _ => row1_36
  | 37, _ => row1_37
  | 38, _ => row1_38
  | 39, _ => row1_39
  | 40, _ => row1_40
  | 41, _ => row1_41
  | 42, _ => row1_42
  | 43, _ => row1_43
  | 44, _ => row1_44
  | 45, _ => row1_45
  | 46, _ => row1_46
  | 47, _ => row1_47
  | 48, _ => row1_48
  | 49, _ => row1_49
  | 50, _ => row1_50
  | 51, _ => row1_51
  | 52, _ => row1_52
  | 53, _ => row1_53
  | 54, _ => row1_54
  | 55, _ => row1_55
  | 56, _ => row1_56
  | 57, _ => row1_57
  | 58, _ => row1_58
  | 59, _ => row1_59
  | 60, _ => row1_60
  | m + 61, h => absurd h (by rw [rowLen1]; omega)

end Extension83
