/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Extension83.Data
import Opn.Extension83.Case1

@[expose] public section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

open T2

namespace Extension83

theorem need5 : nAt cert 5 = true := by decide +kernel

theorem stepLen5 : stepsLen cert 5 = 28 := by decide +kernel

theorem step5_0 : sAt cert 5 0 = true := by decide +kernel

theorem step5_1 : sAt cert 5 1 = true := by decide +kernel

theorem step5_2 : sAt cert 5 2 = true := by decide +kernel

theorem step5_3 : sAt cert 5 3 = true := by decide +kernel

theorem step5_4 : sAt cert 5 4 = true := by decide +kernel

theorem step5_5 : sAt cert 5 5 = true := by decide +kernel

theorem step5_6 : sAt cert 5 6 = true := by decide +kernel

theorem step5_7 : sAt cert 5 7 = true := by decide +kernel

theorem step5_8 : sAt cert 5 8 = true := by decide +kernel

theorem step5_9 : sAt cert 5 9 = true := by decide +kernel

theorem step5_10 : sAt cert 5 10 = true := by decide +kernel

theorem step5_11 : sAt cert 5 11 = true := by decide +kernel

theorem step5_12 : sAt cert 5 12 = true := by decide +kernel

theorem step5_13 : sAt cert 5 13 = true := by decide +kernel

theorem step5_14 : sAt cert 5 14 = true := by decide +kernel

theorem step5_15 : sAt cert 5 15 = true := by decide +kernel

theorem step5_16 : sAt cert 5 16 = true := by decide +kernel

theorem step5_17 : sAt cert 5 17 = true := by decide +kernel

theorem step5_18 : sAt cert 5 18 = true := by decide +kernel

theorem step5_19 : sAt cert 5 19 = true := by decide +kernel

theorem step5_20 : sAt cert 5 20 = true := by decide +kernel

theorem step5_21 : sAt cert 5 21 = true := by decide +kernel

theorem step5_22 : sAt cert 5 22 = true := by decide +kernel

theorem step5_23 : sAt cert 5 23 = true := by decide +kernel

theorem step5_24 : sAt cert 5 24 = true := by decide +kernel

theorem step5_25 : sAt cert 5 25 = true := by decide +kernel

theorem step5_26 : sAt cert 5 26 = true := by decide +kernel

theorem step5_27 : sAt cert 5 27 = true := by decide +kernel

theorem stepPass5 (i : Nat) (hi : i < stepsLen cert 5) : sAt cert 5 i = true :=
  match i, hi with
  | 0, _ => step5_0
  | 1, _ => step5_1
  | 2, _ => step5_2
  | 3, _ => step5_3
  | 4, _ => step5_4
  | 5, _ => step5_5
  | 6, _ => step5_6
  | 7, _ => step5_7
  | 8, _ => step5_8
  | 9, _ => step5_9
  | 10, _ => step5_10
  | 11, _ => step5_11
  | 12, _ => step5_12
  | 13, _ => step5_13
  | 14, _ => step5_14
  | 15, _ => step5_15
  | 16, _ => step5_16
  | 17, _ => step5_17
  | 18, _ => step5_18
  | 19, _ => step5_19
  | 20, _ => step5_20
  | 21, _ => step5_21
  | 22, _ => step5_22
  | 23, _ => step5_23
  | 24, _ => step5_24
  | 25, _ => step5_25
  | 26, _ => step5_26
  | 27, _ => step5_27
  | m + 28, h => absurd h (by rw [stepLen5]; omega)

theorem rowLen5 : countedLen cert 5 = 56 := by decide +kernel

theorem row5_0 : kAt cert 5 0 = true := by decide +kernel

theorem row5_1 : kAt cert 5 1 = true := by decide +kernel

theorem row5_2 : kAt cert 5 2 = true := by decide +kernel

theorem row5_3 : kAt cert 5 3 = true := by decide +kernel

theorem row5_4 : kAt cert 5 4 = true := by decide +kernel

theorem row5_5 : kAt cert 5 5 = true := by decide +kernel

theorem row5_6 : kAt cert 5 6 = true := by decide +kernel

theorem row5_7 : kAt cert 5 7 = true := by decide +kernel

theorem row5_8 : kAt cert 5 8 = true := by decide +kernel

theorem row5_9 : kAt cert 5 9 = true := by decide +kernel

theorem row5_10 : kAt cert 5 10 = true := by decide +kernel

theorem row5_11 : kAt cert 5 11 = true := by decide +kernel

theorem row5_12 : kAt cert 5 12 = true := by decide +kernel

theorem row5_13 : kAt cert 5 13 = true := by decide +kernel

theorem row5_14 : kAt cert 5 14 = true := by decide +kernel

theorem row5_15 : kAt cert 5 15 = true := by decide +kernel

theorem row5_16 : kAt cert 5 16 = true := by decide +kernel

theorem row5_17 : kAt cert 5 17 = true := by decide +kernel

theorem row5_18 : kAt cert 5 18 = true := by decide +kernel

theorem row5_19 : kAt cert 5 19 = true := by decide +kernel

theorem row5_20 : kAt cert 5 20 = true := by decide +kernel

theorem row5_21 : kAt cert 5 21 = true := by decide +kernel

theorem row5_22 : kAt cert 5 22 = true := by decide +kernel

theorem row5_23 : kAt cert 5 23 = true := by decide +kernel

theorem row5_24 : kAt cert 5 24 = true := by decide +kernel

theorem row5_25 : kAt cert 5 25 = true := by decide +kernel

theorem row5_26 : kAt cert 5 26 = true := by decide +kernel

theorem row5_27 : kAt cert 5 27 = true := by decide +kernel

theorem row5_28 : kAt cert 5 28 = true := by decide +kernel

theorem row5_29 : kAt cert 5 29 = true := by decide +kernel

theorem row5_30 : kAt cert 5 30 = true := by decide +kernel

theorem row5_31 : kAt cert 5 31 = true := by decide +kernel

theorem row5_32 : kAt cert 5 32 = true := by decide +kernel

theorem row5_33 : kAt cert 5 33 = true := by decide +kernel

theorem row5_34 : kAt cert 5 34 = true := by decide +kernel

theorem row5_35 : kAt cert 5 35 = true := by decide +kernel

theorem row5_36 : kAt cert 5 36 = true := by decide +kernel

theorem row5_37 : kAt cert 5 37 = true := by decide +kernel

theorem row5_38 : kAt cert 5 38 = true := by decide +kernel

theorem row5_39 : kAt cert 5 39 = true := by decide +kernel

theorem row5_40 : kAt cert 5 40 = true := by decide +kernel

theorem row5_41 : kAt cert 5 41 = true := by decide +kernel

theorem row5_42 : kAt cert 5 42 = true := by decide +kernel

theorem row5_43 : kAt cert 5 43 = true := by decide +kernel

theorem row5_44 : kAt cert 5 44 = true := by decide +kernel

theorem row5_45 : kAt cert 5 45 = true := by decide +kernel

theorem row5_46 : kAt cert 5 46 = true := by decide +kernel

theorem row5_47 : kAt cert 5 47 = true := by decide +kernel

theorem row5_48 : kAt cert 5 48 = true := by decide +kernel

theorem row5_49 : kAt cert 5 49 = true := by decide +kernel

theorem row5_50 : kAt cert 5 50 = true := by decide +kernel

theorem row5_51 : kAt cert 5 51 = true := by decide +kernel

theorem row5_52 : kAt cert 5 52 = true := by decide +kernel

theorem row5_53 : kAt cert 5 53 = true := by decide +kernel

theorem row5_54 : kAt cert 5 54 = true := by decide +kernel

theorem row5_55 : kAt cert 5 55 = true := by decide +kernel

theorem rowPass5 (i : Nat) (hi : i < countedLen cert 5) : kAt cert 5 i = true :=
  match i, hi with
  | 0, _ => row5_0
  | 1, _ => row5_1
  | 2, _ => row5_2
  | 3, _ => row5_3
  | 4, _ => row5_4
  | 5, _ => row5_5
  | 6, _ => row5_6
  | 7, _ => row5_7
  | 8, _ => row5_8
  | 9, _ => row5_9
  | 10, _ => row5_10
  | 11, _ => row5_11
  | 12, _ => row5_12
  | 13, _ => row5_13
  | 14, _ => row5_14
  | 15, _ => row5_15
  | 16, _ => row5_16
  | 17, _ => row5_17
  | 18, _ => row5_18
  | 19, _ => row5_19
  | 20, _ => row5_20
  | 21, _ => row5_21
  | 22, _ => row5_22
  | 23, _ => row5_23
  | 24, _ => row5_24
  | 25, _ => row5_25
  | 26, _ => row5_26
  | 27, _ => row5_27
  | 28, _ => row5_28
  | 29, _ => row5_29
  | 30, _ => row5_30
  | 31, _ => row5_31
  | 32, _ => row5_32
  | 33, _ => row5_33
  | 34, _ => row5_34
  | 35, _ => row5_35
  | 36, _ => row5_36
  | 37, _ => row5_37
  | 38, _ => row5_38
  | 39, _ => row5_39
  | 40, _ => row5_40
  | 41, _ => row5_41
  | 42, _ => row5_42
  | 43, _ => row5_43
  | 44, _ => row5_44
  | 45, _ => row5_45
  | 46, _ => row5_46
  | 47, _ => row5_47
  | 48, _ => row5_48
  | 49, _ => row5_49
  | 50, _ => row5_50
  | 51, _ => row5_51
  | 52, _ => row5_52
  | 53, _ => row5_53
  | 54, _ => row5_54
  | 55, _ => row5_55
  | m + 56, h => absurd h (by rw [rowLen5]; omega)

end Extension83
