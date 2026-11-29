/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Extension83.Data
import Opn.Extension79.Case11

@[expose] public section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

open T2

namespace Extension83

theorem need3 : nAt cert 3 = true := by decide +kernel

theorem stepLen3 : stepsLen cert 3 = 28 := by decide +kernel

theorem step3_0 : sAt cert 3 0 = true := by decide +kernel

theorem step3_1 : sAt cert 3 1 = true := by decide +kernel

theorem step3_2 : sAt cert 3 2 = true := by decide +kernel

theorem step3_3 : sAt cert 3 3 = true := by decide +kernel

theorem step3_4 : sAt cert 3 4 = true := by decide +kernel

theorem step3_5 : sAt cert 3 5 = true := by decide +kernel

theorem step3_6 : sAt cert 3 6 = true := by decide +kernel

theorem step3_7 : sAt cert 3 7 = true := by decide +kernel

theorem step3_8 : sAt cert 3 8 = true := by decide +kernel

theorem step3_9 : sAt cert 3 9 = true := by decide +kernel

theorem step3_10 : sAt cert 3 10 = true := by decide +kernel

theorem step3_11 : sAt cert 3 11 = true := by decide +kernel

theorem step3_12 : sAt cert 3 12 = true := by decide +kernel

theorem step3_13 : sAt cert 3 13 = true := by decide +kernel

theorem step3_14 : sAt cert 3 14 = true := by decide +kernel

theorem step3_15 : sAt cert 3 15 = true := by decide +kernel

theorem step3_16 : sAt cert 3 16 = true := by decide +kernel

theorem step3_17 : sAt cert 3 17 = true := by decide +kernel

theorem step3_18 : sAt cert 3 18 = true := by decide +kernel

theorem step3_19 : sAt cert 3 19 = true := by decide +kernel

theorem step3_20 : sAt cert 3 20 = true := by decide +kernel

theorem step3_21 : sAt cert 3 21 = true := by decide +kernel

theorem step3_22 : sAt cert 3 22 = true := by decide +kernel

theorem step3_23 : sAt cert 3 23 = true := by decide +kernel

theorem step3_24 : sAt cert 3 24 = true := by decide +kernel

theorem step3_25 : sAt cert 3 25 = true := by decide +kernel

theorem step3_26 : sAt cert 3 26 = true := by decide +kernel

theorem step3_27 : sAt cert 3 27 = true := by decide +kernel

theorem stepPass3 (i : Nat) (hi : i < stepsLen cert 3) : sAt cert 3 i = true :=
  match i, hi with
  | 0, _ => step3_0
  | 1, _ => step3_1
  | 2, _ => step3_2
  | 3, _ => step3_3
  | 4, _ => step3_4
  | 5, _ => step3_5
  | 6, _ => step3_6
  | 7, _ => step3_7
  | 8, _ => step3_8
  | 9, _ => step3_9
  | 10, _ => step3_10
  | 11, _ => step3_11
  | 12, _ => step3_12
  | 13, _ => step3_13
  | 14, _ => step3_14
  | 15, _ => step3_15
  | 16, _ => step3_16
  | 17, _ => step3_17
  | 18, _ => step3_18
  | 19, _ => step3_19
  | 20, _ => step3_20
  | 21, _ => step3_21
  | 22, _ => step3_22
  | 23, _ => step3_23
  | 24, _ => step3_24
  | 25, _ => step3_25
  | 26, _ => step3_26
  | 27, _ => step3_27
  | m + 28, h => absurd h (by rw [stepLen3]; omega)

theorem rowLen3 : countedLen cert 3 = 59 := by decide +kernel

theorem row3_0 : kAt cert 3 0 = true := by decide +kernel

theorem row3_1 : kAt cert 3 1 = true := by decide +kernel

theorem row3_2 : kAt cert 3 2 = true := by decide +kernel

theorem row3_3 : kAt cert 3 3 = true := by decide +kernel

theorem row3_4 : kAt cert 3 4 = true := by decide +kernel

theorem row3_5 : kAt cert 3 5 = true := by decide +kernel

theorem row3_6 : kAt cert 3 6 = true := by decide +kernel

theorem row3_7 : kAt cert 3 7 = true := by decide +kernel

theorem row3_8 : kAt cert 3 8 = true := by decide +kernel

theorem row3_9 : kAt cert 3 9 = true := by decide +kernel

theorem row3_10 : kAt cert 3 10 = true := by decide +kernel

theorem row3_11 : kAt cert 3 11 = true := by decide +kernel

theorem row3_12 : kAt cert 3 12 = true := by decide +kernel

theorem row3_13 : kAt cert 3 13 = true := by decide +kernel

theorem row3_14 : kAt cert 3 14 = true := by decide +kernel

theorem row3_15 : kAt cert 3 15 = true := by decide +kernel

theorem row3_16 : kAt cert 3 16 = true := by decide +kernel

theorem row3_17 : kAt cert 3 17 = true := by decide +kernel

theorem row3_18 : kAt cert 3 18 = true := by decide +kernel

theorem row3_19 : kAt cert 3 19 = true := by decide +kernel

theorem row3_20 : kAt cert 3 20 = true := by decide +kernel

theorem row3_21 : kAt cert 3 21 = true := by decide +kernel

theorem row3_22 : kAt cert 3 22 = true := by decide +kernel

theorem row3_23 : kAt cert 3 23 = true := by decide +kernel

theorem row3_24 : kAt cert 3 24 = true := by decide +kernel

theorem row3_25 : kAt cert 3 25 = true := by decide +kernel

theorem row3_26 : kAt cert 3 26 = true := by decide +kernel

theorem row3_27 : kAt cert 3 27 = true := by decide +kernel

theorem row3_28 : kAt cert 3 28 = true := by decide +kernel

theorem row3_29 : kAt cert 3 29 = true := by decide +kernel

theorem row3_30 : kAt cert 3 30 = true := by decide +kernel

theorem row3_31 : kAt cert 3 31 = true := by decide +kernel

theorem row3_32 : kAt cert 3 32 = true := by decide +kernel

theorem row3_33 : kAt cert 3 33 = true := by decide +kernel

theorem row3_34 : kAt cert 3 34 = true := by decide +kernel

theorem row3_35 : kAt cert 3 35 = true := by decide +kernel

theorem row3_36 : kAt cert 3 36 = true := by decide +kernel

theorem row3_37 : kAt cert 3 37 = true := by decide +kernel

theorem row3_38 : kAt cert 3 38 = true := by decide +kernel

theorem row3_39 : kAt cert 3 39 = true := by decide +kernel

theorem row3_40 : kAt cert 3 40 = true := by decide +kernel

theorem row3_41 : kAt cert 3 41 = true := by decide +kernel

theorem row3_42 : kAt cert 3 42 = true := by decide +kernel

theorem row3_43 : kAt cert 3 43 = true := by decide +kernel

theorem row3_44 : kAt cert 3 44 = true := by decide +kernel

theorem row3_45 : kAt cert 3 45 = true := by decide +kernel

theorem row3_46 : kAt cert 3 46 = true := by decide +kernel

theorem row3_47 : kAt cert 3 47 = true := by decide +kernel

theorem row3_48 : kAt cert 3 48 = true := by decide +kernel

theorem row3_49 : kAt cert 3 49 = true := by decide +kernel

theorem row3_50 : kAt cert 3 50 = true := by decide +kernel

theorem row3_51 : kAt cert 3 51 = true := by decide +kernel

theorem row3_52 : kAt cert 3 52 = true := by decide +kernel

theorem row3_53 : kAt cert 3 53 = true := by decide +kernel

theorem row3_54 : kAt cert 3 54 = true := by decide +kernel

theorem row3_55 : kAt cert 3 55 = true := by decide +kernel

theorem row3_56 : kAt cert 3 56 = true := by decide +kernel

theorem row3_57 : kAt cert 3 57 = true := by decide +kernel

theorem row3_58 : kAt cert 3 58 = true := by decide +kernel

theorem rowPass3 (i : Nat) (hi : i < countedLen cert 3) : kAt cert 3 i = true :=
  match i, hi with
  | 0, _ => row3_0
  | 1, _ => row3_1
  | 2, _ => row3_2
  | 3, _ => row3_3
  | 4, _ => row3_4
  | 5, _ => row3_5
  | 6, _ => row3_6
  | 7, _ => row3_7
  | 8, _ => row3_8
  | 9, _ => row3_9
  | 10, _ => row3_10
  | 11, _ => row3_11
  | 12, _ => row3_12
  | 13, _ => row3_13
  | 14, _ => row3_14
  | 15, _ => row3_15
  | 16, _ => row3_16
  | 17, _ => row3_17
  | 18, _ => row3_18
  | 19, _ => row3_19
  | 20, _ => row3_20
  | 21, _ => row3_21
  | 22, _ => row3_22
  | 23, _ => row3_23
  | 24, _ => row3_24
  | 25, _ => row3_25
  | 26, _ => row3_26
  | 27, _ => row3_27
  | 28, _ => row3_28
  | 29, _ => row3_29
  | 30, _ => row3_30
  | 31, _ => row3_31
  | 32, _ => row3_32
  | 33, _ => row3_33
  | 34, _ => row3_34
  | 35, _ => row3_35
  | 36, _ => row3_36
  | 37, _ => row3_37
  | 38, _ => row3_38
  | 39, _ => row3_39
  | 40, _ => row3_40
  | 41, _ => row3_41
  | 42, _ => row3_42
  | 43, _ => row3_43
  | 44, _ => row3_44
  | 45, _ => row3_45
  | 46, _ => row3_46
  | 47, _ => row3_47
  | 48, _ => row3_48
  | 49, _ => row3_49
  | 50, _ => row3_50
  | 51, _ => row3_51
  | 52, _ => row3_52
  | 53, _ => row3_53
  | 54, _ => row3_54
  | 55, _ => row3_55
  | 56, _ => row3_56
  | 57, _ => row3_57
  | 58, _ => row3_58
  | m + 59, h => absurd h (by rw [rowLen3]; omega)

end Extension83
