/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Extension83.Data
import Opn.Extension83.Case0

@[expose] public section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

open T2

namespace Extension83

theorem need4 : nAt cert 4 = true := by decide +kernel

theorem stepLen4 : stepsLen cert 4 = 28 := by decide +kernel

theorem step4_0 : sAt cert 4 0 = true := by decide +kernel

theorem step4_1 : sAt cert 4 1 = true := by decide +kernel

theorem step4_2 : sAt cert 4 2 = true := by decide +kernel

theorem step4_3 : sAt cert 4 3 = true := by decide +kernel

theorem step4_4 : sAt cert 4 4 = true := by decide +kernel

theorem step4_5 : sAt cert 4 5 = true := by decide +kernel

theorem step4_6 : sAt cert 4 6 = true := by decide +kernel

theorem step4_7 : sAt cert 4 7 = true := by decide +kernel

theorem step4_8 : sAt cert 4 8 = true := by decide +kernel

theorem step4_9 : sAt cert 4 9 = true := by decide +kernel

theorem step4_10 : sAt cert 4 10 = true := by decide +kernel

theorem step4_11 : sAt cert 4 11 = true := by decide +kernel

theorem step4_12 : sAt cert 4 12 = true := by decide +kernel

theorem step4_13 : sAt cert 4 13 = true := by decide +kernel

theorem step4_14 : sAt cert 4 14 = true := by decide +kernel

theorem step4_15 : sAt cert 4 15 = true := by decide +kernel

theorem step4_16 : sAt cert 4 16 = true := by decide +kernel

theorem step4_17 : sAt cert 4 17 = true := by decide +kernel

theorem step4_18 : sAt cert 4 18 = true := by decide +kernel

theorem step4_19 : sAt cert 4 19 = true := by decide +kernel

theorem step4_20 : sAt cert 4 20 = true := by decide +kernel

theorem step4_21 : sAt cert 4 21 = true := by decide +kernel

theorem step4_22 : sAt cert 4 22 = true := by decide +kernel

theorem step4_23 : sAt cert 4 23 = true := by decide +kernel

theorem step4_24 : sAt cert 4 24 = true := by decide +kernel

theorem step4_25 : sAt cert 4 25 = true := by decide +kernel

theorem step4_26 : sAt cert 4 26 = true := by decide +kernel

theorem step4_27 : sAt cert 4 27 = true := by decide +kernel

theorem stepPass4 (i : Nat) (hi : i < stepsLen cert 4) : sAt cert 4 i = true :=
  match i, hi with
  | 0, _ => step4_0
  | 1, _ => step4_1
  | 2, _ => step4_2
  | 3, _ => step4_3
  | 4, _ => step4_4
  | 5, _ => step4_5
  | 6, _ => step4_6
  | 7, _ => step4_7
  | 8, _ => step4_8
  | 9, _ => step4_9
  | 10, _ => step4_10
  | 11, _ => step4_11
  | 12, _ => step4_12
  | 13, _ => step4_13
  | 14, _ => step4_14
  | 15, _ => step4_15
  | 16, _ => step4_16
  | 17, _ => step4_17
  | 18, _ => step4_18
  | 19, _ => step4_19
  | 20, _ => step4_20
  | 21, _ => step4_21
  | 22, _ => step4_22
  | 23, _ => step4_23
  | 24, _ => step4_24
  | 25, _ => step4_25
  | 26, _ => step4_26
  | 27, _ => step4_27
  | m + 28, h => absurd h (by rw [stepLen4]; omega)

theorem rowLen4 : countedLen cert 4 = 59 := by decide +kernel

theorem row4_0 : kAt cert 4 0 = true := by decide +kernel

theorem row4_1 : kAt cert 4 1 = true := by decide +kernel

theorem row4_2 : kAt cert 4 2 = true := by decide +kernel

theorem row4_3 : kAt cert 4 3 = true := by decide +kernel

theorem row4_4 : kAt cert 4 4 = true := by decide +kernel

theorem row4_5 : kAt cert 4 5 = true := by decide +kernel

theorem row4_6 : kAt cert 4 6 = true := by decide +kernel

theorem row4_7 : kAt cert 4 7 = true := by decide +kernel

theorem row4_8 : kAt cert 4 8 = true := by decide +kernel

theorem row4_9 : kAt cert 4 9 = true := by decide +kernel

theorem row4_10 : kAt cert 4 10 = true := by decide +kernel

theorem row4_11 : kAt cert 4 11 = true := by decide +kernel

theorem row4_12 : kAt cert 4 12 = true := by decide +kernel

theorem row4_13 : kAt cert 4 13 = true := by decide +kernel

theorem row4_14 : kAt cert 4 14 = true := by decide +kernel

theorem row4_15 : kAt cert 4 15 = true := by decide +kernel

theorem row4_16 : kAt cert 4 16 = true := by decide +kernel

theorem row4_17 : kAt cert 4 17 = true := by decide +kernel

theorem row4_18 : kAt cert 4 18 = true := by decide +kernel

theorem row4_19 : kAt cert 4 19 = true := by decide +kernel

theorem row4_20 : kAt cert 4 20 = true := by decide +kernel

theorem row4_21 : kAt cert 4 21 = true := by decide +kernel

theorem row4_22 : kAt cert 4 22 = true := by decide +kernel

theorem row4_23 : kAt cert 4 23 = true := by decide +kernel

theorem row4_24 : kAt cert 4 24 = true := by decide +kernel

theorem row4_25 : kAt cert 4 25 = true := by decide +kernel

theorem row4_26 : kAt cert 4 26 = true := by decide +kernel

theorem row4_27 : kAt cert 4 27 = true := by decide +kernel

theorem row4_28 : kAt cert 4 28 = true := by decide +kernel

theorem row4_29 : kAt cert 4 29 = true := by decide +kernel

theorem row4_30 : kAt cert 4 30 = true := by decide +kernel

theorem row4_31 : kAt cert 4 31 = true := by decide +kernel

theorem row4_32 : kAt cert 4 32 = true := by decide +kernel

theorem row4_33 : kAt cert 4 33 = true := by decide +kernel

theorem row4_34 : kAt cert 4 34 = true := by decide +kernel

theorem row4_35 : kAt cert 4 35 = true := by decide +kernel

theorem row4_36 : kAt cert 4 36 = true := by decide +kernel

theorem row4_37 : kAt cert 4 37 = true := by decide +kernel

theorem row4_38 : kAt cert 4 38 = true := by decide +kernel

theorem row4_39 : kAt cert 4 39 = true := by decide +kernel

theorem row4_40 : kAt cert 4 40 = true := by decide +kernel

theorem row4_41 : kAt cert 4 41 = true := by decide +kernel

theorem row4_42 : kAt cert 4 42 = true := by decide +kernel

theorem row4_43 : kAt cert 4 43 = true := by decide +kernel

theorem row4_44 : kAt cert 4 44 = true := by decide +kernel

theorem row4_45 : kAt cert 4 45 = true := by decide +kernel

theorem row4_46 : kAt cert 4 46 = true := by decide +kernel

theorem row4_47 : kAt cert 4 47 = true := by decide +kernel

theorem row4_48 : kAt cert 4 48 = true := by decide +kernel

theorem row4_49 : kAt cert 4 49 = true := by decide +kernel

theorem row4_50 : kAt cert 4 50 = true := by decide +kernel

theorem row4_51 : kAt cert 4 51 = true := by decide +kernel

theorem row4_52 : kAt cert 4 52 = true := by decide +kernel

theorem row4_53 : kAt cert 4 53 = true := by decide +kernel

theorem row4_54 : kAt cert 4 54 = true := by decide +kernel

theorem row4_55 : kAt cert 4 55 = true := by decide +kernel

theorem row4_56 : kAt cert 4 56 = true := by decide +kernel

theorem row4_57 : kAt cert 4 57 = true := by decide +kernel

theorem row4_58 : kAt cert 4 58 = true := by decide +kernel

theorem rowPass4 (i : Nat) (hi : i < countedLen cert 4) : kAt cert 4 i = true :=
  match i, hi with
  | 0, _ => row4_0
  | 1, _ => row4_1
  | 2, _ => row4_2
  | 3, _ => row4_3
  | 4, _ => row4_4
  | 5, _ => row4_5
  | 6, _ => row4_6
  | 7, _ => row4_7
  | 8, _ => row4_8
  | 9, _ => row4_9
  | 10, _ => row4_10
  | 11, _ => row4_11
  | 12, _ => row4_12
  | 13, _ => row4_13
  | 14, _ => row4_14
  | 15, _ => row4_15
  | 16, _ => row4_16
  | 17, _ => row4_17
  | 18, _ => row4_18
  | 19, _ => row4_19
  | 20, _ => row4_20
  | 21, _ => row4_21
  | 22, _ => row4_22
  | 23, _ => row4_23
  | 24, _ => row4_24
  | 25, _ => row4_25
  | 26, _ => row4_26
  | 27, _ => row4_27
  | 28, _ => row4_28
  | 29, _ => row4_29
  | 30, _ => row4_30
  | 31, _ => row4_31
  | 32, _ => row4_32
  | 33, _ => row4_33
  | 34, _ => row4_34
  | 35, _ => row4_35
  | 36, _ => row4_36
  | 37, _ => row4_37
  | 38, _ => row4_38
  | 39, _ => row4_39
  | 40, _ => row4_40
  | 41, _ => row4_41
  | 42, _ => row4_42
  | 43, _ => row4_43
  | 44, _ => row4_44
  | 45, _ => row4_45
  | 46, _ => row4_46
  | 47, _ => row4_47
  | 48, _ => row4_48
  | 49, _ => row4_49
  | 50, _ => row4_50
  | 51, _ => row4_51
  | 52, _ => row4_52
  | 53, _ => row4_53
  | 54, _ => row4_54
  | 55, _ => row4_55
  | 56, _ => row4_56
  | 57, _ => row4_57
  | 58, _ => row4_58
  | m + 59, h => absurd h (by rw [rowLen4]; omega)

end Extension83
