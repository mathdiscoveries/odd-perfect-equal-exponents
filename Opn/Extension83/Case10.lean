/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Extension83.Data
import Opn.Extension83.Case6

@[expose] public section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

open T2

namespace Extension83

theorem need10 : nAt cert 10 = true := by decide +kernel

theorem stepLen10 : stepsLen cert 10 = 27 := by decide +kernel

theorem step10_0 : sAt cert 10 0 = true := by decide +kernel

theorem step10_1 : sAt cert 10 1 = true := by decide +kernel

theorem step10_2 : sAt cert 10 2 = true := by decide +kernel

theorem step10_3 : sAt cert 10 3 = true := by decide +kernel

theorem step10_4 : sAt cert 10 4 = true := by decide +kernel

theorem step10_5 : sAt cert 10 5 = true := by decide +kernel

theorem step10_6 : sAt cert 10 6 = true := by decide +kernel

theorem step10_7 : sAt cert 10 7 = true := by decide +kernel

theorem step10_8 : sAt cert 10 8 = true := by decide +kernel

theorem step10_9 : sAt cert 10 9 = true := by decide +kernel

theorem step10_10 : sAt cert 10 10 = true := by decide +kernel

theorem step10_11 : sAt cert 10 11 = true := by decide +kernel

theorem step10_12 : sAt cert 10 12 = true := by decide +kernel

theorem step10_13 : sAt cert 10 13 = true := by decide +kernel

theorem step10_14 : sAt cert 10 14 = true := by decide +kernel

theorem step10_15 : sAt cert 10 15 = true := by decide +kernel

theorem step10_16 : sAt cert 10 16 = true := by decide +kernel

theorem step10_17 : sAt cert 10 17 = true := by decide +kernel

theorem step10_18 : sAt cert 10 18 = true := by decide +kernel

theorem step10_19 : sAt cert 10 19 = true := by decide +kernel

theorem step10_20 : sAt cert 10 20 = true := by decide +kernel

theorem step10_21 : sAt cert 10 21 = true := by decide +kernel

theorem step10_22 : sAt cert 10 22 = true := by decide +kernel

theorem step10_23 : sAt cert 10 23 = true := by decide +kernel

theorem step10_24 : sAt cert 10 24 = true := by decide +kernel

theorem step10_25 : sAt cert 10 25 = true := by decide +kernel

theorem step10_26 : sAt cert 10 26 = true := by decide +kernel

theorem stepPass10 (i : Nat) (hi : i < stepsLen cert 10) : sAt cert 10 i = true :=
  match i, hi with
  | 0, _ => step10_0
  | 1, _ => step10_1
  | 2, _ => step10_2
  | 3, _ => step10_3
  | 4, _ => step10_4
  | 5, _ => step10_5
  | 6, _ => step10_6
  | 7, _ => step10_7
  | 8, _ => step10_8
  | 9, _ => step10_9
  | 10, _ => step10_10
  | 11, _ => step10_11
  | 12, _ => step10_12
  | 13, _ => step10_13
  | 14, _ => step10_14
  | 15, _ => step10_15
  | 16, _ => step10_16
  | 17, _ => step10_17
  | 18, _ => step10_18
  | 19, _ => step10_19
  | 20, _ => step10_20
  | 21, _ => step10_21
  | 22, _ => step10_22
  | 23, _ => step10_23
  | 24, _ => step10_24
  | 25, _ => step10_25
  | 26, _ => step10_26
  | m + 27, h => absurd h (by rw [stepLen10]; omega)

theorem rowLen10 : countedLen cert 10 = 59 := by decide +kernel

theorem row10_0 : kAt cert 10 0 = true := by decide +kernel

theorem row10_1 : kAt cert 10 1 = true := by decide +kernel

theorem row10_2 : kAt cert 10 2 = true := by decide +kernel

theorem row10_3 : kAt cert 10 3 = true := by decide +kernel

theorem row10_4 : kAt cert 10 4 = true := by decide +kernel

theorem row10_5 : kAt cert 10 5 = true := by decide +kernel

theorem row10_6 : kAt cert 10 6 = true := by decide +kernel

theorem row10_7 : kAt cert 10 7 = true := by decide +kernel

theorem row10_8 : kAt cert 10 8 = true := by decide +kernel

theorem row10_9 : kAt cert 10 9 = true := by decide +kernel

theorem row10_10 : kAt cert 10 10 = true := by decide +kernel

theorem row10_11 : kAt cert 10 11 = true := by decide +kernel

theorem row10_12 : kAt cert 10 12 = true := by decide +kernel

theorem row10_13 : kAt cert 10 13 = true := by decide +kernel

theorem row10_14 : kAt cert 10 14 = true := by decide +kernel

theorem row10_15 : kAt cert 10 15 = true := by decide +kernel

theorem row10_16 : kAt cert 10 16 = true := by decide +kernel

theorem row10_17 : kAt cert 10 17 = true := by decide +kernel

theorem row10_18 : kAt cert 10 18 = true := by decide +kernel

theorem row10_19 : kAt cert 10 19 = true := by decide +kernel

theorem row10_20 : kAt cert 10 20 = true := by decide +kernel

theorem row10_21 : kAt cert 10 21 = true := by decide +kernel

theorem row10_22 : kAt cert 10 22 = true := by decide +kernel

theorem row10_23 : kAt cert 10 23 = true := by decide +kernel

theorem row10_24 : kAt cert 10 24 = true := by decide +kernel

theorem row10_25 : kAt cert 10 25 = true := by decide +kernel

theorem row10_26 : kAt cert 10 26 = true := by decide +kernel

theorem row10_27 : kAt cert 10 27 = true := by decide +kernel

theorem row10_28 : kAt cert 10 28 = true := by decide +kernel

theorem row10_29 : kAt cert 10 29 = true := by decide +kernel

theorem row10_30 : kAt cert 10 30 = true := by decide +kernel

theorem row10_31 : kAt cert 10 31 = true := by decide +kernel

theorem row10_32 : kAt cert 10 32 = true := by decide +kernel

theorem row10_33 : kAt cert 10 33 = true := by decide +kernel

theorem row10_34 : kAt cert 10 34 = true := by decide +kernel

theorem row10_35 : kAt cert 10 35 = true := by decide +kernel

theorem row10_36 : kAt cert 10 36 = true := by decide +kernel

theorem row10_37 : kAt cert 10 37 = true := by decide +kernel

theorem row10_38 : kAt cert 10 38 = true := by decide +kernel

theorem row10_39 : kAt cert 10 39 = true := by decide +kernel

theorem row10_40 : kAt cert 10 40 = true := by decide +kernel

theorem row10_41 : kAt cert 10 41 = true := by decide +kernel

theorem row10_42 : kAt cert 10 42 = true := by decide +kernel

theorem row10_43 : kAt cert 10 43 = true := by decide +kernel

theorem row10_44 : kAt cert 10 44 = true := by decide +kernel

theorem row10_45 : kAt cert 10 45 = true := by decide +kernel

theorem row10_46 : kAt cert 10 46 = true := by decide +kernel

theorem row10_47 : kAt cert 10 47 = true := by decide +kernel

theorem row10_48 : kAt cert 10 48 = true := by decide +kernel

theorem row10_49 : kAt cert 10 49 = true := by decide +kernel

theorem row10_50 : kAt cert 10 50 = true := by decide +kernel

theorem row10_51 : kAt cert 10 51 = true := by decide +kernel

theorem row10_52 : kAt cert 10 52 = true := by decide +kernel

theorem row10_53 : kAt cert 10 53 = true := by decide +kernel

theorem row10_54 : kAt cert 10 54 = true := by decide +kernel

theorem row10_55 : kAt cert 10 55 = true := by decide +kernel

theorem row10_56 : kAt cert 10 56 = true := by decide +kernel

theorem row10_57 : kAt cert 10 57 = true := by decide +kernel

theorem row10_58 : kAt cert 10 58 = true := by decide +kernel

theorem rowPass10 (i : Nat) (hi : i < countedLen cert 10) : kAt cert 10 i = true :=
  match i, hi with
  | 0, _ => row10_0
  | 1, _ => row10_1
  | 2, _ => row10_2
  | 3, _ => row10_3
  | 4, _ => row10_4
  | 5, _ => row10_5
  | 6, _ => row10_6
  | 7, _ => row10_7
  | 8, _ => row10_8
  | 9, _ => row10_9
  | 10, _ => row10_10
  | 11, _ => row10_11
  | 12, _ => row10_12
  | 13, _ => row10_13
  | 14, _ => row10_14
  | 15, _ => row10_15
  | 16, _ => row10_16
  | 17, _ => row10_17
  | 18, _ => row10_18
  | 19, _ => row10_19
  | 20, _ => row10_20
  | 21, _ => row10_21
  | 22, _ => row10_22
  | 23, _ => row10_23
  | 24, _ => row10_24
  | 25, _ => row10_25
  | 26, _ => row10_26
  | 27, _ => row10_27
  | 28, _ => row10_28
  | 29, _ => row10_29
  | 30, _ => row10_30
  | 31, _ => row10_31
  | 32, _ => row10_32
  | 33, _ => row10_33
  | 34, _ => row10_34
  | 35, _ => row10_35
  | 36, _ => row10_36
  | 37, _ => row10_37
  | 38, _ => row10_38
  | 39, _ => row10_39
  | 40, _ => row10_40
  | 41, _ => row10_41
  | 42, _ => row10_42
  | 43, _ => row10_43
  | 44, _ => row10_44
  | 45, _ => row10_45
  | 46, _ => row10_46
  | 47, _ => row10_47
  | 48, _ => row10_48
  | 49, _ => row10_49
  | 50, _ => row10_50
  | 51, _ => row10_51
  | 52, _ => row10_52
  | 53, _ => row10_53
  | 54, _ => row10_54
  | 55, _ => row10_55
  | 56, _ => row10_56
  | 57, _ => row10_57
  | 58, _ => row10_58
  | m + 59, h => absurd h (by rw [rowLen10]; omega)

end Extension83
