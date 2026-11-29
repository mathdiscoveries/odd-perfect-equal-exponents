/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Extension83.Data
import Opn.Extension79.Case12

@[expose] public section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

open T2

namespace Extension83

theorem need0 : nAt cert 0 = true := by decide +kernel

theorem stepLen0 : stepsLen cert 0 = 29 := by decide +kernel

theorem step0_0 : sAt cert 0 0 = true := by decide +kernel

theorem step0_1 : sAt cert 0 1 = true := by decide +kernel

theorem step0_2 : sAt cert 0 2 = true := by decide +kernel

theorem step0_3 : sAt cert 0 3 = true := by decide +kernel

theorem step0_4 : sAt cert 0 4 = true := by decide +kernel

theorem step0_5 : sAt cert 0 5 = true := by decide +kernel

theorem step0_6 : sAt cert 0 6 = true := by decide +kernel

theorem step0_7 : sAt cert 0 7 = true := by decide +kernel

theorem step0_8 : sAt cert 0 8 = true := by decide +kernel

theorem step0_9 : sAt cert 0 9 = true := by decide +kernel

theorem step0_10 : sAt cert 0 10 = true := by decide +kernel

theorem step0_11 : sAt cert 0 11 = true := by decide +kernel

theorem step0_12 : sAt cert 0 12 = true := by decide +kernel

theorem step0_13 : sAt cert 0 13 = true := by decide +kernel

theorem step0_14 : sAt cert 0 14 = true := by decide +kernel

theorem step0_15 : sAt cert 0 15 = true := by decide +kernel

theorem step0_16 : sAt cert 0 16 = true := by decide +kernel

theorem step0_17 : sAt cert 0 17 = true := by decide +kernel

theorem step0_18 : sAt cert 0 18 = true := by decide +kernel

theorem step0_19 : sAt cert 0 19 = true := by decide +kernel

theorem step0_20 : sAt cert 0 20 = true := by decide +kernel

theorem step0_21 : sAt cert 0 21 = true := by decide +kernel

theorem step0_22 : sAt cert 0 22 = true := by decide +kernel

theorem step0_23 : sAt cert 0 23 = true := by decide +kernel

theorem step0_24 : sAt cert 0 24 = true := by decide +kernel

theorem step0_25 : sAt cert 0 25 = true := by decide +kernel

theorem step0_26 : sAt cert 0 26 = true := by decide +kernel

theorem step0_27 : sAt cert 0 27 = true := by decide +kernel

theorem step0_28 : sAt cert 0 28 = true := by decide +kernel

theorem stepPass0 (i : Nat) (hi : i < stepsLen cert 0) : sAt cert 0 i = true :=
  match i, hi with
  | 0, _ => step0_0
  | 1, _ => step0_1
  | 2, _ => step0_2
  | 3, _ => step0_3
  | 4, _ => step0_4
  | 5, _ => step0_5
  | 6, _ => step0_6
  | 7, _ => step0_7
  | 8, _ => step0_8
  | 9, _ => step0_9
  | 10, _ => step0_10
  | 11, _ => step0_11
  | 12, _ => step0_12
  | 13, _ => step0_13
  | 14, _ => step0_14
  | 15, _ => step0_15
  | 16, _ => step0_16
  | 17, _ => step0_17
  | 18, _ => step0_18
  | 19, _ => step0_19
  | 20, _ => step0_20
  | 21, _ => step0_21
  | 22, _ => step0_22
  | 23, _ => step0_23
  | 24, _ => step0_24
  | 25, _ => step0_25
  | 26, _ => step0_26
  | 27, _ => step0_27
  | 28, _ => step0_28
  | m + 29, h => absurd h (by rw [stepLen0]; omega)

theorem rowLen0 : countedLen cert 0 = 59 := by decide +kernel

theorem row0_0 : kAt cert 0 0 = true := by decide +kernel

theorem row0_1 : kAt cert 0 1 = true := by decide +kernel

theorem row0_2 : kAt cert 0 2 = true := by decide +kernel

theorem row0_3 : kAt cert 0 3 = true := by decide +kernel

theorem row0_4 : kAt cert 0 4 = true := by decide +kernel

theorem row0_5 : kAt cert 0 5 = true := by decide +kernel

theorem row0_6 : kAt cert 0 6 = true := by decide +kernel

theorem row0_7 : kAt cert 0 7 = true := by decide +kernel

theorem row0_8 : kAt cert 0 8 = true := by decide +kernel

theorem row0_9 : kAt cert 0 9 = true := by decide +kernel

theorem row0_10 : kAt cert 0 10 = true := by decide +kernel

theorem row0_11 : kAt cert 0 11 = true := by decide +kernel

theorem row0_12 : kAt cert 0 12 = true := by decide +kernel

theorem row0_13 : kAt cert 0 13 = true := by decide +kernel

theorem row0_14 : kAt cert 0 14 = true := by decide +kernel

theorem row0_15 : kAt cert 0 15 = true := by decide +kernel

theorem row0_16 : kAt cert 0 16 = true := by decide +kernel

theorem row0_17 : kAt cert 0 17 = true := by decide +kernel

theorem row0_18 : kAt cert 0 18 = true := by decide +kernel

theorem row0_19 : kAt cert 0 19 = true := by decide +kernel

theorem row0_20 : kAt cert 0 20 = true := by decide +kernel

theorem row0_21 : kAt cert 0 21 = true := by decide +kernel

theorem row0_22 : kAt cert 0 22 = true := by decide +kernel

theorem row0_23 : kAt cert 0 23 = true := by decide +kernel

theorem row0_24 : kAt cert 0 24 = true := by decide +kernel

theorem row0_25 : kAt cert 0 25 = true := by decide +kernel

theorem row0_26 : kAt cert 0 26 = true := by decide +kernel

theorem row0_27 : kAt cert 0 27 = true := by decide +kernel

theorem row0_28 : kAt cert 0 28 = true := by decide +kernel

theorem row0_29 : kAt cert 0 29 = true := by decide +kernel

theorem row0_30 : kAt cert 0 30 = true := by decide +kernel

theorem row0_31 : kAt cert 0 31 = true := by decide +kernel

theorem row0_32 : kAt cert 0 32 = true := by decide +kernel

theorem row0_33 : kAt cert 0 33 = true := by decide +kernel

theorem row0_34 : kAt cert 0 34 = true := by decide +kernel

theorem row0_35 : kAt cert 0 35 = true := by decide +kernel

theorem row0_36 : kAt cert 0 36 = true := by decide +kernel

theorem row0_37 : kAt cert 0 37 = true := by decide +kernel

theorem row0_38 : kAt cert 0 38 = true := by decide +kernel

theorem row0_39 : kAt cert 0 39 = true := by decide +kernel

theorem row0_40 : kAt cert 0 40 = true := by decide +kernel

theorem row0_41 : kAt cert 0 41 = true := by decide +kernel

theorem row0_42 : kAt cert 0 42 = true := by decide +kernel

theorem row0_43 : kAt cert 0 43 = true := by decide +kernel

theorem row0_44 : kAt cert 0 44 = true := by decide +kernel

theorem row0_45 : kAt cert 0 45 = true := by decide +kernel

theorem row0_46 : kAt cert 0 46 = true := by decide +kernel

theorem row0_47 : kAt cert 0 47 = true := by decide +kernel

theorem row0_48 : kAt cert 0 48 = true := by decide +kernel

theorem row0_49 : kAt cert 0 49 = true := by decide +kernel

theorem row0_50 : kAt cert 0 50 = true := by decide +kernel

theorem row0_51 : kAt cert 0 51 = true := by decide +kernel

theorem row0_52 : kAt cert 0 52 = true := by decide +kernel

theorem row0_53 : kAt cert 0 53 = true := by decide +kernel

theorem row0_54 : kAt cert 0 54 = true := by decide +kernel

theorem row0_55 : kAt cert 0 55 = true := by decide +kernel

theorem row0_56 : kAt cert 0 56 = true := by decide +kernel

theorem row0_57 : kAt cert 0 57 = true := by decide +kernel

theorem row0_58 : kAt cert 0 58 = true := by decide +kernel

theorem rowPass0 (i : Nat) (hi : i < countedLen cert 0) : kAt cert 0 i = true :=
  match i, hi with
  | 0, _ => row0_0
  | 1, _ => row0_1
  | 2, _ => row0_2
  | 3, _ => row0_3
  | 4, _ => row0_4
  | 5, _ => row0_5
  | 6, _ => row0_6
  | 7, _ => row0_7
  | 8, _ => row0_8
  | 9, _ => row0_9
  | 10, _ => row0_10
  | 11, _ => row0_11
  | 12, _ => row0_12
  | 13, _ => row0_13
  | 14, _ => row0_14
  | 15, _ => row0_15
  | 16, _ => row0_16
  | 17, _ => row0_17
  | 18, _ => row0_18
  | 19, _ => row0_19
  | 20, _ => row0_20
  | 21, _ => row0_21
  | 22, _ => row0_22
  | 23, _ => row0_23
  | 24, _ => row0_24
  | 25, _ => row0_25
  | 26, _ => row0_26
  | 27, _ => row0_27
  | 28, _ => row0_28
  | 29, _ => row0_29
  | 30, _ => row0_30
  | 31, _ => row0_31
  | 32, _ => row0_32
  | 33, _ => row0_33
  | 34, _ => row0_34
  | 35, _ => row0_35
  | 36, _ => row0_36
  | 37, _ => row0_37
  | 38, _ => row0_38
  | 39, _ => row0_39
  | 40, _ => row0_40
  | 41, _ => row0_41
  | 42, _ => row0_42
  | 43, _ => row0_43
  | 44, _ => row0_44
  | 45, _ => row0_45
  | 46, _ => row0_46
  | 47, _ => row0_47
  | 48, _ => row0_48
  | 49, _ => row0_49
  | 50, _ => row0_50
  | 51, _ => row0_51
  | 52, _ => row0_52
  | 53, _ => row0_53
  | 54, _ => row0_54
  | 55, _ => row0_55
  | 56, _ => row0_56
  | 57, _ => row0_57
  | 58, _ => row0_58
  | m + 59, h => absurd h (by rw [rowLen0]; omega)

end Extension83
