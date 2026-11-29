/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Extension83.Data
import Opn.Extension83.Case4

@[expose] public section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

open T2

namespace Extension83

theorem need8 : nAt cert 8 = true := by decide +kernel

theorem stepLen8 : stepsLen cert 8 = 28 := by decide +kernel

theorem step8_0 : sAt cert 8 0 = true := by decide +kernel

theorem step8_1 : sAt cert 8 1 = true := by decide +kernel

theorem step8_2 : sAt cert 8 2 = true := by decide +kernel

theorem step8_3 : sAt cert 8 3 = true := by decide +kernel

theorem step8_4 : sAt cert 8 4 = true := by decide +kernel

theorem step8_5 : sAt cert 8 5 = true := by decide +kernel

theorem step8_6 : sAt cert 8 6 = true := by decide +kernel

theorem step8_7 : sAt cert 8 7 = true := by decide +kernel

theorem step8_8 : sAt cert 8 8 = true := by decide +kernel

theorem step8_9 : sAt cert 8 9 = true := by decide +kernel

theorem step8_10 : sAt cert 8 10 = true := by decide +kernel

theorem step8_11 : sAt cert 8 11 = true := by decide +kernel

theorem step8_12 : sAt cert 8 12 = true := by decide +kernel

theorem step8_13 : sAt cert 8 13 = true := by decide +kernel

theorem step8_14 : sAt cert 8 14 = true := by decide +kernel

theorem step8_15 : sAt cert 8 15 = true := by decide +kernel

theorem step8_16 : sAt cert 8 16 = true := by decide +kernel

theorem step8_17 : sAt cert 8 17 = true := by decide +kernel

theorem step8_18 : sAt cert 8 18 = true := by decide +kernel

theorem step8_19 : sAt cert 8 19 = true := by decide +kernel

theorem step8_20 : sAt cert 8 20 = true := by decide +kernel

theorem step8_21 : sAt cert 8 21 = true := by decide +kernel

theorem step8_22 : sAt cert 8 22 = true := by decide +kernel

theorem step8_23 : sAt cert 8 23 = true := by decide +kernel

theorem step8_24 : sAt cert 8 24 = true := by decide +kernel

theorem step8_25 : sAt cert 8 25 = true := by decide +kernel

theorem step8_26 : sAt cert 8 26 = true := by decide +kernel

theorem step8_27 : sAt cert 8 27 = true := by decide +kernel

theorem stepPass8 (i : Nat) (hi : i < stepsLen cert 8) : sAt cert 8 i = true :=
  match i, hi with
  | 0, _ => step8_0
  | 1, _ => step8_1
  | 2, _ => step8_2
  | 3, _ => step8_3
  | 4, _ => step8_4
  | 5, _ => step8_5
  | 6, _ => step8_6
  | 7, _ => step8_7
  | 8, _ => step8_8
  | 9, _ => step8_9
  | 10, _ => step8_10
  | 11, _ => step8_11
  | 12, _ => step8_12
  | 13, _ => step8_13
  | 14, _ => step8_14
  | 15, _ => step8_15
  | 16, _ => step8_16
  | 17, _ => step8_17
  | 18, _ => step8_18
  | 19, _ => step8_19
  | 20, _ => step8_20
  | 21, _ => step8_21
  | 22, _ => step8_22
  | 23, _ => step8_23
  | 24, _ => step8_24
  | 25, _ => step8_25
  | 26, _ => step8_26
  | 27, _ => step8_27
  | m + 28, h => absurd h (by rw [stepLen8]; omega)

theorem rowLen8 : countedLen cert 8 = 57 := by decide +kernel

theorem row8_0 : kAt cert 8 0 = true := by decide +kernel

theorem row8_1 : kAt cert 8 1 = true := by decide +kernel

theorem row8_2 : kAt cert 8 2 = true := by decide +kernel

theorem row8_3 : kAt cert 8 3 = true := by decide +kernel

theorem row8_4 : kAt cert 8 4 = true := by decide +kernel

theorem row8_5 : kAt cert 8 5 = true := by decide +kernel

theorem row8_6 : kAt cert 8 6 = true := by decide +kernel

theorem row8_7 : kAt cert 8 7 = true := by decide +kernel

theorem row8_8 : kAt cert 8 8 = true := by decide +kernel

theorem row8_9 : kAt cert 8 9 = true := by decide +kernel

theorem row8_10 : kAt cert 8 10 = true := by decide +kernel

theorem row8_11 : kAt cert 8 11 = true := by decide +kernel

theorem row8_12 : kAt cert 8 12 = true := by decide +kernel

theorem row8_13 : kAt cert 8 13 = true := by decide +kernel

theorem row8_14 : kAt cert 8 14 = true := by decide +kernel

theorem row8_15 : kAt cert 8 15 = true := by decide +kernel

theorem row8_16 : kAt cert 8 16 = true := by decide +kernel

theorem row8_17 : kAt cert 8 17 = true := by decide +kernel

theorem row8_18 : kAt cert 8 18 = true := by decide +kernel

theorem row8_19 : kAt cert 8 19 = true := by decide +kernel

theorem row8_20 : kAt cert 8 20 = true := by decide +kernel

theorem row8_21 : kAt cert 8 21 = true := by decide +kernel

theorem row8_22 : kAt cert 8 22 = true := by decide +kernel

theorem row8_23 : kAt cert 8 23 = true := by decide +kernel

theorem row8_24 : kAt cert 8 24 = true := by decide +kernel

theorem row8_25 : kAt cert 8 25 = true := by decide +kernel

theorem row8_26 : kAt cert 8 26 = true := by decide +kernel

theorem row8_27 : kAt cert 8 27 = true := by decide +kernel

theorem row8_28 : kAt cert 8 28 = true := by decide +kernel

theorem row8_29 : kAt cert 8 29 = true := by decide +kernel

theorem row8_30 : kAt cert 8 30 = true := by decide +kernel

theorem row8_31 : kAt cert 8 31 = true := by decide +kernel

theorem row8_32 : kAt cert 8 32 = true := by decide +kernel

theorem row8_33 : kAt cert 8 33 = true := by decide +kernel

theorem row8_34 : kAt cert 8 34 = true := by decide +kernel

theorem row8_35 : kAt cert 8 35 = true := by decide +kernel

theorem row8_36 : kAt cert 8 36 = true := by decide +kernel

theorem row8_37 : kAt cert 8 37 = true := by decide +kernel

theorem row8_38 : kAt cert 8 38 = true := by decide +kernel

theorem row8_39 : kAt cert 8 39 = true := by decide +kernel

theorem row8_40 : kAt cert 8 40 = true := by decide +kernel

theorem row8_41 : kAt cert 8 41 = true := by decide +kernel

theorem row8_42 : kAt cert 8 42 = true := by decide +kernel

theorem row8_43 : kAt cert 8 43 = true := by decide +kernel

theorem row8_44 : kAt cert 8 44 = true := by decide +kernel

theorem row8_45 : kAt cert 8 45 = true := by decide +kernel

theorem row8_46 : kAt cert 8 46 = true := by decide +kernel

theorem row8_47 : kAt cert 8 47 = true := by decide +kernel

theorem row8_48 : kAt cert 8 48 = true := by decide +kernel

theorem row8_49 : kAt cert 8 49 = true := by decide +kernel

theorem row8_50 : kAt cert 8 50 = true := by decide +kernel

theorem row8_51 : kAt cert 8 51 = true := by decide +kernel

theorem row8_52 : kAt cert 8 52 = true := by decide +kernel

theorem row8_53 : kAt cert 8 53 = true := by decide +kernel

theorem row8_54 : kAt cert 8 54 = true := by decide +kernel

theorem row8_55 : kAt cert 8 55 = true := by decide +kernel

theorem row8_56 : kAt cert 8 56 = true := by decide +kernel

theorem rowPass8 (i : Nat) (hi : i < countedLen cert 8) : kAt cert 8 i = true :=
  match i, hi with
  | 0, _ => row8_0
  | 1, _ => row8_1
  | 2, _ => row8_2
  | 3, _ => row8_3
  | 4, _ => row8_4
  | 5, _ => row8_5
  | 6, _ => row8_6
  | 7, _ => row8_7
  | 8, _ => row8_8
  | 9, _ => row8_9
  | 10, _ => row8_10
  | 11, _ => row8_11
  | 12, _ => row8_12
  | 13, _ => row8_13
  | 14, _ => row8_14
  | 15, _ => row8_15
  | 16, _ => row8_16
  | 17, _ => row8_17
  | 18, _ => row8_18
  | 19, _ => row8_19
  | 20, _ => row8_20
  | 21, _ => row8_21
  | 22, _ => row8_22
  | 23, _ => row8_23
  | 24, _ => row8_24
  | 25, _ => row8_25
  | 26, _ => row8_26
  | 27, _ => row8_27
  | 28, _ => row8_28
  | 29, _ => row8_29
  | 30, _ => row8_30
  | 31, _ => row8_31
  | 32, _ => row8_32
  | 33, _ => row8_33
  | 34, _ => row8_34
  | 35, _ => row8_35
  | 36, _ => row8_36
  | 37, _ => row8_37
  | 38, _ => row8_38
  | 39, _ => row8_39
  | 40, _ => row8_40
  | 41, _ => row8_41
  | 42, _ => row8_42
  | 43, _ => row8_43
  | 44, _ => row8_44
  | 45, _ => row8_45
  | 46, _ => row8_46
  | 47, _ => row8_47
  | 48, _ => row8_48
  | 49, _ => row8_49
  | 50, _ => row8_50
  | 51, _ => row8_51
  | 52, _ => row8_52
  | 53, _ => row8_53
  | 54, _ => row8_54
  | 55, _ => row8_55
  | 56, _ => row8_56
  | m + 57, h => absurd h (by rw [rowLen8]; omega)

end Extension83
