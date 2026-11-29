/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Extension83.Data
import Opn.Extension83.Case7

@[expose] public section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

open T2

namespace Extension83

theorem need11 : nAt cert 11 = true := by decide +kernel

theorem stepLen11 : stepsLen cert 11 = 28 := by decide +kernel

theorem step11_0 : sAt cert 11 0 = true := by decide +kernel

theorem step11_1 : sAt cert 11 1 = true := by decide +kernel

theorem step11_2 : sAt cert 11 2 = true := by decide +kernel

theorem step11_3 : sAt cert 11 3 = true := by decide +kernel

theorem step11_4 : sAt cert 11 4 = true := by decide +kernel

theorem step11_5 : sAt cert 11 5 = true := by decide +kernel

theorem step11_6 : sAt cert 11 6 = true := by decide +kernel

theorem step11_7 : sAt cert 11 7 = true := by decide +kernel

theorem step11_8 : sAt cert 11 8 = true := by decide +kernel

theorem step11_9 : sAt cert 11 9 = true := by decide +kernel

theorem step11_10 : sAt cert 11 10 = true := by decide +kernel

theorem step11_11 : sAt cert 11 11 = true := by decide +kernel

theorem step11_12 : sAt cert 11 12 = true := by decide +kernel

theorem step11_13 : sAt cert 11 13 = true := by decide +kernel

theorem step11_14 : sAt cert 11 14 = true := by decide +kernel

theorem step11_15 : sAt cert 11 15 = true := by decide +kernel

theorem step11_16 : sAt cert 11 16 = true := by decide +kernel

theorem step11_17 : sAt cert 11 17 = true := by decide +kernel

theorem step11_18 : sAt cert 11 18 = true := by decide +kernel

theorem step11_19 : sAt cert 11 19 = true := by decide +kernel

theorem step11_20 : sAt cert 11 20 = true := by decide +kernel

theorem step11_21 : sAt cert 11 21 = true := by decide +kernel

theorem step11_22 : sAt cert 11 22 = true := by decide +kernel

theorem step11_23 : sAt cert 11 23 = true := by decide +kernel

theorem step11_24 : sAt cert 11 24 = true := by decide +kernel

theorem step11_25 : sAt cert 11 25 = true := by decide +kernel

theorem step11_26 : sAt cert 11 26 = true := by decide +kernel

theorem step11_27 : sAt cert 11 27 = true := by decide +kernel

theorem stepPass11 (i : Nat) (hi : i < stepsLen cert 11) : sAt cert 11 i = true :=
  match i, hi with
  | 0, _ => step11_0
  | 1, _ => step11_1
  | 2, _ => step11_2
  | 3, _ => step11_3
  | 4, _ => step11_4
  | 5, _ => step11_5
  | 6, _ => step11_6
  | 7, _ => step11_7
  | 8, _ => step11_8
  | 9, _ => step11_9
  | 10, _ => step11_10
  | 11, _ => step11_11
  | 12, _ => step11_12
  | 13, _ => step11_13
  | 14, _ => step11_14
  | 15, _ => step11_15
  | 16, _ => step11_16
  | 17, _ => step11_17
  | 18, _ => step11_18
  | 19, _ => step11_19
  | 20, _ => step11_20
  | 21, _ => step11_21
  | 22, _ => step11_22
  | 23, _ => step11_23
  | 24, _ => step11_24
  | 25, _ => step11_25
  | 26, _ => step11_26
  | 27, _ => step11_27
  | m + 28, h => absurd h (by rw [stepLen11]; omega)

theorem rowLen11 : countedLen cert 11 = 58 := by decide +kernel

theorem row11_0 : kAt cert 11 0 = true := by decide +kernel

theorem row11_1 : kAt cert 11 1 = true := by decide +kernel

theorem row11_2 : kAt cert 11 2 = true := by decide +kernel

theorem row11_3 : kAt cert 11 3 = true := by decide +kernel

theorem row11_4 : kAt cert 11 4 = true := by decide +kernel

theorem row11_5 : kAt cert 11 5 = true := by decide +kernel

theorem row11_6 : kAt cert 11 6 = true := by decide +kernel

theorem row11_7 : kAt cert 11 7 = true := by decide +kernel

theorem row11_8 : kAt cert 11 8 = true := by decide +kernel

theorem row11_9 : kAt cert 11 9 = true := by decide +kernel

theorem row11_10 : kAt cert 11 10 = true := by decide +kernel

theorem row11_11 : kAt cert 11 11 = true := by decide +kernel

theorem row11_12 : kAt cert 11 12 = true := by decide +kernel

theorem row11_13 : kAt cert 11 13 = true := by decide +kernel

theorem row11_14 : kAt cert 11 14 = true := by decide +kernel

theorem row11_15 : kAt cert 11 15 = true := by decide +kernel

theorem row11_16 : kAt cert 11 16 = true := by decide +kernel

theorem row11_17 : kAt cert 11 17 = true := by decide +kernel

theorem row11_18 : kAt cert 11 18 = true := by decide +kernel

theorem row11_19 : kAt cert 11 19 = true := by decide +kernel

theorem row11_20 : kAt cert 11 20 = true := by decide +kernel

theorem row11_21 : kAt cert 11 21 = true := by decide +kernel

theorem row11_22 : kAt cert 11 22 = true := by decide +kernel

theorem row11_23 : kAt cert 11 23 = true := by decide +kernel

theorem row11_24 : kAt cert 11 24 = true := by decide +kernel

theorem row11_25 : kAt cert 11 25 = true := by decide +kernel

theorem row11_26 : kAt cert 11 26 = true := by decide +kernel

theorem row11_27 : kAt cert 11 27 = true := by decide +kernel

theorem row11_28 : kAt cert 11 28 = true := by decide +kernel

theorem row11_29 : kAt cert 11 29 = true := by decide +kernel

theorem row11_30 : kAt cert 11 30 = true := by decide +kernel

theorem row11_31 : kAt cert 11 31 = true := by decide +kernel

theorem row11_32 : kAt cert 11 32 = true := by decide +kernel

theorem row11_33 : kAt cert 11 33 = true := by decide +kernel

theorem row11_34 : kAt cert 11 34 = true := by decide +kernel

theorem row11_35 : kAt cert 11 35 = true := by decide +kernel

theorem row11_36 : kAt cert 11 36 = true := by decide +kernel

theorem row11_37 : kAt cert 11 37 = true := by decide +kernel

theorem row11_38 : kAt cert 11 38 = true := by decide +kernel

theorem row11_39 : kAt cert 11 39 = true := by decide +kernel

theorem row11_40 : kAt cert 11 40 = true := by decide +kernel

theorem row11_41 : kAt cert 11 41 = true := by decide +kernel

theorem row11_42 : kAt cert 11 42 = true := by decide +kernel

theorem row11_43 : kAt cert 11 43 = true := by decide +kernel

theorem row11_44 : kAt cert 11 44 = true := by decide +kernel

theorem row11_45 : kAt cert 11 45 = true := by decide +kernel

theorem row11_46 : kAt cert 11 46 = true := by decide +kernel

theorem row11_47 : kAt cert 11 47 = true := by decide +kernel

theorem row11_48 : kAt cert 11 48 = true := by decide +kernel

theorem row11_49 : kAt cert 11 49 = true := by decide +kernel

theorem row11_50 : kAt cert 11 50 = true := by decide +kernel

theorem row11_51 : kAt cert 11 51 = true := by decide +kernel

theorem row11_52 : kAt cert 11 52 = true := by decide +kernel

theorem row11_53 : kAt cert 11 53 = true := by decide +kernel

theorem row11_54 : kAt cert 11 54 = true := by decide +kernel

theorem row11_55 : kAt cert 11 55 = true := by decide +kernel

theorem row11_56 : kAt cert 11 56 = true := by decide +kernel

theorem row11_57 : kAt cert 11 57 = true := by decide +kernel

theorem rowPass11 (i : Nat) (hi : i < countedLen cert 11) : kAt cert 11 i = true :=
  match i, hi with
  | 0, _ => row11_0
  | 1, _ => row11_1
  | 2, _ => row11_2
  | 3, _ => row11_3
  | 4, _ => row11_4
  | 5, _ => row11_5
  | 6, _ => row11_6
  | 7, _ => row11_7
  | 8, _ => row11_8
  | 9, _ => row11_9
  | 10, _ => row11_10
  | 11, _ => row11_11
  | 12, _ => row11_12
  | 13, _ => row11_13
  | 14, _ => row11_14
  | 15, _ => row11_15
  | 16, _ => row11_16
  | 17, _ => row11_17
  | 18, _ => row11_18
  | 19, _ => row11_19
  | 20, _ => row11_20
  | 21, _ => row11_21
  | 22, _ => row11_22
  | 23, _ => row11_23
  | 24, _ => row11_24
  | 25, _ => row11_25
  | 26, _ => row11_26
  | 27, _ => row11_27
  | 28, _ => row11_28
  | 29, _ => row11_29
  | 30, _ => row11_30
  | 31, _ => row11_31
  | 32, _ => row11_32
  | 33, _ => row11_33
  | 34, _ => row11_34
  | 35, _ => row11_35
  | 36, _ => row11_36
  | 37, _ => row11_37
  | 38, _ => row11_38
  | 39, _ => row11_39
  | 40, _ => row11_40
  | 41, _ => row11_41
  | 42, _ => row11_42
  | 43, _ => row11_43
  | 44, _ => row11_44
  | 45, _ => row11_45
  | 46, _ => row11_46
  | 47, _ => row11_47
  | 48, _ => row11_48
  | 49, _ => row11_49
  | 50, _ => row11_50
  | 51, _ => row11_51
  | 52, _ => row11_52
  | 53, _ => row11_53
  | 54, _ => row11_54
  | 55, _ => row11_55
  | 56, _ => row11_56
  | 57, _ => row11_57
  | m + 58, h => absurd h (by rw [rowLen11]; omega)

end Extension83
