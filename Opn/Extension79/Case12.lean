/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Extension79.Data
import Opn.Extension79.Case8

@[expose] public section
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option Elab.async false

open T2

namespace Extension79

theorem need12 : nAt cert 12 = true := by decide +kernel

theorem stepLen12 : stepsLen cert 12 = 26 := by decide +kernel

theorem step12_0 : sAt cert 12 0 = true := by decide +kernel

theorem step12_1 : sAt cert 12 1 = true := by decide +kernel

theorem step12_2 : sAt cert 12 2 = true := by decide +kernel

theorem step12_3 : sAt cert 12 3 = true := by decide +kernel

theorem step12_4 : sAt cert 12 4 = true := by decide +kernel

theorem step12_5 : sAt cert 12 5 = true := by decide +kernel

theorem step12_6 : sAt cert 12 6 = true := by decide +kernel

theorem step12_7 : sAt cert 12 7 = true := by decide +kernel

theorem step12_8 : sAt cert 12 8 = true := by decide +kernel

theorem step12_9 : sAt cert 12 9 = true := by decide +kernel

theorem step12_10 : sAt cert 12 10 = true := by decide +kernel

theorem step12_11 : sAt cert 12 11 = true := by decide +kernel

theorem step12_12 : sAt cert 12 12 = true := by decide +kernel

theorem step12_13 : sAt cert 12 13 = true := by decide +kernel

theorem step12_14 : sAt cert 12 14 = true := by decide +kernel

theorem step12_15 : sAt cert 12 15 = true := by decide +kernel

theorem step12_16 : sAt cert 12 16 = true := by decide +kernel

theorem step12_17 : sAt cert 12 17 = true := by decide +kernel

theorem step12_18 : sAt cert 12 18 = true := by decide +kernel

theorem step12_19 : sAt cert 12 19 = true := by decide +kernel

theorem step12_20 : sAt cert 12 20 = true := by decide +kernel

theorem step12_21 : sAt cert 12 21 = true := by decide +kernel

theorem step12_22 : sAt cert 12 22 = true := by decide +kernel

theorem step12_23 : sAt cert 12 23 = true := by decide +kernel

theorem step12_24 : sAt cert 12 24 = true := by decide +kernel

theorem step12_25 : sAt cert 12 25 = true := by decide +kernel

theorem stepPass12 (i : Nat) (hi : i < stepsLen cert 12) : sAt cert 12 i = true :=
  match i, hi with
  | 0, _ => step12_0
  | 1, _ => step12_1
  | 2, _ => step12_2
  | 3, _ => step12_3
  | 4, _ => step12_4
  | 5, _ => step12_5
  | 6, _ => step12_6
  | 7, _ => step12_7
  | 8, _ => step12_8
  | 9, _ => step12_9
  | 10, _ => step12_10
  | 11, _ => step12_11
  | 12, _ => step12_12
  | 13, _ => step12_13
  | 14, _ => step12_14
  | 15, _ => step12_15
  | 16, _ => step12_16
  | 17, _ => step12_17
  | 18, _ => step12_18
  | 19, _ => step12_19
  | 20, _ => step12_20
  | 21, _ => step12_21
  | 22, _ => step12_22
  | 23, _ => step12_23
  | 24, _ => step12_24
  | 25, _ => step12_25
  | m + 26, h => absurd h (by rw [stepLen12]; omega)

theorem rowLen12 : countedLen cert 12 = 56 := by decide +kernel

theorem row12_0 : kAt cert 12 0 = true := by decide +kernel

theorem row12_1 : kAt cert 12 1 = true := by decide +kernel

theorem row12_2 : kAt cert 12 2 = true := by decide +kernel

theorem row12_3 : kAt cert 12 3 = true := by decide +kernel

theorem row12_4 : kAt cert 12 4 = true := by decide +kernel

theorem row12_5 : kAt cert 12 5 = true := by decide +kernel

theorem row12_6 : kAt cert 12 6 = true := by decide +kernel

theorem row12_7 : kAt cert 12 7 = true := by decide +kernel

theorem row12_8 : kAt cert 12 8 = true := by decide +kernel

theorem row12_9 : kAt cert 12 9 = true := by decide +kernel

theorem row12_10 : kAt cert 12 10 = true := by decide +kernel

theorem row12_11 : kAt cert 12 11 = true := by decide +kernel

theorem row12_12 : kAt cert 12 12 = true := by decide +kernel

theorem row12_13 : kAt cert 12 13 = true := by decide +kernel

theorem row12_14 : kAt cert 12 14 = true := by decide +kernel

theorem row12_15 : kAt cert 12 15 = true := by decide +kernel

theorem row12_16 : kAt cert 12 16 = true := by decide +kernel

theorem row12_17 : kAt cert 12 17 = true := by decide +kernel

theorem row12_18 : kAt cert 12 18 = true := by decide +kernel

theorem row12_19 : kAt cert 12 19 = true := by decide +kernel

theorem row12_20 : kAt cert 12 20 = true := by decide +kernel

theorem row12_21 : kAt cert 12 21 = true := by decide +kernel

theorem row12_22 : kAt cert 12 22 = true := by decide +kernel

theorem row12_23 : kAt cert 12 23 = true := by decide +kernel

theorem row12_24 : kAt cert 12 24 = true := by decide +kernel

theorem row12_25 : kAt cert 12 25 = true := by decide +kernel

theorem row12_26 : kAt cert 12 26 = true := by decide +kernel

theorem row12_27 : kAt cert 12 27 = true := by decide +kernel

theorem row12_28 : kAt cert 12 28 = true := by decide +kernel

theorem row12_29 : kAt cert 12 29 = true := by decide +kernel

theorem row12_30 : kAt cert 12 30 = true := by decide +kernel

theorem row12_31 : kAt cert 12 31 = true := by decide +kernel

theorem row12_32 : kAt cert 12 32 = true := by decide +kernel

theorem row12_33 : kAt cert 12 33 = true := by decide +kernel

theorem row12_34 : kAt cert 12 34 = true := by decide +kernel

theorem row12_35 : kAt cert 12 35 = true := by decide +kernel

theorem row12_36 : kAt cert 12 36 = true := by decide +kernel

theorem row12_37 : kAt cert 12 37 = true := by decide +kernel

theorem row12_38 : kAt cert 12 38 = true := by decide +kernel

theorem row12_39 : kAt cert 12 39 = true := by decide +kernel

theorem row12_40 : kAt cert 12 40 = true := by decide +kernel

theorem row12_41 : kAt cert 12 41 = true := by decide +kernel

theorem row12_42 : kAt cert 12 42 = true := by decide +kernel

theorem row12_43 : kAt cert 12 43 = true := by decide +kernel

theorem row12_44 : kAt cert 12 44 = true := by decide +kernel

theorem row12_45 : kAt cert 12 45 = true := by decide +kernel

theorem row12_46 : kAt cert 12 46 = true := by decide +kernel

theorem row12_47 : kAt cert 12 47 = true := by decide +kernel

theorem row12_48 : kAt cert 12 48 = true := by decide +kernel

theorem row12_49 : kAt cert 12 49 = true := by decide +kernel

theorem row12_50 : kAt cert 12 50 = true := by decide +kernel

theorem row12_51 : kAt cert 12 51 = true := by decide +kernel

theorem row12_52 : kAt cert 12 52 = true := by decide +kernel

theorem row12_53 : kAt cert 12 53 = true := by decide +kernel

theorem row12_54 : kAt cert 12 54 = true := by decide +kernel

theorem row12_55 : kAt cert 12 55 = true := by decide +kernel

theorem rowPass12 (i : Nat) (hi : i < countedLen cert 12) : kAt cert 12 i = true :=
  match i, hi with
  | 0, _ => row12_0
  | 1, _ => row12_1
  | 2, _ => row12_2
  | 3, _ => row12_3
  | 4, _ => row12_4
  | 5, _ => row12_5
  | 6, _ => row12_6
  | 7, _ => row12_7
  | 8, _ => row12_8
  | 9, _ => row12_9
  | 10, _ => row12_10
  | 11, _ => row12_11
  | 12, _ => row12_12
  | 13, _ => row12_13
  | 14, _ => row12_14
  | 15, _ => row12_15
  | 16, _ => row12_16
  | 17, _ => row12_17
  | 18, _ => row12_18
  | 19, _ => row12_19
  | 20, _ => row12_20
  | 21, _ => row12_21
  | 22, _ => row12_22
  | 23, _ => row12_23
  | 24, _ => row12_24
  | 25, _ => row12_25
  | 26, _ => row12_26
  | 27, _ => row12_27
  | 28, _ => row12_28
  | 29, _ => row12_29
  | 30, _ => row12_30
  | 31, _ => row12_31
  | 32, _ => row12_32
  | 33, _ => row12_33
  | 34, _ => row12_34
  | 35, _ => row12_35
  | 36, _ => row12_36
  | 37, _ => row12_37
  | 38, _ => row12_38
  | 39, _ => row12_39
  | 40, _ => row12_40
  | 41, _ => row12_41
  | 42, _ => row12_42
  | 43, _ => row12_43
  | 44, _ => row12_44
  | 45, _ => row12_45
  | 46, _ => row12_46
  | 47, _ => row12_47
  | 48, _ => row12_48
  | 49, _ => row12_49
  | 50, _ => row12_50
  | 51, _ => row12_51
  | 52, _ => row12_52
  | 53, _ => row12_53
  | 54, _ => row12_54
  | 55, _ => row12_55
  | m + 56, h => absurd h (by rw [rowLen12]; omega)

end Extension79
