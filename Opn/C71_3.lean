/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.C71


/-!
The certificate for r = 71 (`certificate table`): the parts of cases 6 to 7.
Written by `local certificate generator`.
-/


@[expose] public section

set_option Elab.async false

open T2

set_option maxHeartbeats 0 in
theorem cert71_sl6 : stepsLen cert71 6 = 25 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_kl6 : countedLen cert71 6 = 51 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_n6 : nAt cert71 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s6_0 : sAt cert71 6 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s6_1 : sAt cert71 6 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s6_2 : sAt cert71 6 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s6_3 : sAt cert71 6 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s6_4 : sAt cert71 6 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s6_5 : sAt cert71 6 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s6_6 : sAt cert71 6 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s6_7 : sAt cert71 6 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s6_8 : sAt cert71 6 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s6_9 : sAt cert71 6 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s6_10 : sAt cert71 6 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s6_11 : sAt cert71 6 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s6_12 : sAt cert71 6 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s6_13 : sAt cert71 6 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s6_14 : sAt cert71 6 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s6_15 : sAt cert71 6 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s6_16 : sAt cert71 6 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s6_17 : sAt cert71 6 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s6_18 : sAt cert71 6 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s6_19 : sAt cert71 6 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s6_20 : sAt cert71 6 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s6_21 : sAt cert71 6 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s6_22 : sAt cert71 6 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s6_23 : sAt cert71 6 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s6_24 : sAt cert71 6 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_0 : kAt cert71 6 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_1 : kAt cert71 6 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_2 : kAt cert71 6 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_3 : kAt cert71 6 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_4 : kAt cert71 6 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_5 : kAt cert71 6 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_6 : kAt cert71 6 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_7 : kAt cert71 6 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_8 : kAt cert71 6 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_9 : kAt cert71 6 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_10 : kAt cert71 6 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_11 : kAt cert71 6 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_12 : kAt cert71 6 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_13 : kAt cert71 6 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_14 : kAt cert71 6 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_15 : kAt cert71 6 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_16 : kAt cert71 6 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_17 : kAt cert71 6 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_18 : kAt cert71 6 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_19 : kAt cert71 6 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_20 : kAt cert71 6 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_21 : kAt cert71 6 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_22 : kAt cert71 6 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_23 : kAt cert71 6 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_24 : kAt cert71 6 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_25 : kAt cert71 6 25 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_26 : kAt cert71 6 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_27 : kAt cert71 6 27 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_28 : kAt cert71 6 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_29 : kAt cert71 6 29 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_30 : kAt cert71 6 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_31 : kAt cert71 6 31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_32 : kAt cert71 6 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_33 : kAt cert71 6 33 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_34 : kAt cert71 6 34 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_35 : kAt cert71 6 35 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_36 : kAt cert71 6 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_37 : kAt cert71 6 37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_38 : kAt cert71 6 38 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_39 : kAt cert71 6 39 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_40 : kAt cert71 6 40 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_41 : kAt cert71 6 41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_42 : kAt cert71 6 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_43 : kAt cert71 6 43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_44 : kAt cert71 6 44 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_45 : kAt cert71 6 45 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_46 : kAt cert71 6 46 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_47 : kAt cert71 6 47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_48 : kAt cert71 6 48 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_49 : kAt cert71 6 49 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k6_50 : kAt cert71 6 50 = true := by decide +kernel
theorem cert71_st6 : ∀ i, i < stepsLen cert71 6 → sAt cert71 6 i = true :=
  fun i hi => match i, hi with
  | 0, _ => cert71_s6_0
  | 1, _ => cert71_s6_1
  | 2, _ => cert71_s6_2
  | 3, _ => cert71_s6_3
  | 4, _ => cert71_s6_4
  | 5, _ => cert71_s6_5
  | 6, _ => cert71_s6_6
  | 7, _ => cert71_s6_7
  | 8, _ => cert71_s6_8
  | 9, _ => cert71_s6_9
  | 10, _ => cert71_s6_10
  | 11, _ => cert71_s6_11
  | 12, _ => cert71_s6_12
  | 13, _ => cert71_s6_13
  | 14, _ => cert71_s6_14
  | 15, _ => cert71_s6_15
  | 16, _ => cert71_s6_16
  | 17, _ => cert71_s6_17
  | 18, _ => cert71_s6_18
  | 19, _ => cert71_s6_19
  | 20, _ => cert71_s6_20
  | 21, _ => cert71_s6_21
  | 22, _ => cert71_s6_22
  | 23, _ => cert71_s6_23
  | 24, _ => cert71_s6_24
  | m + 25, h => absurd h (by rw [cert71_sl6]; omega)
theorem cert71_kt6 : ∀ i, i < countedLen cert71 6 → kAt cert71 6 i = true :=
  fun i hi => match i, hi with
  | 0, _ => cert71_k6_0
  | 1, _ => cert71_k6_1
  | 2, _ => cert71_k6_2
  | 3, _ => cert71_k6_3
  | 4, _ => cert71_k6_4
  | 5, _ => cert71_k6_5
  | 6, _ => cert71_k6_6
  | 7, _ => cert71_k6_7
  | 8, _ => cert71_k6_8
  | 9, _ => cert71_k6_9
  | 10, _ => cert71_k6_10
  | 11, _ => cert71_k6_11
  | 12, _ => cert71_k6_12
  | 13, _ => cert71_k6_13
  | 14, _ => cert71_k6_14
  | 15, _ => cert71_k6_15
  | 16, _ => cert71_k6_16
  | 17, _ => cert71_k6_17
  | 18, _ => cert71_k6_18
  | 19, _ => cert71_k6_19
  | 20, _ => cert71_k6_20
  | 21, _ => cert71_k6_21
  | 22, _ => cert71_k6_22
  | 23, _ => cert71_k6_23
  | 24, _ => cert71_k6_24
  | 25, _ => cert71_k6_25
  | 26, _ => cert71_k6_26
  | 27, _ => cert71_k6_27
  | 28, _ => cert71_k6_28
  | 29, _ => cert71_k6_29
  | 30, _ => cert71_k6_30
  | 31, _ => cert71_k6_31
  | 32, _ => cert71_k6_32
  | 33, _ => cert71_k6_33
  | 34, _ => cert71_k6_34
  | 35, _ => cert71_k6_35
  | 36, _ => cert71_k6_36
  | 37, _ => cert71_k6_37
  | 38, _ => cert71_k6_38
  | 39, _ => cert71_k6_39
  | 40, _ => cert71_k6_40
  | 41, _ => cert71_k6_41
  | 42, _ => cert71_k6_42
  | 43, _ => cert71_k6_43
  | 44, _ => cert71_k6_44
  | 45, _ => cert71_k6_45
  | 46, _ => cert71_k6_46
  | 47, _ => cert71_k6_47
  | 48, _ => cert71_k6_48
  | 49, _ => cert71_k6_49
  | 50, _ => cert71_k6_50
  | m + 51, h => absurd h (by rw [cert71_kl6]; omega)
set_option maxHeartbeats 0 in
theorem cert71_sl7 : stepsLen cert71 7 = 24 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_kl7 : countedLen cert71 7 = 52 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_n7 : nAt cert71 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s7_0 : sAt cert71 7 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s7_1 : sAt cert71 7 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s7_2 : sAt cert71 7 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s7_3 : sAt cert71 7 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s7_4 : sAt cert71 7 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s7_5 : sAt cert71 7 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s7_6 : sAt cert71 7 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s7_7 : sAt cert71 7 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s7_8 : sAt cert71 7 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s7_9 : sAt cert71 7 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s7_10 : sAt cert71 7 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s7_11 : sAt cert71 7 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s7_12 : sAt cert71 7 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s7_13 : sAt cert71 7 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s7_14 : sAt cert71 7 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s7_15 : sAt cert71 7 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s7_16 : sAt cert71 7 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s7_17 : sAt cert71 7 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s7_18 : sAt cert71 7 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s7_19 : sAt cert71 7 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s7_20 : sAt cert71 7 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s7_21 : sAt cert71 7 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s7_22 : sAt cert71 7 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s7_23 : sAt cert71 7 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_0 : kAt cert71 7 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_1 : kAt cert71 7 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_2 : kAt cert71 7 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_3 : kAt cert71 7 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_4 : kAt cert71 7 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_5 : kAt cert71 7 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_6 : kAt cert71 7 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_7 : kAt cert71 7 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_8 : kAt cert71 7 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_9 : kAt cert71 7 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_10 : kAt cert71 7 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_11 : kAt cert71 7 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_12 : kAt cert71 7 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_13 : kAt cert71 7 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_14 : kAt cert71 7 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_15 : kAt cert71 7 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_16 : kAt cert71 7 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_17 : kAt cert71 7 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_18 : kAt cert71 7 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_19 : kAt cert71 7 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_20 : kAt cert71 7 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_21 : kAt cert71 7 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_22 : kAt cert71 7 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_23 : kAt cert71 7 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_24 : kAt cert71 7 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_25 : kAt cert71 7 25 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_26 : kAt cert71 7 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_27 : kAt cert71 7 27 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_28 : kAt cert71 7 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_29 : kAt cert71 7 29 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_30 : kAt cert71 7 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_31 : kAt cert71 7 31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_32 : kAt cert71 7 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_33 : kAt cert71 7 33 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_34 : kAt cert71 7 34 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_35 : kAt cert71 7 35 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_36 : kAt cert71 7 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_37 : kAt cert71 7 37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_38 : kAt cert71 7 38 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_39 : kAt cert71 7 39 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_40 : kAt cert71 7 40 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_41 : kAt cert71 7 41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_42 : kAt cert71 7 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_43 : kAt cert71 7 43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_44 : kAt cert71 7 44 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_45 : kAt cert71 7 45 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_46 : kAt cert71 7 46 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_47 : kAt cert71 7 47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_48 : kAt cert71 7 48 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_49 : kAt cert71 7 49 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_50 : kAt cert71 7 50 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k7_51 : kAt cert71 7 51 = true := by decide +kernel
theorem cert71_st7 : ∀ i, i < stepsLen cert71 7 → sAt cert71 7 i = true :=
  fun i hi => match i, hi with
  | 0, _ => cert71_s7_0
  | 1, _ => cert71_s7_1
  | 2, _ => cert71_s7_2
  | 3, _ => cert71_s7_3
  | 4, _ => cert71_s7_4
  | 5, _ => cert71_s7_5
  | 6, _ => cert71_s7_6
  | 7, _ => cert71_s7_7
  | 8, _ => cert71_s7_8
  | 9, _ => cert71_s7_9
  | 10, _ => cert71_s7_10
  | 11, _ => cert71_s7_11
  | 12, _ => cert71_s7_12
  | 13, _ => cert71_s7_13
  | 14, _ => cert71_s7_14
  | 15, _ => cert71_s7_15
  | 16, _ => cert71_s7_16
  | 17, _ => cert71_s7_17
  | 18, _ => cert71_s7_18
  | 19, _ => cert71_s7_19
  | 20, _ => cert71_s7_20
  | 21, _ => cert71_s7_21
  | 22, _ => cert71_s7_22
  | 23, _ => cert71_s7_23
  | m + 24, h => absurd h (by rw [cert71_sl7]; omega)
theorem cert71_kt7 : ∀ i, i < countedLen cert71 7 → kAt cert71 7 i = true :=
  fun i hi => match i, hi with
  | 0, _ => cert71_k7_0
  | 1, _ => cert71_k7_1
  | 2, _ => cert71_k7_2
  | 3, _ => cert71_k7_3
  | 4, _ => cert71_k7_4
  | 5, _ => cert71_k7_5
  | 6, _ => cert71_k7_6
  | 7, _ => cert71_k7_7
  | 8, _ => cert71_k7_8
  | 9, _ => cert71_k7_9
  | 10, _ => cert71_k7_10
  | 11, _ => cert71_k7_11
  | 12, _ => cert71_k7_12
  | 13, _ => cert71_k7_13
  | 14, _ => cert71_k7_14
  | 15, _ => cert71_k7_15
  | 16, _ => cert71_k7_16
  | 17, _ => cert71_k7_17
  | 18, _ => cert71_k7_18
  | 19, _ => cert71_k7_19
  | 20, _ => cert71_k7_20
  | 21, _ => cert71_k7_21
  | 22, _ => cert71_k7_22
  | 23, _ => cert71_k7_23
  | 24, _ => cert71_k7_24
  | 25, _ => cert71_k7_25
  | 26, _ => cert71_k7_26
  | 27, _ => cert71_k7_27
  | 28, _ => cert71_k7_28
  | 29, _ => cert71_k7_29
  | 30, _ => cert71_k7_30
  | 31, _ => cert71_k7_31
  | 32, _ => cert71_k7_32
  | 33, _ => cert71_k7_33
  | 34, _ => cert71_k7_34
  | 35, _ => cert71_k7_35
  | 36, _ => cert71_k7_36
  | 37, _ => cert71_k7_37
  | 38, _ => cert71_k7_38
  | 39, _ => cert71_k7_39
  | 40, _ => cert71_k7_40
  | 41, _ => cert71_k7_41
  | 42, _ => cert71_k7_42
  | 43, _ => cert71_k7_43
  | 44, _ => cert71_k7_44
  | 45, _ => cert71_k7_45
  | 46, _ => cert71_k7_46
  | 47, _ => cert71_k7_47
  | 48, _ => cert71_k7_48
  | 49, _ => cert71_k7_49
  | 50, _ => cert71_k7_50
  | 51, _ => cert71_k7_51
  | m + 52, h => absurd h (by rw [cert71_kl7]; omega)
