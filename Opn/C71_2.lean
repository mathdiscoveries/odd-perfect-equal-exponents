/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.C71


/-!
The certificate for r = 71 (`certificate table`): the parts of cases 4 to 5.
Written by `local certificate generator`.
-/


@[expose] public section

set_option Elab.async false

open T2

set_option maxHeartbeats 0 in
theorem cert71_sl4 : stepsLen cert71 4 = 26 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_kl4 : countedLen cert71 4 = 52 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_n4 : nAt cert71 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s4_0 : sAt cert71 4 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s4_1 : sAt cert71 4 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s4_2 : sAt cert71 4 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s4_3 : sAt cert71 4 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s4_4 : sAt cert71 4 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s4_5 : sAt cert71 4 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s4_6 : sAt cert71 4 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s4_7 : sAt cert71 4 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s4_8 : sAt cert71 4 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s4_9 : sAt cert71 4 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s4_10 : sAt cert71 4 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s4_11 : sAt cert71 4 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s4_12 : sAt cert71 4 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s4_13 : sAt cert71 4 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s4_14 : sAt cert71 4 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s4_15 : sAt cert71 4 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s4_16 : sAt cert71 4 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s4_17 : sAt cert71 4 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s4_18 : sAt cert71 4 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s4_19 : sAt cert71 4 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s4_20 : sAt cert71 4 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s4_21 : sAt cert71 4 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s4_22 : sAt cert71 4 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s4_23 : sAt cert71 4 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s4_24 : sAt cert71 4 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s4_25 : sAt cert71 4 25 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_0 : kAt cert71 4 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_1 : kAt cert71 4 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_2 : kAt cert71 4 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_3 : kAt cert71 4 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_4 : kAt cert71 4 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_5 : kAt cert71 4 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_6 : kAt cert71 4 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_7 : kAt cert71 4 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_8 : kAt cert71 4 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_9 : kAt cert71 4 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_10 : kAt cert71 4 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_11 : kAt cert71 4 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_12 : kAt cert71 4 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_13 : kAt cert71 4 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_14 : kAt cert71 4 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_15 : kAt cert71 4 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_16 : kAt cert71 4 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_17 : kAt cert71 4 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_18 : kAt cert71 4 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_19 : kAt cert71 4 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_20 : kAt cert71 4 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_21 : kAt cert71 4 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_22 : kAt cert71 4 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_23 : kAt cert71 4 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_24 : kAt cert71 4 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_25 : kAt cert71 4 25 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_26 : kAt cert71 4 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_27 : kAt cert71 4 27 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_28 : kAt cert71 4 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_29 : kAt cert71 4 29 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_30 : kAt cert71 4 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_31 : kAt cert71 4 31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_32 : kAt cert71 4 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_33 : kAt cert71 4 33 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_34 : kAt cert71 4 34 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_35 : kAt cert71 4 35 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_36 : kAt cert71 4 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_37 : kAt cert71 4 37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_38 : kAt cert71 4 38 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_39 : kAt cert71 4 39 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_40 : kAt cert71 4 40 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_41 : kAt cert71 4 41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_42 : kAt cert71 4 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_43 : kAt cert71 4 43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_44 : kAt cert71 4 44 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_45 : kAt cert71 4 45 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_46 : kAt cert71 4 46 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_47 : kAt cert71 4 47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_48 : kAt cert71 4 48 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_49 : kAt cert71 4 49 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_50 : kAt cert71 4 50 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k4_51 : kAt cert71 4 51 = true := by decide +kernel
theorem cert71_st4 : ∀ i, i < stepsLen cert71 4 → sAt cert71 4 i = true :=
  fun i hi => match i, hi with
  | 0, _ => cert71_s4_0
  | 1, _ => cert71_s4_1
  | 2, _ => cert71_s4_2
  | 3, _ => cert71_s4_3
  | 4, _ => cert71_s4_4
  | 5, _ => cert71_s4_5
  | 6, _ => cert71_s4_6
  | 7, _ => cert71_s4_7
  | 8, _ => cert71_s4_8
  | 9, _ => cert71_s4_9
  | 10, _ => cert71_s4_10
  | 11, _ => cert71_s4_11
  | 12, _ => cert71_s4_12
  | 13, _ => cert71_s4_13
  | 14, _ => cert71_s4_14
  | 15, _ => cert71_s4_15
  | 16, _ => cert71_s4_16
  | 17, _ => cert71_s4_17
  | 18, _ => cert71_s4_18
  | 19, _ => cert71_s4_19
  | 20, _ => cert71_s4_20
  | 21, _ => cert71_s4_21
  | 22, _ => cert71_s4_22
  | 23, _ => cert71_s4_23
  | 24, _ => cert71_s4_24
  | 25, _ => cert71_s4_25
  | m + 26, h => absurd h (by rw [cert71_sl4]; omega)
theorem cert71_kt4 : ∀ i, i < countedLen cert71 4 → kAt cert71 4 i = true :=
  fun i hi => match i, hi with
  | 0, _ => cert71_k4_0
  | 1, _ => cert71_k4_1
  | 2, _ => cert71_k4_2
  | 3, _ => cert71_k4_3
  | 4, _ => cert71_k4_4
  | 5, _ => cert71_k4_5
  | 6, _ => cert71_k4_6
  | 7, _ => cert71_k4_7
  | 8, _ => cert71_k4_8
  | 9, _ => cert71_k4_9
  | 10, _ => cert71_k4_10
  | 11, _ => cert71_k4_11
  | 12, _ => cert71_k4_12
  | 13, _ => cert71_k4_13
  | 14, _ => cert71_k4_14
  | 15, _ => cert71_k4_15
  | 16, _ => cert71_k4_16
  | 17, _ => cert71_k4_17
  | 18, _ => cert71_k4_18
  | 19, _ => cert71_k4_19
  | 20, _ => cert71_k4_20
  | 21, _ => cert71_k4_21
  | 22, _ => cert71_k4_22
  | 23, _ => cert71_k4_23
  | 24, _ => cert71_k4_24
  | 25, _ => cert71_k4_25
  | 26, _ => cert71_k4_26
  | 27, _ => cert71_k4_27
  | 28, _ => cert71_k4_28
  | 29, _ => cert71_k4_29
  | 30, _ => cert71_k4_30
  | 31, _ => cert71_k4_31
  | 32, _ => cert71_k4_32
  | 33, _ => cert71_k4_33
  | 34, _ => cert71_k4_34
  | 35, _ => cert71_k4_35
  | 36, _ => cert71_k4_36
  | 37, _ => cert71_k4_37
  | 38, _ => cert71_k4_38
  | 39, _ => cert71_k4_39
  | 40, _ => cert71_k4_40
  | 41, _ => cert71_k4_41
  | 42, _ => cert71_k4_42
  | 43, _ => cert71_k4_43
  | 44, _ => cert71_k4_44
  | 45, _ => cert71_k4_45
  | 46, _ => cert71_k4_46
  | 47, _ => cert71_k4_47
  | 48, _ => cert71_k4_48
  | 49, _ => cert71_k4_49
  | 50, _ => cert71_k4_50
  | 51, _ => cert71_k4_51
  | m + 52, h => absurd h (by rw [cert71_kl4]; omega)
set_option maxHeartbeats 0 in
theorem cert71_sl5 : stepsLen cert71 5 = 25 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_kl5 : countedLen cert71 5 = 51 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_n5 : nAt cert71 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s5_0 : sAt cert71 5 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s5_1 : sAt cert71 5 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s5_2 : sAt cert71 5 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s5_3 : sAt cert71 5 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s5_4 : sAt cert71 5 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s5_5 : sAt cert71 5 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s5_6 : sAt cert71 5 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s5_7 : sAt cert71 5 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s5_8 : sAt cert71 5 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s5_9 : sAt cert71 5 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s5_10 : sAt cert71 5 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s5_11 : sAt cert71 5 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s5_12 : sAt cert71 5 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s5_13 : sAt cert71 5 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s5_14 : sAt cert71 5 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s5_15 : sAt cert71 5 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s5_16 : sAt cert71 5 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s5_17 : sAt cert71 5 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s5_18 : sAt cert71 5 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s5_19 : sAt cert71 5 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s5_20 : sAt cert71 5 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s5_21 : sAt cert71 5 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s5_22 : sAt cert71 5 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s5_23 : sAt cert71 5 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s5_24 : sAt cert71 5 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_0 : kAt cert71 5 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_1 : kAt cert71 5 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_2 : kAt cert71 5 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_3 : kAt cert71 5 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_4 : kAt cert71 5 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_5 : kAt cert71 5 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_6 : kAt cert71 5 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_7 : kAt cert71 5 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_8 : kAt cert71 5 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_9 : kAt cert71 5 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_10 : kAt cert71 5 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_11 : kAt cert71 5 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_12 : kAt cert71 5 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_13 : kAt cert71 5 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_14 : kAt cert71 5 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_15 : kAt cert71 5 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_16 : kAt cert71 5 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_17 : kAt cert71 5 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_18 : kAt cert71 5 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_19 : kAt cert71 5 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_20 : kAt cert71 5 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_21 : kAt cert71 5 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_22 : kAt cert71 5 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_23 : kAt cert71 5 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_24 : kAt cert71 5 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_25 : kAt cert71 5 25 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_26 : kAt cert71 5 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_27 : kAt cert71 5 27 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_28 : kAt cert71 5 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_29 : kAt cert71 5 29 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_30 : kAt cert71 5 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_31 : kAt cert71 5 31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_32 : kAt cert71 5 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_33 : kAt cert71 5 33 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_34 : kAt cert71 5 34 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_35 : kAt cert71 5 35 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_36 : kAt cert71 5 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_37 : kAt cert71 5 37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_38 : kAt cert71 5 38 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_39 : kAt cert71 5 39 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_40 : kAt cert71 5 40 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_41 : kAt cert71 5 41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_42 : kAt cert71 5 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_43 : kAt cert71 5 43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_44 : kAt cert71 5 44 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_45 : kAt cert71 5 45 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_46 : kAt cert71 5 46 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_47 : kAt cert71 5 47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_48 : kAt cert71 5 48 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_49 : kAt cert71 5 49 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k5_50 : kAt cert71 5 50 = true := by decide +kernel
theorem cert71_st5 : ∀ i, i < stepsLen cert71 5 → sAt cert71 5 i = true :=
  fun i hi => match i, hi with
  | 0, _ => cert71_s5_0
  | 1, _ => cert71_s5_1
  | 2, _ => cert71_s5_2
  | 3, _ => cert71_s5_3
  | 4, _ => cert71_s5_4
  | 5, _ => cert71_s5_5
  | 6, _ => cert71_s5_6
  | 7, _ => cert71_s5_7
  | 8, _ => cert71_s5_8
  | 9, _ => cert71_s5_9
  | 10, _ => cert71_s5_10
  | 11, _ => cert71_s5_11
  | 12, _ => cert71_s5_12
  | 13, _ => cert71_s5_13
  | 14, _ => cert71_s5_14
  | 15, _ => cert71_s5_15
  | 16, _ => cert71_s5_16
  | 17, _ => cert71_s5_17
  | 18, _ => cert71_s5_18
  | 19, _ => cert71_s5_19
  | 20, _ => cert71_s5_20
  | 21, _ => cert71_s5_21
  | 22, _ => cert71_s5_22
  | 23, _ => cert71_s5_23
  | 24, _ => cert71_s5_24
  | m + 25, h => absurd h (by rw [cert71_sl5]; omega)
theorem cert71_kt5 : ∀ i, i < countedLen cert71 5 → kAt cert71 5 i = true :=
  fun i hi => match i, hi with
  | 0, _ => cert71_k5_0
  | 1, _ => cert71_k5_1
  | 2, _ => cert71_k5_2
  | 3, _ => cert71_k5_3
  | 4, _ => cert71_k5_4
  | 5, _ => cert71_k5_5
  | 6, _ => cert71_k5_6
  | 7, _ => cert71_k5_7
  | 8, _ => cert71_k5_8
  | 9, _ => cert71_k5_9
  | 10, _ => cert71_k5_10
  | 11, _ => cert71_k5_11
  | 12, _ => cert71_k5_12
  | 13, _ => cert71_k5_13
  | 14, _ => cert71_k5_14
  | 15, _ => cert71_k5_15
  | 16, _ => cert71_k5_16
  | 17, _ => cert71_k5_17
  | 18, _ => cert71_k5_18
  | 19, _ => cert71_k5_19
  | 20, _ => cert71_k5_20
  | 21, _ => cert71_k5_21
  | 22, _ => cert71_k5_22
  | 23, _ => cert71_k5_23
  | 24, _ => cert71_k5_24
  | 25, _ => cert71_k5_25
  | 26, _ => cert71_k5_26
  | 27, _ => cert71_k5_27
  | 28, _ => cert71_k5_28
  | 29, _ => cert71_k5_29
  | 30, _ => cert71_k5_30
  | 31, _ => cert71_k5_31
  | 32, _ => cert71_k5_32
  | 33, _ => cert71_k5_33
  | 34, _ => cert71_k5_34
  | 35, _ => cert71_k5_35
  | 36, _ => cert71_k5_36
  | 37, _ => cert71_k5_37
  | 38, _ => cert71_k5_38
  | 39, _ => cert71_k5_39
  | 40, _ => cert71_k5_40
  | 41, _ => cert71_k5_41
  | 42, _ => cert71_k5_42
  | 43, _ => cert71_k5_43
  | 44, _ => cert71_k5_44
  | 45, _ => cert71_k5_45
  | 46, _ => cert71_k5_46
  | 47, _ => cert71_k5_47
  | 48, _ => cert71_k5_48
  | 49, _ => cert71_k5_49
  | 50, _ => cert71_k5_50
  | m + 51, h => absurd h (by rw [cert71_kl5]; omega)
