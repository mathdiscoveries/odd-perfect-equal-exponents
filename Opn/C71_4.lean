/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.C71


/-!
The certificate for r = 71 (`certificate table`): the parts of cases 8 to 9.
Written by `local certificate generator`.
-/


@[expose] public section

set_option Elab.async false

open T2

set_option maxHeartbeats 0 in
theorem cert71_sl8 : stepsLen cert71 8 = 23 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_kl8 : countedLen cert71 8 = 51 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_n8 : nAt cert71 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s8_0 : sAt cert71 8 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s8_1 : sAt cert71 8 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s8_2 : sAt cert71 8 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s8_3 : sAt cert71 8 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s8_4 : sAt cert71 8 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s8_5 : sAt cert71 8 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s8_6 : sAt cert71 8 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s8_7 : sAt cert71 8 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s8_8 : sAt cert71 8 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s8_9 : sAt cert71 8 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s8_10 : sAt cert71 8 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s8_11 : sAt cert71 8 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s8_12 : sAt cert71 8 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s8_13 : sAt cert71 8 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s8_14 : sAt cert71 8 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s8_15 : sAt cert71 8 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s8_16 : sAt cert71 8 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s8_17 : sAt cert71 8 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s8_18 : sAt cert71 8 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s8_19 : sAt cert71 8 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s8_20 : sAt cert71 8 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s8_21 : sAt cert71 8 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s8_22 : sAt cert71 8 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_0 : kAt cert71 8 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_1 : kAt cert71 8 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_2 : kAt cert71 8 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_3 : kAt cert71 8 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_4 : kAt cert71 8 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_5 : kAt cert71 8 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_6 : kAt cert71 8 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_7 : kAt cert71 8 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_8 : kAt cert71 8 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_9 : kAt cert71 8 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_10 : kAt cert71 8 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_11 : kAt cert71 8 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_12 : kAt cert71 8 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_13 : kAt cert71 8 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_14 : kAt cert71 8 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_15 : kAt cert71 8 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_16 : kAt cert71 8 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_17 : kAt cert71 8 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_18 : kAt cert71 8 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_19 : kAt cert71 8 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_20 : kAt cert71 8 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_21 : kAt cert71 8 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_22 : kAt cert71 8 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_23 : kAt cert71 8 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_24 : kAt cert71 8 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_25 : kAt cert71 8 25 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_26 : kAt cert71 8 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_27 : kAt cert71 8 27 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_28 : kAt cert71 8 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_29 : kAt cert71 8 29 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_30 : kAt cert71 8 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_31 : kAt cert71 8 31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_32 : kAt cert71 8 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_33 : kAt cert71 8 33 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_34 : kAt cert71 8 34 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_35 : kAt cert71 8 35 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_36 : kAt cert71 8 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_37 : kAt cert71 8 37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_38 : kAt cert71 8 38 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_39 : kAt cert71 8 39 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_40 : kAt cert71 8 40 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_41 : kAt cert71 8 41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_42 : kAt cert71 8 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_43 : kAt cert71 8 43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_44 : kAt cert71 8 44 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_45 : kAt cert71 8 45 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_46 : kAt cert71 8 46 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_47 : kAt cert71 8 47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_48 : kAt cert71 8 48 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_49 : kAt cert71 8 49 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k8_50 : kAt cert71 8 50 = true := by decide +kernel
theorem cert71_st8 : ∀ i, i < stepsLen cert71 8 → sAt cert71 8 i = true :=
  fun i hi => match i, hi with
  | 0, _ => cert71_s8_0
  | 1, _ => cert71_s8_1
  | 2, _ => cert71_s8_2
  | 3, _ => cert71_s8_3
  | 4, _ => cert71_s8_4
  | 5, _ => cert71_s8_5
  | 6, _ => cert71_s8_6
  | 7, _ => cert71_s8_7
  | 8, _ => cert71_s8_8
  | 9, _ => cert71_s8_9
  | 10, _ => cert71_s8_10
  | 11, _ => cert71_s8_11
  | 12, _ => cert71_s8_12
  | 13, _ => cert71_s8_13
  | 14, _ => cert71_s8_14
  | 15, _ => cert71_s8_15
  | 16, _ => cert71_s8_16
  | 17, _ => cert71_s8_17
  | 18, _ => cert71_s8_18
  | 19, _ => cert71_s8_19
  | 20, _ => cert71_s8_20
  | 21, _ => cert71_s8_21
  | 22, _ => cert71_s8_22
  | m + 23, h => absurd h (by rw [cert71_sl8]; omega)
theorem cert71_kt8 : ∀ i, i < countedLen cert71 8 → kAt cert71 8 i = true :=
  fun i hi => match i, hi with
  | 0, _ => cert71_k8_0
  | 1, _ => cert71_k8_1
  | 2, _ => cert71_k8_2
  | 3, _ => cert71_k8_3
  | 4, _ => cert71_k8_4
  | 5, _ => cert71_k8_5
  | 6, _ => cert71_k8_6
  | 7, _ => cert71_k8_7
  | 8, _ => cert71_k8_8
  | 9, _ => cert71_k8_9
  | 10, _ => cert71_k8_10
  | 11, _ => cert71_k8_11
  | 12, _ => cert71_k8_12
  | 13, _ => cert71_k8_13
  | 14, _ => cert71_k8_14
  | 15, _ => cert71_k8_15
  | 16, _ => cert71_k8_16
  | 17, _ => cert71_k8_17
  | 18, _ => cert71_k8_18
  | 19, _ => cert71_k8_19
  | 20, _ => cert71_k8_20
  | 21, _ => cert71_k8_21
  | 22, _ => cert71_k8_22
  | 23, _ => cert71_k8_23
  | 24, _ => cert71_k8_24
  | 25, _ => cert71_k8_25
  | 26, _ => cert71_k8_26
  | 27, _ => cert71_k8_27
  | 28, _ => cert71_k8_28
  | 29, _ => cert71_k8_29
  | 30, _ => cert71_k8_30
  | 31, _ => cert71_k8_31
  | 32, _ => cert71_k8_32
  | 33, _ => cert71_k8_33
  | 34, _ => cert71_k8_34
  | 35, _ => cert71_k8_35
  | 36, _ => cert71_k8_36
  | 37, _ => cert71_k8_37
  | 38, _ => cert71_k8_38
  | 39, _ => cert71_k8_39
  | 40, _ => cert71_k8_40
  | 41, _ => cert71_k8_41
  | 42, _ => cert71_k8_42
  | 43, _ => cert71_k8_43
  | 44, _ => cert71_k8_44
  | 45, _ => cert71_k8_45
  | 46, _ => cert71_k8_46
  | 47, _ => cert71_k8_47
  | 48, _ => cert71_k8_48
  | 49, _ => cert71_k8_49
  | 50, _ => cert71_k8_50
  | m + 51, h => absurd h (by rw [cert71_kl8]; omega)
set_option maxHeartbeats 0 in
theorem cert71_sl9 : stepsLen cert71 9 = 23 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_kl9 : countedLen cert71 9 = 50 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_n9 : nAt cert71 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s9_0 : sAt cert71 9 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s9_1 : sAt cert71 9 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s9_2 : sAt cert71 9 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s9_3 : sAt cert71 9 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s9_4 : sAt cert71 9 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s9_5 : sAt cert71 9 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s9_6 : sAt cert71 9 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s9_7 : sAt cert71 9 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s9_8 : sAt cert71 9 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s9_9 : sAt cert71 9 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s9_10 : sAt cert71 9 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s9_11 : sAt cert71 9 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s9_12 : sAt cert71 9 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s9_13 : sAt cert71 9 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s9_14 : sAt cert71 9 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s9_15 : sAt cert71 9 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s9_16 : sAt cert71 9 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s9_17 : sAt cert71 9 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s9_18 : sAt cert71 9 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s9_19 : sAt cert71 9 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s9_20 : sAt cert71 9 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s9_21 : sAt cert71 9 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s9_22 : sAt cert71 9 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_0 : kAt cert71 9 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_1 : kAt cert71 9 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_2 : kAt cert71 9 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_3 : kAt cert71 9 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_4 : kAt cert71 9 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_5 : kAt cert71 9 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_6 : kAt cert71 9 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_7 : kAt cert71 9 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_8 : kAt cert71 9 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_9 : kAt cert71 9 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_10 : kAt cert71 9 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_11 : kAt cert71 9 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_12 : kAt cert71 9 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_13 : kAt cert71 9 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_14 : kAt cert71 9 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_15 : kAt cert71 9 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_16 : kAt cert71 9 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_17 : kAt cert71 9 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_18 : kAt cert71 9 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_19 : kAt cert71 9 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_20 : kAt cert71 9 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_21 : kAt cert71 9 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_22 : kAt cert71 9 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_23 : kAt cert71 9 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_24 : kAt cert71 9 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_25 : kAt cert71 9 25 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_26 : kAt cert71 9 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_27 : kAt cert71 9 27 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_28 : kAt cert71 9 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_29 : kAt cert71 9 29 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_30 : kAt cert71 9 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_31 : kAt cert71 9 31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_32 : kAt cert71 9 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_33 : kAt cert71 9 33 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_34 : kAt cert71 9 34 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_35 : kAt cert71 9 35 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_36 : kAt cert71 9 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_37 : kAt cert71 9 37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_38 : kAt cert71 9 38 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_39 : kAt cert71 9 39 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_40 : kAt cert71 9 40 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_41 : kAt cert71 9 41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_42 : kAt cert71 9 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_43 : kAt cert71 9 43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_44 : kAt cert71 9 44 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_45 : kAt cert71 9 45 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_46 : kAt cert71 9 46 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_47 : kAt cert71 9 47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_48 : kAt cert71 9 48 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k9_49 : kAt cert71 9 49 = true := by decide +kernel
theorem cert71_st9 : ∀ i, i < stepsLen cert71 9 → sAt cert71 9 i = true :=
  fun i hi => match i, hi with
  | 0, _ => cert71_s9_0
  | 1, _ => cert71_s9_1
  | 2, _ => cert71_s9_2
  | 3, _ => cert71_s9_3
  | 4, _ => cert71_s9_4
  | 5, _ => cert71_s9_5
  | 6, _ => cert71_s9_6
  | 7, _ => cert71_s9_7
  | 8, _ => cert71_s9_8
  | 9, _ => cert71_s9_9
  | 10, _ => cert71_s9_10
  | 11, _ => cert71_s9_11
  | 12, _ => cert71_s9_12
  | 13, _ => cert71_s9_13
  | 14, _ => cert71_s9_14
  | 15, _ => cert71_s9_15
  | 16, _ => cert71_s9_16
  | 17, _ => cert71_s9_17
  | 18, _ => cert71_s9_18
  | 19, _ => cert71_s9_19
  | 20, _ => cert71_s9_20
  | 21, _ => cert71_s9_21
  | 22, _ => cert71_s9_22
  | m + 23, h => absurd h (by rw [cert71_sl9]; omega)
theorem cert71_kt9 : ∀ i, i < countedLen cert71 9 → kAt cert71 9 i = true :=
  fun i hi => match i, hi with
  | 0, _ => cert71_k9_0
  | 1, _ => cert71_k9_1
  | 2, _ => cert71_k9_2
  | 3, _ => cert71_k9_3
  | 4, _ => cert71_k9_4
  | 5, _ => cert71_k9_5
  | 6, _ => cert71_k9_6
  | 7, _ => cert71_k9_7
  | 8, _ => cert71_k9_8
  | 9, _ => cert71_k9_9
  | 10, _ => cert71_k9_10
  | 11, _ => cert71_k9_11
  | 12, _ => cert71_k9_12
  | 13, _ => cert71_k9_13
  | 14, _ => cert71_k9_14
  | 15, _ => cert71_k9_15
  | 16, _ => cert71_k9_16
  | 17, _ => cert71_k9_17
  | 18, _ => cert71_k9_18
  | 19, _ => cert71_k9_19
  | 20, _ => cert71_k9_20
  | 21, _ => cert71_k9_21
  | 22, _ => cert71_k9_22
  | 23, _ => cert71_k9_23
  | 24, _ => cert71_k9_24
  | 25, _ => cert71_k9_25
  | 26, _ => cert71_k9_26
  | 27, _ => cert71_k9_27
  | 28, _ => cert71_k9_28
  | 29, _ => cert71_k9_29
  | 30, _ => cert71_k9_30
  | 31, _ => cert71_k9_31
  | 32, _ => cert71_k9_32
  | 33, _ => cert71_k9_33
  | 34, _ => cert71_k9_34
  | 35, _ => cert71_k9_35
  | 36, _ => cert71_k9_36
  | 37, _ => cert71_k9_37
  | 38, _ => cert71_k9_38
  | 39, _ => cert71_k9_39
  | 40, _ => cert71_k9_40
  | 41, _ => cert71_k9_41
  | 42, _ => cert71_k9_42
  | 43, _ => cert71_k9_43
  | 44, _ => cert71_k9_44
  | 45, _ => cert71_k9_45
  | 46, _ => cert71_k9_46
  | 47, _ => cert71_k9_47
  | 48, _ => cert71_k9_48
  | 49, _ => cert71_k9_49
  | m + 50, h => absurd h (by rw [cert71_kl9]; omega)
