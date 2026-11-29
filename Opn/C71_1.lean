/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.C71


/-!
The certificate for r = 71 (`certificate table`): the parts of cases 2 to 3.
Written by `local certificate generator`.
-/


@[expose] public section

set_option Elab.async false

open T2

set_option maxHeartbeats 0 in
theorem cert71_sl2 : stepsLen cert71 2 = 27 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_kl2 : countedLen cert71 2 = 50 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_n2 : nAt cert71 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s2_0 : sAt cert71 2 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s2_1 : sAt cert71 2 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s2_2 : sAt cert71 2 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s2_3 : sAt cert71 2 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s2_4 : sAt cert71 2 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s2_5 : sAt cert71 2 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s2_6 : sAt cert71 2 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s2_7 : sAt cert71 2 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s2_8 : sAt cert71 2 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s2_9 : sAt cert71 2 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s2_10 : sAt cert71 2 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s2_11 : sAt cert71 2 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s2_12 : sAt cert71 2 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s2_13 : sAt cert71 2 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s2_14 : sAt cert71 2 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s2_15 : sAt cert71 2 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s2_16 : sAt cert71 2 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s2_17 : sAt cert71 2 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s2_18 : sAt cert71 2 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s2_19 : sAt cert71 2 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s2_20 : sAt cert71 2 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s2_21 : sAt cert71 2 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s2_22 : sAt cert71 2 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s2_23 : sAt cert71 2 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s2_24 : sAt cert71 2 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s2_25 : sAt cert71 2 25 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s2_26 : sAt cert71 2 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_0 : kAt cert71 2 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_1 : kAt cert71 2 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_2 : kAt cert71 2 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_3 : kAt cert71 2 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_4 : kAt cert71 2 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_5 : kAt cert71 2 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_6 : kAt cert71 2 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_7 : kAt cert71 2 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_8 : kAt cert71 2 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_9 : kAt cert71 2 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_10 : kAt cert71 2 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_11 : kAt cert71 2 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_12 : kAt cert71 2 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_13 : kAt cert71 2 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_14 : kAt cert71 2 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_15 : kAt cert71 2 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_16 : kAt cert71 2 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_17 : kAt cert71 2 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_18 : kAt cert71 2 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_19 : kAt cert71 2 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_20 : kAt cert71 2 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_21 : kAt cert71 2 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_22 : kAt cert71 2 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_23 : kAt cert71 2 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_24 : kAt cert71 2 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_25 : kAt cert71 2 25 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_26 : kAt cert71 2 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_27 : kAt cert71 2 27 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_28 : kAt cert71 2 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_29 : kAt cert71 2 29 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_30 : kAt cert71 2 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_31 : kAt cert71 2 31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_32 : kAt cert71 2 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_33 : kAt cert71 2 33 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_34 : kAt cert71 2 34 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_35 : kAt cert71 2 35 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_36 : kAt cert71 2 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_37 : kAt cert71 2 37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_38 : kAt cert71 2 38 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_39 : kAt cert71 2 39 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_40 : kAt cert71 2 40 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_41 : kAt cert71 2 41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_42 : kAt cert71 2 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_43 : kAt cert71 2 43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_44 : kAt cert71 2 44 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_45 : kAt cert71 2 45 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_46 : kAt cert71 2 46 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_47 : kAt cert71 2 47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_48 : kAt cert71 2 48 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k2_49 : kAt cert71 2 49 = true := by decide +kernel
theorem cert71_st2 : ∀ i, i < stepsLen cert71 2 → sAt cert71 2 i = true :=
  fun i hi => match i, hi with
  | 0, _ => cert71_s2_0
  | 1, _ => cert71_s2_1
  | 2, _ => cert71_s2_2
  | 3, _ => cert71_s2_3
  | 4, _ => cert71_s2_4
  | 5, _ => cert71_s2_5
  | 6, _ => cert71_s2_6
  | 7, _ => cert71_s2_7
  | 8, _ => cert71_s2_8
  | 9, _ => cert71_s2_9
  | 10, _ => cert71_s2_10
  | 11, _ => cert71_s2_11
  | 12, _ => cert71_s2_12
  | 13, _ => cert71_s2_13
  | 14, _ => cert71_s2_14
  | 15, _ => cert71_s2_15
  | 16, _ => cert71_s2_16
  | 17, _ => cert71_s2_17
  | 18, _ => cert71_s2_18
  | 19, _ => cert71_s2_19
  | 20, _ => cert71_s2_20
  | 21, _ => cert71_s2_21
  | 22, _ => cert71_s2_22
  | 23, _ => cert71_s2_23
  | 24, _ => cert71_s2_24
  | 25, _ => cert71_s2_25
  | 26, _ => cert71_s2_26
  | m + 27, h => absurd h (by rw [cert71_sl2]; omega)
theorem cert71_kt2 : ∀ i, i < countedLen cert71 2 → kAt cert71 2 i = true :=
  fun i hi => match i, hi with
  | 0, _ => cert71_k2_0
  | 1, _ => cert71_k2_1
  | 2, _ => cert71_k2_2
  | 3, _ => cert71_k2_3
  | 4, _ => cert71_k2_4
  | 5, _ => cert71_k2_5
  | 6, _ => cert71_k2_6
  | 7, _ => cert71_k2_7
  | 8, _ => cert71_k2_8
  | 9, _ => cert71_k2_9
  | 10, _ => cert71_k2_10
  | 11, _ => cert71_k2_11
  | 12, _ => cert71_k2_12
  | 13, _ => cert71_k2_13
  | 14, _ => cert71_k2_14
  | 15, _ => cert71_k2_15
  | 16, _ => cert71_k2_16
  | 17, _ => cert71_k2_17
  | 18, _ => cert71_k2_18
  | 19, _ => cert71_k2_19
  | 20, _ => cert71_k2_20
  | 21, _ => cert71_k2_21
  | 22, _ => cert71_k2_22
  | 23, _ => cert71_k2_23
  | 24, _ => cert71_k2_24
  | 25, _ => cert71_k2_25
  | 26, _ => cert71_k2_26
  | 27, _ => cert71_k2_27
  | 28, _ => cert71_k2_28
  | 29, _ => cert71_k2_29
  | 30, _ => cert71_k2_30
  | 31, _ => cert71_k2_31
  | 32, _ => cert71_k2_32
  | 33, _ => cert71_k2_33
  | 34, _ => cert71_k2_34
  | 35, _ => cert71_k2_35
  | 36, _ => cert71_k2_36
  | 37, _ => cert71_k2_37
  | 38, _ => cert71_k2_38
  | 39, _ => cert71_k2_39
  | 40, _ => cert71_k2_40
  | 41, _ => cert71_k2_41
  | 42, _ => cert71_k2_42
  | 43, _ => cert71_k2_43
  | 44, _ => cert71_k2_44
  | 45, _ => cert71_k2_45
  | 46, _ => cert71_k2_46
  | 47, _ => cert71_k2_47
  | 48, _ => cert71_k2_48
  | 49, _ => cert71_k2_49
  | m + 50, h => absurd h (by rw [cert71_kl2]; omega)
set_option maxHeartbeats 0 in
theorem cert71_sl3 : stepsLen cert71 3 = 25 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_kl3 : countedLen cert71 3 = 50 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_n3 : nAt cert71 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s3_0 : sAt cert71 3 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s3_1 : sAt cert71 3 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s3_2 : sAt cert71 3 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s3_3 : sAt cert71 3 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s3_4 : sAt cert71 3 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s3_5 : sAt cert71 3 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s3_6 : sAt cert71 3 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s3_7 : sAt cert71 3 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s3_8 : sAt cert71 3 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s3_9 : sAt cert71 3 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s3_10 : sAt cert71 3 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s3_11 : sAt cert71 3 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s3_12 : sAt cert71 3 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s3_13 : sAt cert71 3 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s3_14 : sAt cert71 3 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s3_15 : sAt cert71 3 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s3_16 : sAt cert71 3 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s3_17 : sAt cert71 3 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s3_18 : sAt cert71 3 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s3_19 : sAt cert71 3 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s3_20 : sAt cert71 3 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s3_21 : sAt cert71 3 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s3_22 : sAt cert71 3 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s3_23 : sAt cert71 3 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s3_24 : sAt cert71 3 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_0 : kAt cert71 3 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_1 : kAt cert71 3 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_2 : kAt cert71 3 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_3 : kAt cert71 3 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_4 : kAt cert71 3 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_5 : kAt cert71 3 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_6 : kAt cert71 3 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_7 : kAt cert71 3 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_8 : kAt cert71 3 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_9 : kAt cert71 3 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_10 : kAt cert71 3 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_11 : kAt cert71 3 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_12 : kAt cert71 3 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_13 : kAt cert71 3 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_14 : kAt cert71 3 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_15 : kAt cert71 3 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_16 : kAt cert71 3 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_17 : kAt cert71 3 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_18 : kAt cert71 3 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_19 : kAt cert71 3 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_20 : kAt cert71 3 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_21 : kAt cert71 3 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_22 : kAt cert71 3 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_23 : kAt cert71 3 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_24 : kAt cert71 3 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_25 : kAt cert71 3 25 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_26 : kAt cert71 3 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_27 : kAt cert71 3 27 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_28 : kAt cert71 3 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_29 : kAt cert71 3 29 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_30 : kAt cert71 3 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_31 : kAt cert71 3 31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_32 : kAt cert71 3 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_33 : kAt cert71 3 33 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_34 : kAt cert71 3 34 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_35 : kAt cert71 3 35 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_36 : kAt cert71 3 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_37 : kAt cert71 3 37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_38 : kAt cert71 3 38 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_39 : kAt cert71 3 39 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_40 : kAt cert71 3 40 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_41 : kAt cert71 3 41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_42 : kAt cert71 3 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_43 : kAt cert71 3 43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_44 : kAt cert71 3 44 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_45 : kAt cert71 3 45 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_46 : kAt cert71 3 46 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_47 : kAt cert71 3 47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_48 : kAt cert71 3 48 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k3_49 : kAt cert71 3 49 = true := by decide +kernel
theorem cert71_st3 : ∀ i, i < stepsLen cert71 3 → sAt cert71 3 i = true :=
  fun i hi => match i, hi with
  | 0, _ => cert71_s3_0
  | 1, _ => cert71_s3_1
  | 2, _ => cert71_s3_2
  | 3, _ => cert71_s3_3
  | 4, _ => cert71_s3_4
  | 5, _ => cert71_s3_5
  | 6, _ => cert71_s3_6
  | 7, _ => cert71_s3_7
  | 8, _ => cert71_s3_8
  | 9, _ => cert71_s3_9
  | 10, _ => cert71_s3_10
  | 11, _ => cert71_s3_11
  | 12, _ => cert71_s3_12
  | 13, _ => cert71_s3_13
  | 14, _ => cert71_s3_14
  | 15, _ => cert71_s3_15
  | 16, _ => cert71_s3_16
  | 17, _ => cert71_s3_17
  | 18, _ => cert71_s3_18
  | 19, _ => cert71_s3_19
  | 20, _ => cert71_s3_20
  | 21, _ => cert71_s3_21
  | 22, _ => cert71_s3_22
  | 23, _ => cert71_s3_23
  | 24, _ => cert71_s3_24
  | m + 25, h => absurd h (by rw [cert71_sl3]; omega)
theorem cert71_kt3 : ∀ i, i < countedLen cert71 3 → kAt cert71 3 i = true :=
  fun i hi => match i, hi with
  | 0, _ => cert71_k3_0
  | 1, _ => cert71_k3_1
  | 2, _ => cert71_k3_2
  | 3, _ => cert71_k3_3
  | 4, _ => cert71_k3_4
  | 5, _ => cert71_k3_5
  | 6, _ => cert71_k3_6
  | 7, _ => cert71_k3_7
  | 8, _ => cert71_k3_8
  | 9, _ => cert71_k3_9
  | 10, _ => cert71_k3_10
  | 11, _ => cert71_k3_11
  | 12, _ => cert71_k3_12
  | 13, _ => cert71_k3_13
  | 14, _ => cert71_k3_14
  | 15, _ => cert71_k3_15
  | 16, _ => cert71_k3_16
  | 17, _ => cert71_k3_17
  | 18, _ => cert71_k3_18
  | 19, _ => cert71_k3_19
  | 20, _ => cert71_k3_20
  | 21, _ => cert71_k3_21
  | 22, _ => cert71_k3_22
  | 23, _ => cert71_k3_23
  | 24, _ => cert71_k3_24
  | 25, _ => cert71_k3_25
  | 26, _ => cert71_k3_26
  | 27, _ => cert71_k3_27
  | 28, _ => cert71_k3_28
  | 29, _ => cert71_k3_29
  | 30, _ => cert71_k3_30
  | 31, _ => cert71_k3_31
  | 32, _ => cert71_k3_32
  | 33, _ => cert71_k3_33
  | 34, _ => cert71_k3_34
  | 35, _ => cert71_k3_35
  | 36, _ => cert71_k3_36
  | 37, _ => cert71_k3_37
  | 38, _ => cert71_k3_38
  | 39, _ => cert71_k3_39
  | 40, _ => cert71_k3_40
  | 41, _ => cert71_k3_41
  | 42, _ => cert71_k3_42
  | 43, _ => cert71_k3_43
  | 44, _ => cert71_k3_44
  | 45, _ => cert71_k3_45
  | 46, _ => cert71_k3_46
  | 47, _ => cert71_k3_47
  | 48, _ => cert71_k3_48
  | 49, _ => cert71_k3_49
  | m + 50, h => absurd h (by rw [cert71_kl3]; omega)
