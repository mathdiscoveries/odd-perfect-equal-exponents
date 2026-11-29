/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.C71


/-!
The certificate for r = 71 (`certificate table`): the parts of cases 0 to 1.
Written by `local certificate generator`.
-/


@[expose] public section

set_option Elab.async false

open T2

set_option maxHeartbeats 0 in
theorem cert71_sl0 : stepsLen cert71 0 = 25 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_kl0 : countedLen cert71 0 = 51 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_n0 : nAt cert71 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s0_0 : sAt cert71 0 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s0_1 : sAt cert71 0 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s0_2 : sAt cert71 0 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s0_3 : sAt cert71 0 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s0_4 : sAt cert71 0 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s0_5 : sAt cert71 0 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s0_6 : sAt cert71 0 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s0_7 : sAt cert71 0 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s0_8 : sAt cert71 0 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s0_9 : sAt cert71 0 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s0_10 : sAt cert71 0 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s0_11 : sAt cert71 0 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s0_12 : sAt cert71 0 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s0_13 : sAt cert71 0 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s0_14 : sAt cert71 0 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s0_15 : sAt cert71 0 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s0_16 : sAt cert71 0 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s0_17 : sAt cert71 0 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s0_18 : sAt cert71 0 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s0_19 : sAt cert71 0 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s0_20 : sAt cert71 0 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s0_21 : sAt cert71 0 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s0_22 : sAt cert71 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s0_23 : sAt cert71 0 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s0_24 : sAt cert71 0 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_0 : kAt cert71 0 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_1 : kAt cert71 0 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_2 : kAt cert71 0 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_3 : kAt cert71 0 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_4 : kAt cert71 0 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_5 : kAt cert71 0 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_6 : kAt cert71 0 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_7 : kAt cert71 0 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_8 : kAt cert71 0 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_9 : kAt cert71 0 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_10 : kAt cert71 0 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_11 : kAt cert71 0 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_12 : kAt cert71 0 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_13 : kAt cert71 0 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_14 : kAt cert71 0 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_15 : kAt cert71 0 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_16 : kAt cert71 0 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_17 : kAt cert71 0 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_18 : kAt cert71 0 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_19 : kAt cert71 0 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_20 : kAt cert71 0 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_21 : kAt cert71 0 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_22 : kAt cert71 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_23 : kAt cert71 0 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_24 : kAt cert71 0 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_25 : kAt cert71 0 25 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_26 : kAt cert71 0 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_27 : kAt cert71 0 27 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_28 : kAt cert71 0 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_29 : kAt cert71 0 29 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_30 : kAt cert71 0 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_31 : kAt cert71 0 31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_32 : kAt cert71 0 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_33 : kAt cert71 0 33 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_34 : kAt cert71 0 34 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_35 : kAt cert71 0 35 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_36 : kAt cert71 0 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_37 : kAt cert71 0 37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_38 : kAt cert71 0 38 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_39 : kAt cert71 0 39 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_40 : kAt cert71 0 40 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_41 : kAt cert71 0 41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_42 : kAt cert71 0 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_43 : kAt cert71 0 43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_44 : kAt cert71 0 44 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_45 : kAt cert71 0 45 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_46 : kAt cert71 0 46 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_47 : kAt cert71 0 47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_48 : kAt cert71 0 48 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_49 : kAt cert71 0 49 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k0_50 : kAt cert71 0 50 = true := by decide +kernel
theorem cert71_st0 : ∀ i, i < stepsLen cert71 0 → sAt cert71 0 i = true :=
  fun i hi => match i, hi with
  | 0, _ => cert71_s0_0
  | 1, _ => cert71_s0_1
  | 2, _ => cert71_s0_2
  | 3, _ => cert71_s0_3
  | 4, _ => cert71_s0_4
  | 5, _ => cert71_s0_5
  | 6, _ => cert71_s0_6
  | 7, _ => cert71_s0_7
  | 8, _ => cert71_s0_8
  | 9, _ => cert71_s0_9
  | 10, _ => cert71_s0_10
  | 11, _ => cert71_s0_11
  | 12, _ => cert71_s0_12
  | 13, _ => cert71_s0_13
  | 14, _ => cert71_s0_14
  | 15, _ => cert71_s0_15
  | 16, _ => cert71_s0_16
  | 17, _ => cert71_s0_17
  | 18, _ => cert71_s0_18
  | 19, _ => cert71_s0_19
  | 20, _ => cert71_s0_20
  | 21, _ => cert71_s0_21
  | 22, _ => cert71_s0_22
  | 23, _ => cert71_s0_23
  | 24, _ => cert71_s0_24
  | m + 25, h => absurd h (by rw [cert71_sl0]; omega)
theorem cert71_kt0 : ∀ i, i < countedLen cert71 0 → kAt cert71 0 i = true :=
  fun i hi => match i, hi with
  | 0, _ => cert71_k0_0
  | 1, _ => cert71_k0_1
  | 2, _ => cert71_k0_2
  | 3, _ => cert71_k0_3
  | 4, _ => cert71_k0_4
  | 5, _ => cert71_k0_5
  | 6, _ => cert71_k0_6
  | 7, _ => cert71_k0_7
  | 8, _ => cert71_k0_8
  | 9, _ => cert71_k0_9
  | 10, _ => cert71_k0_10
  | 11, _ => cert71_k0_11
  | 12, _ => cert71_k0_12
  | 13, _ => cert71_k0_13
  | 14, _ => cert71_k0_14
  | 15, _ => cert71_k0_15
  | 16, _ => cert71_k0_16
  | 17, _ => cert71_k0_17
  | 18, _ => cert71_k0_18
  | 19, _ => cert71_k0_19
  | 20, _ => cert71_k0_20
  | 21, _ => cert71_k0_21
  | 22, _ => cert71_k0_22
  | 23, _ => cert71_k0_23
  | 24, _ => cert71_k0_24
  | 25, _ => cert71_k0_25
  | 26, _ => cert71_k0_26
  | 27, _ => cert71_k0_27
  | 28, _ => cert71_k0_28
  | 29, _ => cert71_k0_29
  | 30, _ => cert71_k0_30
  | 31, _ => cert71_k0_31
  | 32, _ => cert71_k0_32
  | 33, _ => cert71_k0_33
  | 34, _ => cert71_k0_34
  | 35, _ => cert71_k0_35
  | 36, _ => cert71_k0_36
  | 37, _ => cert71_k0_37
  | 38, _ => cert71_k0_38
  | 39, _ => cert71_k0_39
  | 40, _ => cert71_k0_40
  | 41, _ => cert71_k0_41
  | 42, _ => cert71_k0_42
  | 43, _ => cert71_k0_43
  | 44, _ => cert71_k0_44
  | 45, _ => cert71_k0_45
  | 46, _ => cert71_k0_46
  | 47, _ => cert71_k0_47
  | 48, _ => cert71_k0_48
  | 49, _ => cert71_k0_49
  | 50, _ => cert71_k0_50
  | m + 51, h => absurd h (by rw [cert71_kl0]; omega)
set_option maxHeartbeats 0 in
theorem cert71_sl1 : stepsLen cert71 1 = 25 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_kl1 : countedLen cert71 1 = 49 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_n1 : nAt cert71 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s1_0 : sAt cert71 1 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s1_1 : sAt cert71 1 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s1_2 : sAt cert71 1 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s1_3 : sAt cert71 1 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s1_4 : sAt cert71 1 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s1_5 : sAt cert71 1 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s1_6 : sAt cert71 1 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s1_7 : sAt cert71 1 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s1_8 : sAt cert71 1 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s1_9 : sAt cert71 1 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s1_10 : sAt cert71 1 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s1_11 : sAt cert71 1 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s1_12 : sAt cert71 1 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s1_13 : sAt cert71 1 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s1_14 : sAt cert71 1 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s1_15 : sAt cert71 1 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s1_16 : sAt cert71 1 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s1_17 : sAt cert71 1 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s1_18 : sAt cert71 1 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s1_19 : sAt cert71 1 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s1_20 : sAt cert71 1 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s1_21 : sAt cert71 1 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s1_22 : sAt cert71 1 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s1_23 : sAt cert71 1 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s1_24 : sAt cert71 1 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_0 : kAt cert71 1 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_1 : kAt cert71 1 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_2 : kAt cert71 1 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_3 : kAt cert71 1 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_4 : kAt cert71 1 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_5 : kAt cert71 1 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_6 : kAt cert71 1 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_7 : kAt cert71 1 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_8 : kAt cert71 1 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_9 : kAt cert71 1 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_10 : kAt cert71 1 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_11 : kAt cert71 1 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_12 : kAt cert71 1 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_13 : kAt cert71 1 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_14 : kAt cert71 1 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_15 : kAt cert71 1 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_16 : kAt cert71 1 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_17 : kAt cert71 1 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_18 : kAt cert71 1 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_19 : kAt cert71 1 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_20 : kAt cert71 1 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_21 : kAt cert71 1 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_22 : kAt cert71 1 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_23 : kAt cert71 1 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_24 : kAt cert71 1 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_25 : kAt cert71 1 25 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_26 : kAt cert71 1 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_27 : kAt cert71 1 27 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_28 : kAt cert71 1 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_29 : kAt cert71 1 29 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_30 : kAt cert71 1 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_31 : kAt cert71 1 31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_32 : kAt cert71 1 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_33 : kAt cert71 1 33 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_34 : kAt cert71 1 34 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_35 : kAt cert71 1 35 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_36 : kAt cert71 1 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_37 : kAt cert71 1 37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_38 : kAt cert71 1 38 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_39 : kAt cert71 1 39 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_40 : kAt cert71 1 40 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_41 : kAt cert71 1 41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_42 : kAt cert71 1 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_43 : kAt cert71 1 43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_44 : kAt cert71 1 44 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_45 : kAt cert71 1 45 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_46 : kAt cert71 1 46 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_47 : kAt cert71 1 47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k1_48 : kAt cert71 1 48 = true := by decide +kernel
theorem cert71_st1 : ∀ i, i < stepsLen cert71 1 → sAt cert71 1 i = true :=
  fun i hi => match i, hi with
  | 0, _ => cert71_s1_0
  | 1, _ => cert71_s1_1
  | 2, _ => cert71_s1_2
  | 3, _ => cert71_s1_3
  | 4, _ => cert71_s1_4
  | 5, _ => cert71_s1_5
  | 6, _ => cert71_s1_6
  | 7, _ => cert71_s1_7
  | 8, _ => cert71_s1_8
  | 9, _ => cert71_s1_9
  | 10, _ => cert71_s1_10
  | 11, _ => cert71_s1_11
  | 12, _ => cert71_s1_12
  | 13, _ => cert71_s1_13
  | 14, _ => cert71_s1_14
  | 15, _ => cert71_s1_15
  | 16, _ => cert71_s1_16
  | 17, _ => cert71_s1_17
  | 18, _ => cert71_s1_18
  | 19, _ => cert71_s1_19
  | 20, _ => cert71_s1_20
  | 21, _ => cert71_s1_21
  | 22, _ => cert71_s1_22
  | 23, _ => cert71_s1_23
  | 24, _ => cert71_s1_24
  | m + 25, h => absurd h (by rw [cert71_sl1]; omega)
theorem cert71_kt1 : ∀ i, i < countedLen cert71 1 → kAt cert71 1 i = true :=
  fun i hi => match i, hi with
  | 0, _ => cert71_k1_0
  | 1, _ => cert71_k1_1
  | 2, _ => cert71_k1_2
  | 3, _ => cert71_k1_3
  | 4, _ => cert71_k1_4
  | 5, _ => cert71_k1_5
  | 6, _ => cert71_k1_6
  | 7, _ => cert71_k1_7
  | 8, _ => cert71_k1_8
  | 9, _ => cert71_k1_9
  | 10, _ => cert71_k1_10
  | 11, _ => cert71_k1_11
  | 12, _ => cert71_k1_12
  | 13, _ => cert71_k1_13
  | 14, _ => cert71_k1_14
  | 15, _ => cert71_k1_15
  | 16, _ => cert71_k1_16
  | 17, _ => cert71_k1_17
  | 18, _ => cert71_k1_18
  | 19, _ => cert71_k1_19
  | 20, _ => cert71_k1_20
  | 21, _ => cert71_k1_21
  | 22, _ => cert71_k1_22
  | 23, _ => cert71_k1_23
  | 24, _ => cert71_k1_24
  | 25, _ => cert71_k1_25
  | 26, _ => cert71_k1_26
  | 27, _ => cert71_k1_27
  | 28, _ => cert71_k1_28
  | 29, _ => cert71_k1_29
  | 30, _ => cert71_k1_30
  | 31, _ => cert71_k1_31
  | 32, _ => cert71_k1_32
  | 33, _ => cert71_k1_33
  | 34, _ => cert71_k1_34
  | 35, _ => cert71_k1_35
  | 36, _ => cert71_k1_36
  | 37, _ => cert71_k1_37
  | 38, _ => cert71_k1_38
  | 39, _ => cert71_k1_39
  | 40, _ => cert71_k1_40
  | 41, _ => cert71_k1_41
  | 42, _ => cert71_k1_42
  | 43, _ => cert71_k1_43
  | 44, _ => cert71_k1_44
  | 45, _ => cert71_k1_45
  | 46, _ => cert71_k1_46
  | 47, _ => cert71_k1_47
  | 48, _ => cert71_k1_48
  | m + 49, h => absurd h (by rw [cert71_kl1]; omega)
