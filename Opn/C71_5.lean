/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.C71


/-!
The certificate for r = 71 (`certificate table`): the parts of cases 10 to 10.
Written by `local certificate generator`.
-/


@[expose] public section

set_option Elab.async false

open T2

set_option maxHeartbeats 0 in
theorem cert71_sl10 : stepsLen cert71 10 = 24 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_kl10 : countedLen cert71 10 = 52 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_n10 : nAt cert71 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s10_0 : sAt cert71 10 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s10_1 : sAt cert71 10 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s10_2 : sAt cert71 10 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s10_3 : sAt cert71 10 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s10_4 : sAt cert71 10 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s10_5 : sAt cert71 10 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s10_6 : sAt cert71 10 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s10_7 : sAt cert71 10 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s10_8 : sAt cert71 10 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s10_9 : sAt cert71 10 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s10_10 : sAt cert71 10 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s10_11 : sAt cert71 10 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s10_12 : sAt cert71 10 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s10_13 : sAt cert71 10 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s10_14 : sAt cert71 10 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s10_15 : sAt cert71 10 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s10_16 : sAt cert71 10 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s10_17 : sAt cert71 10 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s10_18 : sAt cert71 10 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s10_19 : sAt cert71 10 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s10_20 : sAt cert71 10 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s10_21 : sAt cert71 10 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s10_22 : sAt cert71 10 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_s10_23 : sAt cert71 10 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_0 : kAt cert71 10 0 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_1 : kAt cert71 10 1 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_2 : kAt cert71 10 2 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_3 : kAt cert71 10 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_4 : kAt cert71 10 4 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_5 : kAt cert71 10 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_6 : kAt cert71 10 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_7 : kAt cert71 10 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_8 : kAt cert71 10 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_9 : kAt cert71 10 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_10 : kAt cert71 10 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_11 : kAt cert71 10 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_12 : kAt cert71 10 12 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_13 : kAt cert71 10 13 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_14 : kAt cert71 10 14 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_15 : kAt cert71 10 15 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_16 : kAt cert71 10 16 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_17 : kAt cert71 10 17 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_18 : kAt cert71 10 18 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_19 : kAt cert71 10 19 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_20 : kAt cert71 10 20 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_21 : kAt cert71 10 21 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_22 : kAt cert71 10 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_23 : kAt cert71 10 23 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_24 : kAt cert71 10 24 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_25 : kAt cert71 10 25 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_26 : kAt cert71 10 26 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_27 : kAt cert71 10 27 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_28 : kAt cert71 10 28 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_29 : kAt cert71 10 29 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_30 : kAt cert71 10 30 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_31 : kAt cert71 10 31 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_32 : kAt cert71 10 32 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_33 : kAt cert71 10 33 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_34 : kAt cert71 10 34 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_35 : kAt cert71 10 35 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_36 : kAt cert71 10 36 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_37 : kAt cert71 10 37 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_38 : kAt cert71 10 38 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_39 : kAt cert71 10 39 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_40 : kAt cert71 10 40 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_41 : kAt cert71 10 41 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_42 : kAt cert71 10 42 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_43 : kAt cert71 10 43 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_44 : kAt cert71 10 44 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_45 : kAt cert71 10 45 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_46 : kAt cert71 10 46 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_47 : kAt cert71 10 47 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_48 : kAt cert71 10 48 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_49 : kAt cert71 10 49 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_50 : kAt cert71 10 50 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cert71_k10_51 : kAt cert71 10 51 = true := by decide +kernel
theorem cert71_st10 : ∀ i, i < stepsLen cert71 10 → sAt cert71 10 i = true :=
  fun i hi => match i, hi with
  | 0, _ => cert71_s10_0
  | 1, _ => cert71_s10_1
  | 2, _ => cert71_s10_2
  | 3, _ => cert71_s10_3
  | 4, _ => cert71_s10_4
  | 5, _ => cert71_s10_5
  | 6, _ => cert71_s10_6
  | 7, _ => cert71_s10_7
  | 8, _ => cert71_s10_8
  | 9, _ => cert71_s10_9
  | 10, _ => cert71_s10_10
  | 11, _ => cert71_s10_11
  | 12, _ => cert71_s10_12
  | 13, _ => cert71_s10_13
  | 14, _ => cert71_s10_14
  | 15, _ => cert71_s10_15
  | 16, _ => cert71_s10_16
  | 17, _ => cert71_s10_17
  | 18, _ => cert71_s10_18
  | 19, _ => cert71_s10_19
  | 20, _ => cert71_s10_20
  | 21, _ => cert71_s10_21
  | 22, _ => cert71_s10_22
  | 23, _ => cert71_s10_23
  | m + 24, h => absurd h (by rw [cert71_sl10]; omega)
theorem cert71_kt10 : ∀ i, i < countedLen cert71 10 → kAt cert71 10 i = true :=
  fun i hi => match i, hi with
  | 0, _ => cert71_k10_0
  | 1, _ => cert71_k10_1
  | 2, _ => cert71_k10_2
  | 3, _ => cert71_k10_3
  | 4, _ => cert71_k10_4
  | 5, _ => cert71_k10_5
  | 6, _ => cert71_k10_6
  | 7, _ => cert71_k10_7
  | 8, _ => cert71_k10_8
  | 9, _ => cert71_k10_9
  | 10, _ => cert71_k10_10
  | 11, _ => cert71_k10_11
  | 12, _ => cert71_k10_12
  | 13, _ => cert71_k10_13
  | 14, _ => cert71_k10_14
  | 15, _ => cert71_k10_15
  | 16, _ => cert71_k10_16
  | 17, _ => cert71_k10_17
  | 18, _ => cert71_k10_18
  | 19, _ => cert71_k10_19
  | 20, _ => cert71_k10_20
  | 21, _ => cert71_k10_21
  | 22, _ => cert71_k10_22
  | 23, _ => cert71_k10_23
  | 24, _ => cert71_k10_24
  | 25, _ => cert71_k10_25
  | 26, _ => cert71_k10_26
  | 27, _ => cert71_k10_27
  | 28, _ => cert71_k10_28
  | 29, _ => cert71_k10_29
  | 30, _ => cert71_k10_30
  | 31, _ => cert71_k10_31
  | 32, _ => cert71_k10_32
  | 33, _ => cert71_k10_33
  | 34, _ => cert71_k10_34
  | 35, _ => cert71_k10_35
  | 36, _ => cert71_k10_36
  | 37, _ => cert71_k10_37
  | 38, _ => cert71_k10_38
  | 39, _ => cert71_k10_39
  | 40, _ => cert71_k10_40
  | 41, _ => cert71_k10_41
  | 42, _ => cert71_k10_42
  | 43, _ => cert71_k10_43
  | 44, _ => cert71_k10_44
  | 45, _ => cert71_k10_45
  | 46, _ => cert71_k10_46
  | 47, _ => cert71_k10_47
  | 48, _ => cert71_k10_48
  | 49, _ => cert71_k10_49
  | 50, _ => cert71_k10_50
  | 51, _ => cert71_k10_51
  | m + 52, h => absurd h (by rw [cert71_kl10]; omega)
