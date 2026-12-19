/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Ext167.R163Data
public import Opn.FastSound

@[expose] public section

namespace Ext167.R163

open T2

theorem head_ok : fastHeadOk cert = true := by decide +kernel

theorem owed_ok : fastOwedOk cert = true := by decide +kernel

theorem primes_len : cert.primes.length = 134 := by decide +kernel
theorem phi_size : cert.phiPairs.size = 280 := by decide +kernel
theorem w2_size : cert.w2Indices.size = 227 := by decide +kernel
theorem cases_len : cert.cases.length = 32 := by decide +kernel

theorem primes_range : allRange (fastPrimeAt cert) 0 134 = true := by decide +kernel

theorem phi_range : allRange (fastPhiAt cert) 0 280 = true := by decide +kernel

theorem cases_range : allRange (fastCaseAt cert) 0 32 = true := by decide +kernel

theorem primes_ok (i : Nat) (hi : i < cert.primes.length) : fastPrimeAt cert i = true :=
  allRange_spec (fastPrimeAt cert) 0 _ primes_range i (Nat.zero_le i) (by rw [Nat.zero_add, ← primes_len]; exact hi)

theorem phi_ok (i : Nat) (hi : i < cert.phiPairs.size) : fastPhiAt cert i = true :=
  allRange_spec (fastPhiAt cert) 0 _ phi_range i (Nat.zero_le i) (by rw [Nat.zero_add, ← phi_size]; exact hi)

theorem cases_ok (j : Nat) (hj : j < cert.cases.length) : fastCaseAt cert j = true :=
  allRange_spec (fastCaseAt cert) 0 _ cases_range j (Nat.zero_le j) (by rw [Nat.zero_add, ← cases_len]; exact hj)

end Ext167.R163
