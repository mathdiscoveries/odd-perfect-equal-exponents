/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.FastCheck
public import Opn.Split
public import Opn.TheoremG
public import Opn.Kanold

/-!
Pure-kernel soundness proof for `T2.FastCert`: every certificate passing
`fastHeadOk`, `fastPrimeAt`, `fastPhiAt`, `fastW2At`, `fastCaseAt`, and
`fastOwedOk` unconditionally rules out any odd perfect number with equal
non-special exponents `r - 1` (using `Opn.notSpecial_of_prime` unconditionally
for all odd primes `r ≥ 3`).
-/

@[expose] public section

namespace Opn

open Finset

private theorem pow2Step_spec {m bit acc k : ℕ} (hm : 0 < m) (hbit : bit ≤ 1)
    (hacc : acc ≡ 2 ^ k [MOD m]) :
    T2.pow2Step m bit acc ≡ 2 ^ (2 * k + bit) [MOD m] ∧
      T2.pow2Step m bit acc < m := by
  unfold T2.pow2Step
  dsimp only
  have hsq_lt : acc * acc % m < m := Nat.mod_lt _ hm
  have hsq_mod : acc * acc % m ≡ 2 ^ (2 * k) [MOD m] := by
    have h1 : acc * acc % m ≡ acc * acc [MOD m] := Nat.mod_modEq _ _
    have h2 : acc * acc ≡ 2 ^ k * 2 ^ k [MOD m] := hacc.mul hacc
    have h3 : 2 ^ k * 2 ^ k = 2 ^ (2 * k) := by rw [← pow_add, two_mul]
    exact h1.trans (h3 ▸ h2)
  split_ifs with hb hd
  · subst hb
    refine ⟨?_, by omega⟩
    have hsub : acc * acc % m + acc * acc % m - m ≡ acc * acc % m + acc * acc % m [MOD m] := by
      show (acc * acc % m + acc * acc % m - m) % m = (acc * acc % m + acc * acc % m) % m
      have : acc * acc % m + acc * acc % m = (acc * acc % m + acc * acc % m - m) + m := by omega
      conv_rhs => rw [this]
      rw [Nat.add_mod_right]
    have h2 : acc * acc % m + acc * acc % m ≡ 2 ^ (2 * k) + 2 ^ (2 * k) [MOD m] :=
      hsq_mod.add hsq_mod
    have h3 : 2 ^ (2 * k) + 2 ^ (2 * k) = 2 ^ (2 * k + 1) := by
      rw [pow_succ]; ring
    exact hsub.trans (h3 ▸ h2)
  · subst hb
    refine ⟨?_, by omega⟩
    have h2 : acc * acc % m + acc * acc % m ≡ 2 ^ (2 * k) + 2 ^ (2 * k) [MOD m] :=
      hsq_mod.add hsq_mod
    have h3 : 2 ^ (2 * k) + 2 ^ (2 * k) = 2 ^ (2 * k + 1) := by
      rw [pow_succ]; ring
    exact h3 ▸ h2
  · have hb0 : bit = 0 := by omega
    subst hb0
    simpa [Nat.add_zero] using And.intro hsq_mod hsq_lt

private theorem pow2LR8_spec {m : ℕ} (hm : 0 < m) :
    ∀ (fuel e : ℕ), e < 256 ^ fuel →
      T2.pow2LR8 m fuel e ≡ 2 ^ e [MOD m] ∧ T2.pow2LR8 m fuel e < m := by
  intro fuel
  induction fuel with
  | zero =>
    intro e he
    have he0 : e = 0 := by simpa using he
    subst he0
    simp [T2.pow2LR8, Nat.ModEq, Nat.mod_lt _ hm]
  | succ n ih =>
    intro e he
    rw [T2.pow2LR8]
    split_ifs with h0
    · subst h0
      simp [Nat.ModEq, Nat.mod_lt _ hm]
    · have hdiv : e / 256 < 256 ^ n := by
        rw [pow_succ, Nat.mul_comm] at he
        exact Nat.div_lt_of_lt_mul he
      have h0' := ih (e / 256) hdiv
      set d := e % 256
      have h1 := pow2Step_spec hm (by omega : (d / 128) % 2 ≤ 1) h0'.1
      have h2 := pow2Step_spec hm (by omega : (d / 64) % 2 ≤ 1) h1.1
      have h3 := pow2Step_spec hm (by omega : (d / 32) % 2 ≤ 1) h2.1
      have h4 := pow2Step_spec hm (by omega : (d / 16) % 2 ≤ 1) h3.1
      have h5 := pow2Step_spec hm (by omega : (d / 8) % 2 ≤ 1) h4.1
      have h6 := pow2Step_spec hm (by omega : (d / 4) % 2 ≤ 1) h5.1
      have h7 := pow2Step_spec hm (by omega : (d / 2) % 2 ≤ 1) h6.1
      have h8 := pow2Step_spec hm (by omega : d % 2 ≤ 1) h7.1
      have hexp :
          2 * (2 * (2 * (2 * (2 * (2 * (2 * (2 * (e / 256) + d / 128 % 2) +
            d / 64 % 2) + d / 32 % 2) + d / 16 % 2) + d / 8 % 2) +
            d / 4 % 2) + d / 2 % 2) + d % 2 = e := by
        omega
      rw [hexp] at h8
      exact h8

/-- `T2.pow2ModFast e m = 2 ^ e % m` for all `m > 0`. -/
theorem pow2ModFast_eq (e m : ℕ) (hm : 0 < m) :
    T2.pow2ModFast e m = 2 ^ e % m := by
  unfold T2.pow2ModFast
  have hlt : e < 256 ^ (Nat.log2 e / 8 + 2) := by
    have h1 : e < 2 ^ (Nat.log2 e + 1) := Nat.lt_log2_self
    have h2 : 2 ^ (Nat.log2 e + 1) ≤ 2 ^ (8 * (Nat.log2 e / 8 + 2)) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : 2 ^ (8 * (Nat.log2 e / 8 + 2)) = 256 ^ (Nat.log2 e / 8 + 2) := by
      rw [pow_mul]; norm_num
    omega
  obtain ⟨hmod, hltm⟩ := pow2LR8_spec hm (Nat.log2 e / 8 + 2) e hlt
  have hred : T2.pow2LR8 m (Nat.log2 e / 8 + 2) e % m =
      T2.pow2LR8 m (Nat.log2 e / 8 + 2) e := Nat.mod_eq_of_lt hltm
  rw [← hred]
  exact hmod

private theorem sum_range_double (q k : ℕ) :
    (∑ i ∈ Finset.range (2 * k), q ^ i) =
      (∑ i ∈ Finset.range k, q ^ i) + (∑ i ∈ Finset.range k, q ^ i) * q ^ k := by
  rw [two_mul, Finset.sum_range_add]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_add, mul_comm]

private theorem sum_range_succ_mul (q n : ℕ) :
    (∑ i ∈ Finset.range (n + 1), q ^ i) = (∑ i ∈ Finset.range n, q ^ i) * q + 1 := by
  rw [Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp only [pow_succ]

private theorem geomPowModAux_spec {q m : ℕ} (hm : 0 < m) :
    ∀ (fuel n : ℕ), n < 2 ^ fuel →
      (T2.geomPowModAux q m fuel n).1 ≡ q ^ n [MOD m] ∧
      (T2.geomPowModAux q m fuel n).2 ≡ ∑ i ∈ Finset.range n, q ^ i [MOD m] ∧
      (T2.geomPowModAux q m fuel n).2 < m := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    have hn0 : n = 0 := by simpa using hn
    subst hn0
    simp [T2.geomPowModAux, Nat.ModEq, hm]
  | succ f ih =>
    intro n hn
    rw [T2.geomPowModAux]
    split_ifs with h0 heven
    · subst h0
      simp [Nat.ModEq, hm]
    · have hdiv : n / 2 < 2 ^ f := by
        rw [pow_succ, Nat.mul_comm] at hn
        exact Nat.div_lt_of_lt_mul hn
      obtain ⟨hp, hs, -⟩ := ih (n / 2) hdiv
      have hn_eq : n = 2 * (n / 2) := by omega
      refine ⟨?_, ?_, Nat.mod_lt _ hm⟩
      · have h1 : (T2.geomPowModAux q m f (n / 2)).1 * (T2.geomPowModAux q m f (n / 2)).1 % m ≡
            (T2.geomPowModAux q m f (n / 2)).1 * (T2.geomPowModAux q m f (n / 2)).1 [MOD m] :=
          Nat.mod_modEq _ _
        have h2 := hp.mul hp
        have h3 : q ^ (n / 2) * q ^ (n / 2) = q ^ n := by
          rw [← pow_add, ← two_mul, ← hn_eq]
        exact h1.trans (h3 ▸ h2)
      · have h1 : ((T2.geomPowModAux q m f (n / 2)).2 +
            (T2.geomPowModAux q m f (n / 2)).2 * (T2.geomPowModAux q m f (n / 2)).1) % m ≡
            (T2.geomPowModAux q m f (n / 2)).2 +
            (T2.geomPowModAux q m f (n / 2)).2 * (T2.geomPowModAux q m f (n / 2)).1 [MOD m] :=
          Nat.mod_modEq _ _
        have h2 := hs.add (hs.mul hp)
        rw [← sum_range_double, ← hn_eq] at h2
        exact h1.trans h2
    · have hdiv : n / 2 < 2 ^ f := by
        rw [pow_succ, Nat.mul_comm] at hn
        exact Nat.div_lt_of_lt_mul hn
      obtain ⟨hp, hs, -⟩ := ih (n / 2) hdiv
      have hn_eq : n = 2 * (n / 2) + 1 := by omega
      have hp2 : (T2.geomPowModAux q m f (n / 2)).1 * (T2.geomPowModAux q m f (n / 2)).1 % m ≡
          q ^ (2 * (n / 2)) [MOD m] := by
        have h1 := Nat.mod_modEq ((T2.geomPowModAux q m f (n / 2)).1 *
          (T2.geomPowModAux q m f (n / 2)).1) m
        have h2 := hp.mul hp
        have h3 : q ^ (n / 2) * q ^ (n / 2) = q ^ (2 * (n / 2)) := by
          rw [← pow_add, two_mul]
        exact h1.trans (h3 ▸ h2)
      have hs2 : ((T2.geomPowModAux q m f (n / 2)).2 +
          (T2.geomPowModAux q m f (n / 2)).2 * (T2.geomPowModAux q m f (n / 2)).1) % m ≡
          ∑ i ∈ Finset.range (2 * (n / 2)), q ^ i [MOD m] := by
        have h1 := Nat.mod_modEq ((T2.geomPowModAux q m f (n / 2)).2 +
          (T2.geomPowModAux q m f (n / 2)).2 * (T2.geomPowModAux q m f (n / 2)).1) m
        have h2 := hs.add (hs.mul hp)
        rw [← sum_range_double] at h2
        exact h1.trans h2
      refine ⟨?_, ?_, Nat.mod_lt _ hm⟩
      · have h1 := Nat.mod_modEq
          (((T2.geomPowModAux q m f (n / 2)).1 * (T2.geomPowModAux q m f (n / 2)).1 % m) * q) m
        have h2 := hp2.mul_right q
        rw [← pow_succ, ← hn_eq] at h2
        exact h1.trans h2
      · have h1 := Nat.mod_modEq
          ((((T2.geomPowModAux q m f (n / 2)).2 +
            (T2.geomPowModAux q m f (n / 2)).2 * (T2.geomPowModAux q m f (n / 2)).1) % m) * q + 1) m
        have h2 := (hs2.mul_right q).add_right 1
        rw [← sum_range_succ_mul, ← hn_eq] at h2
        exact h1.trans h2

private theorem sum_range_pow_modEq (r q m : ℕ) :
    (∑ i ∈ Finset.range r, (q % m) ^ i) ≡ ∑ i ∈ Finset.range r, q ^ i [MOD m] := by
  induction r with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    exact ih.add ((Nat.mod_modEq q m).pow k)

/-- `T2.phiMod r q m = 0` implies `m ∣ ∑ i ∈ Finset.range r, q ^ i`. -/
theorem phiMod_eq_zero_dvd {r q m : ℕ} (hm : 0 < m) (h : T2.phiMod r q m = 0) :
    m ∣ ∑ i ∈ Finset.range r, q ^ i := by
  obtain ⟨-, hs, -⟩ := geomPowModAux_spec (q := q % m) hm (Nat.log2 r + 1) r Nat.lt_log2_self
  have hmod : T2.phiMod r q m ≡ ∑ i ∈ Finset.range r, q ^ i [MOD m] :=
    hs.trans (sum_range_pow_modEq r q m)
  rw [h] at hmod
  exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hmod.symm)

/-- Every prime `p ≡ 1 (mod r)` for an odd prime `r ≥ 3` satisfies `p ≥ 2 * r + 1`. -/
theorem prime_ge_two_mul_add_one {r p : ℕ} (hr : r.Prime) (hr3 : 3 ≤ r)
    (hp : p.Prime) (hmod : p % r = 1) : 2 * r + 1 ≤ p := by
  have hrodd : r % 2 = 1 := by
    rcases hr.eq_two_or_odd with rfl | ho
    · omega
    · exact ho
  have hdiv0 : r * (p / r) + 1 = p := by
    have := Nat.div_add_mod p r
    omega
  obtain ⟨q, hdiv⟩ : ∃ q : ℕ, p = r * q + 1 := ⟨p / r, hdiv0.symm⟩
  have hp2 := hp.two_le
  by_cases hq0 : q = 0
  · rw [hq0, mul_zero, zero_add] at hdiv; omega
  by_cases hq1 : q = 1
  · rw [hq1, mul_one] at hdiv
    have heven : 2 ∣ p := ⟨r / 2 + 1, by omega⟩
    have h2 : 2 = p := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp heven
    omega
  · have hq2 : 2 ≤ q := by omega
    have hmul : 2 * r ≤ r * q := by nlinarith
    omega

/-- Fast weight-2 soundness: a base-2 Fermat witness plus `notPerfectPowerMod`
guarantees two distinct prime divisors when every prime divisor is `≥ 2 * r + 1`. -/
theorem two_primes_of_fastW2 {r m : ℕ} (hm : 2 ≤ m)
    (hmin : ∀ p : ℕ, p.Prime → p ∣ m → 2 * r + 1 ≤ p) (hr3 : 3 ≤ r)
    (hf : T2.pow2ModFast (m - 1) m ≠ 1)
    (hnpp : T2.notPerfectPowerMod r m = true) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ m ∧ q ∣ m := by
  have hm7 : 7 ≤ m := by
    have hq : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hle := hmin m.minFac hq (Nat.minFac_dvd m)
    have hle2 : m.minFac ≤ m := Nat.minFac_le (by omega)
    omega
  have hw : 2 ^ (m - 1) % m ≠ 1 := by
    rwa [← pow2ModFast_eq (m - 1) m (by omega)]
  have hnp : ¬ m.Prime := by
    intro hp
    apply hw
    have hc : Nat.Coprime 2 m := by
      rw [Nat.coprime_comm]
      exact (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => by
        have := Nat.le_of_dvd (by omega) hd; omega
    have h1 : 2 ^ m.totient ≡ 1 [MOD m] := Nat.ModEq.pow_totient hc
    rw [Nat.totient_prime hp] at h1
    have h2 : 2 ^ (m - 1) % m = 1 % m := h1
    rw [h2, Nat.mod_eq_of_lt (by omega)]
  have hq : m.minFac.Prime := Nat.minFac_prime (by omega)
  by_contra hcon
  have hall : ∀ d : ℕ, d.Prime → d ∣ m → d = m.minFac := by
    intro d hd hdm
    by_contra hne
    exact hcon ⟨d, m.minFac, hd, hq, hne, hdm, Nat.minFac_dvd m⟩
  have he := Nat.eq_prime_pow_of_unique_prime_dvd (n := m)
    (p := m.minFac) (by omega) (fun {d} hd hdm => hall d hd hdm)
  generalize m.primeFactorsList.length = k at he
  rcases Nat.lt_or_ge k 2 with hk | hk
  · rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp at he; omega
    · rw [pow_one] at he
      exact hnp (he ▸ hq)
  · exact T2.not_prime_pow_of_notPerfectPowerMod hmin hnpp m.minFac k hq hk he

private theorem fastStepsAux_parents (r : ℕ) (sp : Option ℕ) (proven : List ℕ) :
    ∀ (steps : List T2.Step) (acc out : List ℕ),
      T2.fastStepsAux r sp proven steps acc = some out →
      out = acc ++ steps.map (·.parent) := by
  intro steps
  induction steps with
  | nil =>
    intro acc out h
    rw [T2.fastStepsAux] at h
    cases h
    simp
  | cons s ss ih =>
    intro acc out h
    rw [T2.fastStepsAux] at h
    split_ifs at h with hc
    rw [ih _ _ h]
    simp [List.append_assoc]

private theorem fastStepsAux_ne (r p : ℕ) (proven : List ℕ) :
    ∀ (steps : List T2.Step) (acc out : List ℕ),
      T2.fastStepsAux r (some p) proven steps acc = some out →
      (∀ x ∈ acc, x ≠ p) → ∀ x ∈ out, x ≠ p := by
  intro steps
  induction steps with
  | nil =>
    intro acc out h hacc
    rw [T2.fastStepsAux] at h
    cases h
    exact hacc
  | cons s ss ih =>
    intro acc out h hacc
    rw [T2.fastStepsAux] at h
    split_ifs at h with hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨⟨⟨-, -⟩, hsp⟩, -⟩, -⟩ := hc
    apply ih _ _ h
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hacc x hx
    · rw [List.mem_singleton] at hx
      rw [hx]
      intro e
      exact hsp (by rw [e])

private theorem fastStepsAux_sound {N π r : ℕ} (H : Hyp N π r) {sp : Option ℕ}
    (hsp : ∀ p, sp = some p → p = π) {proven : List ℕ}
    (hpr : ∀ x ∈ proven, x.Prime) :
    ∀ (steps : List T2.Step) (acc out : List ℕ),
      T2.fastStepsAux r sp proven steps acc = some out →
      (∀ x ∈ out, x ≠ π) →
      (∀ x ∈ acc, x.Prime ∧ x ∣ N) →
      ∀ x ∈ out, x.Prime ∧ x ∣ N := by
  intro steps
  induction steps with
  | nil =>
    intro acc out h _ hacc
    rw [T2.fastStepsAux] at h
    cases h
    exact hacc
  | cons s ss ih =>
    intro acc out h hout hacc
    rw [T2.fastStepsAux] at h
    split_ifs at h with hc
    have hparents := fastStepsAux_parents r sp proven ss (acc ++ [s.parent]) out h
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hc
    obtain ⟨⟨⟨⟨hs2, hpok⟩, -⟩, hwhy⟩, -⟩ := hc
    have hprime := primeOk_sound hpr hpok
    apply ih _ _ h hout
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hacc x hx
    · rw [List.mem_singleton] at hx
      rw [hx]
      refine ⟨hprime, ?_⟩
      cases hw : s.why with
      | r =>
        rw [hw] at hwhy
        simp only [T2.fastWhyOk, beq_iff_eq] at hwhy
        rw [hwhy]
        exact H.rN
      | half =>
        rw [hw] at hwhy
        cases hsp' : sp with
        | none =>
          rw [hsp'] at hwhy
          simp [T2.fastWhyOk] at hwhy
        | some p =>
          rw [hsp'] at hwhy
          simp only [T2.fastWhyOk, beq_iff_eq] at hwhy
          rw [hsp p hsp'] at hwhy
          exact (Nat.dvd_of_mod_eq_zero hwhy).trans H.half
      | phiOf y =>
        rw [hw] at hwhy
        simp only [T2.fastWhyOk, Bool.and_eq_true, beq_iff_eq] at hwhy
        obtain ⟨hy, hmod⟩ := hwhy
        have hyacc : y ∈ acc := by simpa using hy
        obtain ⟨hyp, hyN⟩ := hacc y hyacc
        have hy_out : y ∈ out := by
          rw [hparents]
          exact List.mem_append_left _ (List.mem_append_left _ hyacc)
        have hyπ := hout y hy_out
        have hdvd : s.parent ∣ ∑ i ∈ Finset.range r, y ^ i :=
          phiMod_eq_zero_dvd (by omega) hmod
        rw [← T2.phi_eq (by have := H.hr3; omega)] at hdvd
        exact hdvd.trans (H.phi_dvd hyp hyN hyπ)

private theorem fastCountedAux_sound {N π : ℕ} {c : T2.FastCert} (H : Hyp N π c.r)
    (hphi : ∀ i, i < c.phiPairs.size → T2.fastPhiAt c i = true)
    (hw2 : ∀ i, i < c.w2Indices.size → T2.fastW2At c i = true)
    {parents : List ℕ} (hpar : ∀ x ∈ parents, x.Prime ∧ x ∣ N ∧ x ≠ π) :
    ∀ (cs : List T2.FastCounted) (seen : List ℕ) (total : ℕ)
      (seen' : List ℕ) (total' : ℕ) (T : Finset ℕ),
      T2.fastCountedAux c parents cs seen total = some (seen', total') →
      (∀ s ∈ T, s.Prime ∧ s ∣ N ∧ s % c.r = 1 ∧ ∃ m ∈ seen, s ∣ m) →
      total ≤ T.card →
      ∃ T' : Finset ℕ,
        (∀ s ∈ T', s.Prime ∧ s ∣ N ∧ s % c.r = 1 ∧ ∃ m ∈ seen', s ∣ m) ∧
        total' ≤ T'.card := by
  intro cs
  induction cs with
  | nil =>
    intro seen total seen' total' T h hT htot
    rw [T2.fastCountedAux] at h
    cases h
    exact ⟨T, hT, htot⟩
  | cons x xs ih =>
    intro seen total seen' total' T h hT htot
    rw [T2.fastCountedAux] at h
    cases hitem : T2.fastCountedItemOk c parents x with
    | none => simp [hitem] at h
    | some m =>
      simp only [hitem] at h
      split_ifs at h with hcop
      simp only [List.all_eq_true, beq_iff_eq] at hcop
      unfold T2.fastCountedItemOk at hitem
      cases hval : c.vals[x.idx]? with
      | none => simp [hval] at hitem
      | some m' =>
        simp only [hval] at hitem
        set srcOk : Bool :=
          if x.ofParent then
            decide (2 ≤ m') && parents.contains m' && m' % c.r == 1
          else
            parents.contains x.of &&
            match c.phiPairs[x.phiIdx]? with
            | some (q, idx) => q == x.of && idx == x.idx
            | none => false
        set wtOk : Bool :=
          if x.count == 2 then
            !x.ofParent &&
            match c.w2Indices[x.w2Idx]? with
            | some idx => idx == x.idx
            | none => false
          else x.count == 1
        have hok_cond : (srcOk && wtOk) = true ∧ m' = m := by
          by_cases hsw : (srcOk && wtOk) = true
          · rw [ite_eq_left (by exact hsw)] at hitem
            exact ⟨hsw, Option.some.inj hitem⟩
          · rw [ite_eq_right (by exact hsw)] at hitem
            cases hitem
        obtain ⟨hok, rfl⟩ := hok_cond
        rw [Bool.and_eq_true] at hok
        obtain ⟨hsrc, hwt⟩ := hok
        have hprime_prop : ∀ s : ℕ, s.Prime → s ∣ m' → s ∣ N ∧ s % c.r = 1 := by
          intro s hs hsm
          by_cases hop : x.ofParent = true
          · simp only [srcOk, hop, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hsrc
            obtain ⟨⟨-, hmem⟩, hmod⟩ := hsrc
            obtain ⟨hmp, hmN, -⟩ := hpar m' (by simpa using hmem)
            have e : s = m' := (Nat.prime_dvd_prime_iff_eq hs hmp).mp hsm
            exact e ▸ ⟨hmN, hmod⟩
          · simp only [srcOk, hop, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hsrc
            obtain ⟨hof_mem, hphi_lk⟩ := hsrc
            cases hp_at : c.phiPairs[x.phiIdx]? with
            | none => simp [hp_at] at hphi_lk
            | some qidx =>
              rcases qidx with ⟨q, idx⟩
              simp only [hp_at, Bool.and_eq_true, beq_iff_eq] at hphi_lk
              obtain ⟨rfl, rfl⟩ := hphi_lk
              have hi_lt : x.phiIdx < c.phiPairs.size := by
                by_contra hge
                rw [Array.getElem?_eq_none (by omega)] at hp_at
                cases hp_at
              have hpa := hphi x.phiIdx hi_lt
              unfold T2.fastPhiAt at hpa
              rw [hp_at] at hpa
              dsimp only at hpa
              rw [hval] at hpa
              dsimp only at hpa
              simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
                bne_iff_ne, ne_eq] at hpa
              obtain ⟨⟨hm2, hmod0⟩, hr0⟩ := hpa
              obtain ⟨hq_p, hq_N, hq_π⟩ := hpar x.of (by simpa using hof_mem)
              have hΦ : m' ∣ ∑ i ∈ Finset.range c.r, x.of ^ i :=
                phiMod_eq_zero_dvd (by omega) hmod0
              have hsΦ : s ∣ ∑ i ∈ Finset.range c.r, x.of ^ i := hsm.trans hΦ
              have hsN : s ∣ N := by
                rw [← T2.phi_eq (by have := H.hr3; omega)] at hsΦ
                exact hsΦ.trans (H.phi_dvd hq_p hq_N hq_π)
              rcases prime_dvd_geom H.hr hs hsΦ with rfl | h1
              · exact absurd (Nat.mod_eq_zero_of_dvd hsm) hr0
              · exact ⟨hsN, h1⟩
        have hm2 : 2 ≤ m' := by
          by_cases hop : x.ofParent = true
          · simp only [srcOk, hop, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hsrc
            exact hsrc.1.1
          · simp only [srcOk, hop, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hsrc
            cases hp_at : c.phiPairs[x.phiIdx]? with
            | none => simp [hp_at] at hsrc
            | some qidx =>
              rcases qidx with ⟨q, idx⟩
              simp only [hp_at] at hsrc
              obtain ⟨-, hq_eq⟩ := hsrc
              simp only [Bool.and_eq_true, beq_iff_eq] at hq_eq
              obtain ⟨rfl, rfl⟩ := hq_eq
              have hi_lt : x.phiIdx < c.phiPairs.size := by
                by_contra hge
                rw [Array.getElem?_eq_none (by omega)] at hp_at
                cases hp_at
              have hpa := hphi x.phiIdx hi_lt
              unfold T2.fastPhiAt at hpa
              rw [hp_at] at hpa
              dsimp only at hpa
              rw [hval] at hpa
              dsimp only at hpa
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hpa
              exact hpa.1.1
        have hA_ex : ∃ A : Finset ℕ, A.card = x.count ∧ ∀ s ∈ A, s.Prime ∧ s ∣ m' := by
          by_cases h2 : x.count = 2
          · have hc2 : (x.count == 2) = true := by simp [h2]
            simp only [wtOk, hc2, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true'] at hwt
            obtain ⟨-, hw_lk⟩ := hwt
            cases hw_at : c.w2Indices[x.w2Idx]? with
            | none => simp [hw_at] at hw_lk
            | some idx =>
              simp only [hw_at, beq_iff_eq] at hw_lk
              subst hw_lk
              have hi_lt : x.w2Idx < c.w2Indices.size := by
                by_contra hge
                rw [Array.getElem?_eq_none (by omega)] at hw_at
                cases hw_at
              have hwa := hw2 x.w2Idx hi_lt
              unfold T2.fastW2At at hwa
              rw [hw_at] at hwa
              dsimp only at hwa
              rw [hval] at hwa
              dsimp only at hwa
              simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hwa
              obtain ⟨⟨-, hferm⟩, hnpp⟩ := hwa
              have hmin : ∀ p : ℕ, p.Prime → p ∣ m' → 2 * c.r + 1 ≤ p := fun p hp hpm =>
                prime_ge_two_mul_add_one H.hr H.hr3 hp (hprime_prop p hp hpm).2
              obtain ⟨p, q, hp, hq, hpq, hpd, hqd⟩ :=
                two_primes_of_fastW2 hm2 hmin H.hr3 hferm hnpp
              refine ⟨{p, q}, by rw [card_pair hpq, h2], fun s hs => ?_⟩
              rcases mem_insert.mp hs with rfl | hs
              · exact ⟨hp, hpd⟩
              · rw [mem_singleton.mp hs]; exact ⟨hq, hqd⟩
          · have hc2 : (x.count == 2) = false := by simp [h2]
            simp only [wtOk, hc2, ↓reduceIte, Bool.false_eq_true] at hwt
            have h1 : x.count = 1 := by simpa using hwt
            refine ⟨{m'.minFac}, by rw [card_singleton, h1], fun s hs => ?_⟩
            rw [mem_singleton.mp hs]
            exact ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd m'⟩
        obtain ⟨A, hAc, hA⟩ := hA_ex
        have hdisj : Disjoint T A := by
          rw [Finset.disjoint_left]
          intro s hsT hsA
          obtain ⟨hsp, -, -, m0, hm0, hsm0⟩ := hT s hsT
          obtain ⟨-, hsm⟩ := hA s hsA
          have hg := hcop m0 hm0
          have : s ∣ Nat.gcd m' m0 := Nat.dvd_gcd hsm hsm0
          rw [hg] at this
          exact hsp.one_lt.ne' (Nat.dvd_one.mp this)
        apply ih (m' :: seen) (total + x.count) seen' total' (T ∪ A) h
        · intro s hs
          rcases mem_union.mp hs with hs | hs
          · obtain ⟨h1, h2, h3, m0, hm0, hsm0⟩ := hT s hs
            exact ⟨h1, h2, h3, m0, List.mem_cons_of_mem _ hm0, hsm0⟩
          · obtain ⟨hsp, hsm⟩ := hA s hs
            obtain ⟨hsN, hsr⟩ := hprime_prop s hsp hsm
            exact ⟨hsp, hsN, hsr, m', List.mem_cons_self .., hsm⟩
        · rw [card_union_of_disjoint hdisj, hAc]
          omega

private theorem fastCase_false {N π : ℕ} {c : T2.FastCert} (H : Hyp N π c.r)
    (hpr : ∀ x ∈ T2.fastProvenAll c, x.Prime)
    (hphi : ∀ i, i < c.phiPairs.size → T2.fastPhiAt c i = true)
    (hw2 : ∀ i, i < c.w2Indices.size → T2.fastW2At c i = true)
    {k : T2.FastCase} {parents : List ℕ}
    (hk : T2.fastCaseOk c k = some parents)
    (hass : (k.special = none ∧ π ∉ parents) ∨ k.special = some π) :
    False := by
  unfold T2.fastCaseOk at hk
  cases hs : T2.fastStepsAux c.r k.special (T2.fastProvenAll c) k.steps [] with
  | none => simp [hs] at hk
  | some ps =>
    simp only [hs] at hk
    cases hc : T2.fastCountedAux c ps k.counted [] 0 with
    | none => simp [hc] at hk
    | some st =>
      obtain ⟨seen, total⟩ := st
      simp only [hc] at hk
      split_ifs at hk with hneed
      simp only [Option.some.injEq] at hk
      subst hk
      have hne : ∀ x ∈ ps, x ≠ π := by
        rcases hass with ⟨-, hπ⟩ | hsp
        · intro x hx e; exact hπ (e ▸ hx)
        · rw [hsp] at hs
          exact fastStepsAux_ne c.r π (T2.fastProvenAll c) k.steps [] ps hs (by simp)
      have hsp : ∀ p, k.special = some p → p = π := by
        intro p hp
        rcases hass with ⟨h0, -⟩ | h1
        · rw [h0] at hp; cases hp
        · rw [h1] at hp; exact (Option.some.inj hp).symm
      have hpar0 := fastStepsAux_sound H hsp hpr k.steps [] ps hs hne (by simp)
      have hpar : ∀ x ∈ ps, x.Prime ∧ x ∣ N ∧ x ≠ π :=
        fun x hx => ⟨(hpar0 x hx).1, (hpar0 x hx).2, hne x hx⟩
      obtain ⟨T, hT, htot⟩ := fastCountedAux_sound H hphi hw2 hpar k.counted [] 0 seen total
        ∅ hc (by simp) (by simp)
      have hC := count_le H.odd H.perf H.hr H.hr3 H.exp H.rπ (T.erase π)
        (fun s hs => by
          rw [mem_erase] at hs
          obtain ⟨h1, h2, h3, -⟩ := hT s hs.2
          exact ⟨h1, h2, hs.1, h3⟩)
      have hle : T.card - 1 ≤ (T.erase π).card := pred_card_le_card_erase
      have hr3 := H.hr3
      rcases hass with ⟨h0, -⟩ | h1
      · rw [h0] at hneed
        simp only [T2.need] at hneed
        omega
      · rw [h1] at hneed
        simp only [T2.need] at hneed
        split_ifs at hneed with hall
        · have hπT : π ∉ T := by
            intro hπT
            obtain ⟨-, -, -, m, hm, hπm⟩ := hT π hπT
            simp only [List.all_eq_true, beq_iff_eq] at hall
            have : π ∣ Nat.gcd m π := Nat.dvd_gcd hπm (dvd_refl π)
            rw [hall m hm] at this
            exact H.hπ.one_lt.ne' (Nat.dvd_one.mp this)
          rw [erase_eq_of_notMem hπT] at hC
          omega
        · omega

private theorem fastCaseOk_eq_parents {c : T2.FastCert} {k : T2.FastCase} {ps : List ℕ}
    (hk : T2.fastCaseOk c k = some ps) : ps = k.steps.map (·.parent) := by
  unfold T2.fastCaseOk at hk
  cases hs : T2.fastStepsAux c.r k.special (T2.fastProvenAll c) k.steps [] with
  | none => simp [hs] at hk
  | some ps' =>
    simp only [hs] at hk
    cases hc : T2.fastCountedAux c ps' k.counted [] 0 with
    | none => simp [hc] at hk
    | some st =>
      simp only [hc] at hk
      split_ifs at hk
      simp only [Option.some.injEq] at hk
      subst hk
      simpa using fastStepsAux_parents c.r k.special (T2.fastProvenAll c) k.steps [] ps' hs

/-- Unconditional pure-kernel soundness for `T2.FastCert`: uses `Opn.notSpecial_of_prime`
for every odd prime `r ≥ 3` (both `r ≡ 1` and `r ≡ 3 (mod 4)`). -/
theorem fastCert_sound (c : T2.FastCert)
    (hhead : T2.fastHeadOk c = true)
    (hprimes : ∀ i, i < c.primes.length → T2.fastPrimeAt c i = true)
    (hphi : ∀ i, i < c.phiPairs.size → T2.fastPhiAt c i = true)
    (hw2 : ∀ i, i < c.w2Indices.size → T2.fastW2At c i = true)
    (hcases : ∀ j, j < c.cases.length → T2.fastCaseAt c j = true)
    (howed : T2.fastOwedOk c = true) :
    ¬ ∃ N : ℕ, Odd N ∧ N.Perfect ∧ EqualExponents c.r N := by
  rintro ⟨N, hN, hperf, π, hπ, hexp⟩
  unfold T2.fastHeadOk at hhead
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hhead
  obtain ⟨⟨hr3, hrodd⟩, htrial⟩ := hhead
  have hr := T2.trialPrime_sound htrial
  have heven : ∀ q, q.Prime → q ∣ N → q ≠ π → Even (N.factorization q) := by
    intro q hq hqN hqπ
    rw [hexp q hq hqN hqπ]
    exact ⟨(c.r - 1) / 2, by omega⟩
  obtain ⟨hπN, hπodd, hπ4, hhalf⟩ := special_prime hN hperf hπ heven
  have hrπ : c.r ≠ π := by
    intro hrπ'
    refine notSpecial_of_prime hr hr3 N hN hperf (fun q hq hqN => ?_) (hrπ' ▸ hπodd)
    by_cases hqπ : q = π
    · exact Or.inl (hqπ ▸ hπodd)
    · exact Or.inr (hexp q hq hqN hqπ)
  have hrN := r_dvd hN hperf hπ hr hr3 hexp
  have H : Hyp N π c.r := ⟨hN, hperf, hπ, hr, hr3, hrodd, hexp, hrN, hrπ, hhalf⟩
  have hP : T2.provenPrimes c.primes [] = some (T2.fastProvenAll c) := by
    have := T2.provenPrimes_eq c.primes [] (fun i hi => by
      have hp := hprimes i hi
      simp only [T2.fastPrimeAt, List.getElem?_eq_getElem hi] at hp
      simpa [T2.fastProvenUpTo] using hp)
    simpa [T2.fastProvenAll] using this
  have hpr := provenPrimes_nil_prime hP
  have hall : ∀ k ∈ c.cases, (T2.fastCaseOk c k).isSome = true := by
    intro k hk
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk
    have hc := hcases j hj
    simp only [T2.fastCaseAt, List.getElem?_eq_getElem hj] at hc
    exact hc
  unfold T2.fastOwedOk at howed
  cases hmain : c.cases.filter (fun k => k.special.isNone) with
  | nil =>
    rw [hmain] at howed
    simp at howed
  | cons k0 rest =>
    rw [hmain] at howed
    have hk0f : k0 ∈ c.cases.filter (fun k => k.special.isNone) := by
      rw [hmain]; simp
    have hk0_mem : k0 ∈ c.cases := (List.mem_filter.mp hk0f).1
    have hk0sp : k0.special = none := by
      simpa using (List.mem_filter.mp hk0f).2
    obtain ⟨ps0, hps0⟩ := Option.isSome_iff_exists.mp (hall k0 hk0_mem)
    have hps0_eq := fastCaseOk_eq_parents hps0
    simp only [List.all_eq_true] at howed
    by_cases hπps : π ∈ ps0
    · have hπmap : π ∈ k0.steps.map (·.parent) := hps0_eq ▸ hπps
      have hw := howed π hπmap
      have hπr : π ≠ c.r := fun e => hrπ e.symm
      simp [hπ4, hπr] at hw
      obtain ⟨k, hk, hks⟩ := hw
      obtain ⟨ps, hps⟩ := Option.isSome_iff_exists.mp (hall k hk)
      exact fastCase_false H hpr hphi hw2 hps (Or.inr hks)
    · exact fastCase_false H hpr hphi hw2 hps0 (Or.inl ⟨hk0sp, hπps⟩)

end Opn
