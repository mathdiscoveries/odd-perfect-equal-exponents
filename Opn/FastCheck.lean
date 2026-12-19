/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.T2Check
public import Opn.PowerWitnessTable

/-!
Deduplicated, pure-GMP certificate checker (`FastCert`) for odd perfect number
equal-exponent exclusions (`r ≥ 3`).

Each large counted integer `m` is stored once in `vals : Array Nat`, each
unique cyclotomic divisibility `(q, idx)` is verified once via `O(log r)`
modular `phiMod`, and each unique weight-2 entry `vals[idx]` is verified once
via 8-bit-framed pure-GMP `pow2ModFast` (Fermat base-2 witness) together with
`notPerfectPowerMod` (pre-verified modular power-nonresidue table). Cases
reference verified entries by array index.
-/

@[expose] public section

namespace T2

/-- Single binary step of left-to-right base-2 modular exponentiation:
computes `(acc^2 * 2^bit) % m` without extra big-integer multiplication. -/
def pow2Step (m bit acc : Nat) : Nat :=
  let sq := acc * acc % m
  if bit = 1 then
    let d := sq + sq
    if m ≤ d then d - m else d
  else sq

/-- Left-to-right base-2 modular exponentiation processing 8 bits per frame
using pure GMP division and remainder (`/ 256`, `% 256`). -/
def pow2LR8 (m : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % m
  | fuel + 1, e =>
    if e = 0 then 1 % m
    else
      let h := pow2LR8 m fuel (e / 256)
      let d := e % 256
      let a1 := pow2Step m ((d / 128) % 2) h
      let a2 := pow2Step m ((d / 64) % 2) a1
      let a3 := pow2Step m ((d / 32) % 2) a2
      let a4 := pow2Step m ((d / 16) % 2) a3
      let a5 := pow2Step m ((d / 8) % 2) a4
      let a6 := pow2Step m ((d / 4) % 2) a5
      let a7 := pow2Step m ((d / 2) % 2) a6
      pow2Step m (d % 2) a7

/-- Computes `2 ^ e % m` using `pow2LR8`. -/
def pow2ModFast (e m : Nat) : Nat :=
  pow2LR8 m (Nat.log2 e / 8 + 2) e

/-- Binary doubling computation of `(q^n % m, (∑ i < n, q^i) % m)` in `O(log n)` steps. -/
def geomPowModAux (q m : Nat) : Nat → Nat → Nat × Nat
  | 0, _ => (1 % m, 0)
  | fuel + 1, n =>
    if n = 0 then (1 % m, 0)
    else
      let ps := geomPowModAux q m fuel (n / 2)
      let p2 := ps.1 * ps.1 % m
      let s2 := (ps.2 + ps.2 * ps.1) % m
      if n % 2 = 0 then (p2, s2)
      else (p2 * q % m, (s2 * q + 1) % m)

/-- Computes `(1 + q + ... + q^(r-1)) % m` in `O(log r)` modular steps. -/
def phiMod (r q m : Nat) : Nat :=
  (geomPowModAux (q % m) m (Nat.log2 r + 1) r).2

/-- A counted entry referencing `vals[idx]` by index, with direct pointers to
its pre-verified cyclotomic-divisibility entry (`phiIdx`) and weight-2 entry (`w2Idx`). -/
structure FastCounted where
  idx : Nat
  ofParent : Bool
  of : Nat
  count : Nat
  phiIdx : Nat
  w2Idx : Nat

structure FastCase where
  special : Option Nat
  steps : List Step
  counted : List FastCounted

structure FastCert where
  r : Nat
  primes : List PCert
  vals : Array Nat
  w2Indices : Array Nat
  phiPairs : Array (Nat × Nat)
  cases : List FastCase

/-- Checks `3 ≤ r`, `r` odd, and `trialPrime r`. -/
def fastHeadOk (c : FastCert) : Bool :=
  decide (3 ≤ c.r) && c.r % 2 == 1 && trialPrime c.r

/-- Primes proved by Pocklington certificates before index `i`. -/
def fastProvenUpTo (c : FastCert) (i : Nat) : List Nat :=
  ((c.primes.take i).map (·.n)).reverse

/-- All primes proved by Pocklington certificates in `c`. -/
def fastProvenAll (c : FastCert) : List Nat :=
  (c.primes.map (·.n)).reverse

/-- Part P_i: verify the `i`-th Pocklington certificate. -/
def fastPrimeAt (c : FastCert) (i : Nat) : Bool :=
  match c.primes[i]? with
  | some p => pCertOk (fastProvenUpTo c i) p
  | none => false

/-- Part Φ_i: verify the `i`-th deduplicated `(q, idx)` cyclotomic divisibility. -/
def fastPhiAt (c : FastCert) (i : Nat) : Bool :=
  match c.phiPairs[i]? with
  | some (q, idx) =>
    match c.vals[idx]? with
    | some m => decide (2 ≤ m) && phiMod c.r q m == 0 && m % c.r != 0
    | none => false
  | none => false

/-- Part W_i: verify the `i`-th deduplicated weight-2 composite non-prime-power. -/
def fastW2At (c : FastCert) (i : Nat) : Bool :=
  match c.w2Indices[i]? with
  | some idx =>
    match c.vals[idx]? with
    | some m => decide (2 ≤ m) && pow2ModFast (m - 1) m != 1 && notPerfectPowerMod c.r m
    | none => false
  | none => false

/-- Fast `whyOk` using `O(log r)` modular `phiMod` instead of unreduced `phi`. -/
def fastWhyOk (r : Nat) (special : Option Nat) (parents : List Nat) (q : Nat) :
    Why → Bool
  | .r => q == r
  | .half => match special with
    | some p => ((p + 1) / 2) % q == 0
    | none => false
  | .phiOf x => parents.contains x && phiMod r x q == 0

/-- Step verification for `FastCert`. -/
def fastStepsAux (r : Nat) (special : Option Nat) (proven : List Nat) :
    List Step → List Nat → Option (List Nat)
  | [], parents => some parents
  | s :: ss, parents =>
    if decide (2 ≤ s.parent) && primeOk proven s.parent
        && special != some s.parent
        && fastWhyOk r special parents s.parent s.why
        && !parents.contains s.parent
    then fastStepsAux r special proven ss (parents ++ [s.parent]) else none

/-- Counted item verification using O(1) index references into `vals`, `phiPairs`, and `w2Indices`. -/
def fastCountedItemOk (c : FastCert) (parents : List Nat) (x : FastCounted) : Option Nat :=
  match c.vals[x.idx]? with
  | none => none
  | some m =>
    let srcOk :=
      if x.ofParent then
        decide (2 ≤ m) && parents.contains m && m % c.r == 1
      else
        parents.contains x.of &&
        match c.phiPairs[x.phiIdx]? with
        | some (q, idx) => q == x.of && idx == x.idx
        | none => false
    let wtOk :=
      if x.count == 2 then
        !x.ofParent &&
        match c.w2Indices[x.w2Idx]? with
        | some idx => idx == x.idx
        | none => false
      else x.count == 1
    if srcOk && wtOk then some m else none

/-- Counted list verification for one case of `FastCert`. -/
def fastCountedAux (c : FastCert) (parents : List Nat) :
    List FastCounted → List Nat → Nat → Option (List Nat × Nat)
  | [], seen, total => some (seen, total)
  | x :: xs, seen, total =>
    match fastCountedItemOk c parents x with
    | none => none
    | some m =>
      if seen.all (fun o => Nat.gcd m o == 1)
      then fastCountedAux c parents xs (m :: seen) (total + x.count)
      else none

/-- Full check of one case `k` of `FastCert`. -/
def fastCaseOk (c : FastCert) (k : FastCase) : Option (List Nat) :=
  match fastStepsAux c.r k.special (fastProvenAll c) k.steps [] with
  | none => none
  | some parents =>
    match fastCountedAux c parents k.counted [] 0 with
    | none => none
    | some (seen, total) =>
      if need c.r k.special seen ≤ total then some parents else none

/-- Check case `j` of `c` succeeds and matches its step-parent list. -/
def fastCaseAt (c : FastCert) (j : Nat) : Bool :=
  match c.cases[j]? with
  | some k => (fastCaseOk c k).isSome
  | none => false

/-- Check owed special-prime cases on the main (`special = none`) case. -/
def fastOwedOk (c : FastCert) : Bool :=
  match c.cases.filter (fun k => k.special.isNone) with
  | k :: _ =>
    (k.steps.map (·.parent)).all (fun q =>
      !(q % 4 == 1 && q != c.r) || (c.cases.filterMap (·.special)).contains q)
  | [] => false

/-- Check `f i = true` for every `lo ≤ i < lo + len`. -/
def allRange (f : Nat → Bool) : Nat → Nat → Bool
  | _, 0 => true
  | lo, len + 1 => f lo && allRange f (lo + 1) len

theorem allRange_spec (f : Nat → Bool) (lo len : Nat)
    (h : allRange f lo len = true) (i : Nat) (h1 : lo ≤ i) (h2 : i < lo + len) :
    f i = true := by
  induction len generalizing lo with
  | zero => omega
  | succ n ih =>
    rw [allRange, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (lo + 1) h.2 (by omega) (by omega)

end T2
