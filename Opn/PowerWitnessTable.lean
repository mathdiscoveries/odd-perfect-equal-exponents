/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Opn.Parts
public import Opn.Roots
public import Mathlib.FieldTheory.Finite.Basic

/-!
Pre-verified modular power-nonresidue witness table for all prime exponents
`2 ≤ k ≤ 3607`, proving in pure-kernel Lean 4 that a candidate integer `m`
whose prime divisors all satisfy `p ≥ 2 * r + 1` cannot be a prime power `p ^ e`
(`e ≥ 2`).
-/

@[expose] public section

namespace T2

/-- First half of the prime exponent witness table (`2 ≤ k ≤ 1601`). -/
def primeWitnessList1 : List (Nat × List Nat) := [
  (2, [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]),
  (3, [7, 13, 19, 31, 37, 43, 61, 67]),
  (5, [11, 31, 41, 61, 71]),
  (7, [29, 43, 71, 113, 127]),
  (11, [23, 67, 89, 199]),
  (13, [53, 79, 131, 157, 313, 443]),
  (17, [103, 137, 239, 307, 443]),
  (19, [191, 229, 419]),
  (23, [47, 139, 277, 461, 599]),
  (29, [59, 233, 349]),
  (31, [311, 373, 683]),
  (37, [149, 223, 593, 1259]),
  (41, [83, 739]),
  (43, [173, 431, 947]),
  (47, [283, 659, 941]),
  (53, [107, 743, 1061]),
  (59, [709, 827]),
  (61, [367, 733]),
  (67, [269, 1609, 1877]),
  (71, [569, 853, 1279]),
  (73, [293, 439, 877]),
  (79, [317, 1423]),
  (83, [167, 499, 997, 1163]),
  (89, [179, 1069, 2137]),
  (97, [389, 971]),
  (101, [607, 809]),
  (103, [619, 1031, 1237]),
  (107, [643, 857]),
  (109, [1091, 2399]),
  (113, [227, 1583]),
  (127, [509, 2287]),
  (131, [263, 787]),
  (137, [823, 1097]),
  (139, [557, 1669]),
  (149, [1193, 1789, 2087]),
  (151, [907, 1511]),
  (157, [1571, 3769]),
  (163, [653, 2609]),
  (167, [2339, 5011, 7349]),
  (173, [347, 1039]),
  (179, [359, 1433]),
  (181, [1087, 1811, 2897]),
  (191, [383, 2293]),
  (193, [773, 1931]),
  (197, [3547, 4729]),
  (199, [797, 2389]),
  (211, [2111, 4643]),
  (223, [2677, 6691]),
  (227, [5449, 5903]),
  (229, [2749, 5039]),
  (233, [467, 1399]),
  (239, [479, 1913]),
  (241, [1447, 2411]),
  (251, [503, 4519]),
  (257, [1543, 9767]),
  (263, [1579, 5261]),
  (269, [2153, 3229]),
  (271, [1627, 2711]),
  (277, [1109, 1663]),
  (281, [563, 3373]),
  (283, [1699, 6793]),
  (293, [587, 1759]),
  (307, [1229, 5527]),
  (311, [1867, 3733]),
  (313, [1879, 5009]),
  (317, [8243, 9511]),
  (331, [1987, 5297]),
  (337, [3371, 5393]),
  (347, [2083, 2777]),
  (349, [3491, 8377]),
  (353, [4943, 14827]),
  (359, [719, 10771]),
  (367, [2203, 3671]),
  (373, [1493, 2239]),
  (379, [4549, 6823]),
  (383, [4597, 11491]),
  (389, [9337, 14783]),
  (397, [2383, 6353]),
  (401, [3209, 4813]),
  (409, [1637, 4091]),
  (419, [839, 5867]),
  (421, [4211, 6737]),
  (431, [863, 3449]),
  (433, [1733]),
  (439, [4391]),
  (443, [887, 2659]),
  (449, [3593, 6287]),
  (457, [13711]),
  (461, [2767]),
  (463, [5557, 11113]),
  (467, [2803, 9341]),
  (479, [3833, 5749]),
  (487, [1949, 4871]),
  (491, [983, 3929]),
  (499, [1997, 10979]),
  (503, [3019, 6037]),
  (509, [1019, 4073]),
  (521, [16673, 18757]),
  (523, [5231]),
  (541, [9739]),
  (547, [5471]),
  (557, [3343]),
  (563, [7883]),
  (569, [6829, 10243]),
  (571, [5711]),
  (577, [2309, 3463]),
  (587, [8219]),
  (593, [1187, 3559]),
  (599, [4793]),
  (601, [3607]),
  (607, [3643]),
  (613, [6131, 13487]),
  (617, [4937]),
  (619, [2477, 13619]),
  (631, [6311]),
  (641, [1283]),
  (643, [7717]),
  (647, [9059, 12941]),
  (653, [1307]),
  (659, [1319]),
  (661, [3967]),
  (673, [2693, 24229]),
  (677, [5417, 9479]),
  (683, [1367, 4099]),
  (691, [6911]),
  (701, [12619]),
  (709, [2837]),
  (719, [1439]),
  (727, [2909]),
  (733, [7331]),
  (739, [2957]),
  (743, [1487]),
  (751, [4507]),
  (757, [12113]),
  (761, [1523]),
  (769, [7691]),
  (773, [4639]),
  (787, [4723]),
  (797, [4783]),
  (809, [1619]),
  (811, [8111]),
  (821, [6569]),
  (823, [8231]),
  (827, [11579]),
  (829, [8291]),
  (839, [10069]),
  (853, [3413]),
  (857, [6857]),
  (859, [18899]),
  (863, [5179]),
  (877, [14033]),
  (881, [15859]),
  (883, [3533]),
  (887, [5323]),
  (907, [5443]),
  (911, [1823]),
  (919, [3677]),
  (929, [7433]),
  (937, [5623]),
  (941, [5647]),
  (947, [5683]),
  (953, [1907]),
  (967, [15473]),
  (971, [5827]),
  (977, [7817]),
  (983, [13763]),
  (991, [17839]),
  (997, [3989]),
  (1009, [10091]),
  (1013, [2027]),
  (1019, [2039]),
  (1021, [10211]),
  (1031, [2063]),
  (1033, [4133]),
  (1039, [4157]),
  (1049, [2099]),
  (1051, [12613]),
  (1061, [6367]),
  (1063, [4253]),
  (1069, [10691]),
  (1087, [4349]),
  (1091, [6547]),
  (1093, [4373]),
  (1097, [15359]),
  (1103, [2207]),
  (1109, [13309]),
  (1117, [6703]),
  (1123, [4493]),
  (1129, [4517]),
  (1151, [6907]),
  (1153, [25367]),
  (1163, [37217]),
  (1171, [7027]),
  (1181, [14173]),
  (1187, [9497]),
  (1193, [7159]),
  (1201, [7207]),
  (1213, [14557]),
  (1217, [29209]),
  (1223, [2447]),
  (1229, [2459]),
  (1231, [19697]),
  (1237, [19793]),
  (1249, [12491]),
  (1259, [17627]),
  (1277, [25541]),
  (1279, [12791]),
  (1283, [7699]),
  (1289, [2579]),
  (1291, [12911]),
  (1297, [5189]),
  (1301, [26021]),
  (1303, [20849]),
  (1307, [10457]),
  (1319, [23743]),
  (1321, [7927]),
  (1327, [5309]),
  (1361, [8167]),
  (1367, [10937]),
  (1373, [16477]),
  (1381, [8287]),
  (1399, [25183]),
  (1409, [2819]),
  (1423, [5693]),
  (1427, [8563]),
  (1429, [5717]),
  (1433, [8599]),
  (1439, [2879]),
  (1447, [34729]),
  (1451, [2903]),
  (1453, [5813]),
  (1459, [14591]),
  (1471, [23537]),
  (1481, [2963]),
  (1483, [14831]),
  (1487, [8923]),
  (1489, [14891]),
  (1493, [20903]),
  (1499, [2999]),
  (1511, [3023]),
  (1523, [21323]),
  (1531, [9187]),
  (1543, [6173]),
  (1549, [6197]),
  (1553, [9319]),
  (1559, [3119]),
  (1567, [6269]),
  (1571, [12569]),
  (1579, [6317]),
  (1583, [3167]),
  (1597, [6389]),
  (1601, [3203])
]

/-- Second half of the prime exponent witness table (`1607 ≤ k ≤ 3607`). -/
def primeWitnessList2 : List (Nat × List Nat) := [
  (1607, [9643]),
  (1609, [16091]),
  (1613, [9679]),
  (1619, [12953]),
  (1621, [29179]),
  (1627, [29287]),
  (1637, [62207]),
  (1657, [26513]),
  (1663, [6653]),
  (1667, [13337]),
  (1669, [16691]),
  (1693, [10159]),
  (1697, [13577]),
  (1699, [20389]),
  (1709, [20509]),
  (1721, [34421]),
  (1723, [17231]),
  (1733, [3467]),
  (1741, [38303]),
  (1747, [17471]),
  (1753, [7013]),
  (1759, [31663]),
  (1777, [7109]),
  (1783, [21397]),
  (1787, [10723]),
  (1789, [17891]),
  (1801, [21613]),
  (1811, [3623]),
  (1823, [10939]),
  (1831, [10987]),
  (1847, [11083]),
  (1861, [74441]),
  (1867, [18671]),
  (1871, [14969]),
  (1873, [11239]),
  (1877, [15017]),
  (1879, [7517]),
  (1889, [3779]),
  (1901, [3803]),
  (1907, [11443]),
  (1913, [26783]),
  (1931, [3863]),
  (1933, [23197]),
  (1949, [35083]),
  (1951, [42923]),
  (1973, [3947]),
  (1979, [39581]),
  (1987, [7949]),
  (1993, [11959]),
  (1997, [87869]),
  (1999, [19991]),
  (2003, [4007]),
  (2011, [24133]),
  (2017, [8069]),
  (2027, [12163]),
  (2029, [8117, 36523]),
  (2039, [4079]),
  (2053, [94439]),
  (2063, [4127]),
  (2069, [4139]),
  (2081, [12487]),
  (2083, [33329]),
  (2087, [37567]),
  (2089, [45959]),
  (2099, [25189]),
  (2111, [16889]),
  (2113, [25357]),
  (2129, [4259]),
  (2131, [59669]),
  (2137, [12823]),
  (2141, [4283]),
  (2143, [8573]),
  (2153, [12919]),
  (2161, [12967]),
  (2179, [47939]),
  (2203, [13219]),
  (2207, [17657]),
  (2213, [26557]),
  (2221, [13327]),
  (2237, [31319]),
  (2239, [22391]),
  (2243, [71777]),
  (2251, [22511]),
  (2267, [45341]),
  (2269, [22691]),
  (2273, [4547]),
  (2281, [13687]),
  (2287, [13723]),
  (2293, [9173]),
  (2297, [32159]),
  (2309, [32327]),
  (2311, [27733]),
  (2333, [13999]),
  (2339, [4679]),
  (2341, [42139]),
  (2347, [14083]),
  (2351, [4703]),
  (2357, [14143]),
  (2371, [52163]),
  (2377, [42787]),
  (2381, [28573]),
  (2383, [9533]),
  (2389, [28669]),
  (2393, [4787]),
  (2399, [4799]),
  (2411, [19289]),
  (2417, [14503]),
  (2423, [29077]),
  (2437, [9749]),
  (2441, [48821]),
  (2447, [14683]),
  (2459, [4919]),
  (2467, [24671]),
  (2473, [39569]),
  (2477, [34679]),
  (2503, [25031]),
  (2521, [30253]),
  (2531, [15187]),
  (2539, [25391]),
  (2543, [5087]),
  (2549, [5099]),
  (2551, [15307]),
  (2557, [46027]),
  (2579, [30949]),
  (2591, [46639]),
  (2593, [15559]),
  (2609, [20873]),
  (2617, [26171]),
  (2621, [15727]),
  (2633, [94789]),
  (2647, [10589]),
  (2657, [37199]),
  (2659, [26591]),
  (2663, [31957]),
  (2671, [26711]),
  (2677, [10709]),
  (2683, [10733]),
  (2687, [37619]),
  (2689, [26891]),
  (2693, [5387]),
  (2699, [5399]),
  (2707, [43313]),
  (2711, [16267]),
  (2713, [10853]),
  (2719, [27191]),
  (2729, [32749]),
  (2731, [60083, 81931]),
  (2741, [5483]),
  (2749, [82471]),
  (2753, [5507]),
  (2767, [11069]),
  (2777, [55541]),
  (2789, [33469]),
  (2791, [16747]),
  (2797, [44753]),
  (2801, [22409]),
  (2803, [11213]),
  (2819, [5639]),
  (2833, [33997]),
  (2837, [22697]),
  (2843, [90977]),
  (2851, [17107]),
  (2857, [28571]),
  (2861, [17167]),
  (2879, [34549]),
  (2887, [11549]),
  (2897, [17383]),
  (2903, [5807]),
  (2909, [52363]),
  (2917, [70009]),
  (2927, [23417]),
  (2939, [5879]),
  (2953, [11813]),
  (2957, [41399]),
  (2963, [5927]),
  (2969, [5939]),
  (2971, [17827]),
  (2999, [23993]),
  (3001, [30011]),
  (3011, [96353]),
  (3019, [36229]),
  (3023, [6047]),
  (3037, [12149]),
  (3041, [24329]),
  (3049, [12197]),
  (3061, [18367]),
  (3067, [12269]),
  (3079, [73897]),
  (3083, [36997]),
  (3089, [55603]),
  (3109, [12437]),
  (3119, [24953]),
  (3121, [49937]),
  (3137, [25097]),
  (3163, [12653]),
  (3167, [114013]),
  (3169, [95071]),
  (3181, [19087]),
  (3187, [50993]),
  (3191, [95731]),
  (3203, [19219]),
  (3209, [25673]),
  (3217, [51473]),
  (3221, [38653]),
  (3229, [12917]),
  (3251, [19507]),
  (3253, [32531]),
  (3257, [19543]),
  (3259, [13037]),
  (3271, [71963]),
  (3299, [6599]),
  (3301, [52817]),
  (3307, [13229]),
  (3313, [99391]),
  (3319, [33191]),
  (3323, [39877]),
  (3329, [6659]),
  (3331, [33311]),
  (3343, [73547]),
  (3347, [26777]),
  (3359, [6719]),
  (3361, [53777]),
  (3371, [60679]),
  (3373, [80953]),
  (3389, [6779]),
  (3391, [20347]),
  (3407, [20443]),
  (3413, [6827]),
  (3433, [20599]),
  (3449, [6899]),
  (3457, [13829]),
  (3461, [27689]),
  (3463, [34631]),
  (3467, [27737]),
  (3469, [13877]),
  (3491, [6983]),
  (3499, [13997]),
  (3511, [21067]),
  (3517, [35171]),
  (3527, [21163]),
  (3529, [35291]),
  (3533, [42397]),
  (3539, [7079]),
  (3541, [21247]),
  (3547, [21283]),
  (3557, [85369]),
  (3559, [35591]),
  (3571, [42853]),
  (3581, [21487]),
  (3583, [21499]),
  (3593, [7187]),
  (3607, [57713])
]

/-- Combined prime exponent table up to `3607`, each paired with small primes `w ≡ 1 (mod k)`. -/
def primeWitnessList : List (Nat × List Nat) :=
  primeWitnessList1 ++ primeWitnessList2

/-- Check that every table entry has `2 ≤ k` and every `w` passes `trialPrime` with `k ∣ (w - 1)`. -/
def witnessListValid (l : List (Nat × List Nat)) : Bool :=
  l.all fun kw =>
    decide (2 ≤ kw.1) && kw.2.all fun w =>
      trialPrime w && (w - 1) % kw.1 == 0

theorem primeWitnessList1_valid : witnessListValid primeWitnessList1 = true := by
  decide +kernel

theorem primeWitnessList2_valid : witnessListValid primeWitnessList2 = true := by
  decide +kernel

theorem primeWitnessList_valid : witnessListValid primeWitnessList = true := by
  unfold witnessListValid primeWitnessList
  rw [List.all_append, Bool.and_eq_true]
  exact ⟨primeWitnessList1_valid, primeWitnessList2_valid⟩

/-- Check that every prime `k` with `lo ≤ k < lo + fuel` appears in `primeWitnessList`. -/
def witnessListCoversAux : Nat → Nat → Bool
  | 0, _ => true
  | fuel + 1, k =>
    (if trialPrime k then
      primeWitnessList1.any (fun kw => kw.1 == k) || primeWitnessList2.any (fun kw => kw.1 == k)
    else true)
      && witnessListCoversAux fuel (k + 1)

set_option maxRecDepth 16384 in
theorem primeWitnessList_covers : witnessListCoversAux 3606 2 = true := by
  decide +kernel

/-- Test that `m` is a `k`-th power nonresidue modulo at least one prime in `ws`. -/
def hasNonResidue (m k : Nat) (ws : List Nat) : Bool :=
  ws.any fun w => m % w != 0 && powMod (m % w) ((w - 1) / k) w != 1

/-- Fast modular non-power check for all prime exponents `k ≤ lim` in one table half. -/
def notPerfectPowerModAux (m lim : Nat) : List (Nat × List Nat) → Bool
  | [] => true
  | (k, ws) :: rest =>
    if k ≤ lim then hasNonResidue m k ws && notPerfectPowerModAux m lim rest
    else notPerfectPowerModAux m lim rest

/-- Modular non-power check across all prime exponents `2 ≤ k ≤ lim` (requires `lim ≤ 3607`). -/
def notPerfectPowerMod (r m : Nat) : Bool :=
  let d := Nat.log2 (2 * r + 1)
  let lim := Nat.log2 m / d + 1
  decide (1 ≤ d) && decide (lim ≤ 3607) &&
    notPerfectPowerModAux m lim primeWitnessList1 &&
    notPerfectPowerModAux m lim primeWitnessList2

theorem witnessListCoversAux_spec (fuel lo : Nat)
    (h : witnessListCoversAux fuel lo = true) (k : Nat)
    (hk_lo : lo ≤ k) (hk_hi : k < lo + fuel) (hkp : trialPrime k = true) :
    ∃ ws, (k, ws) ∈ primeWitnessList := by
  induction fuel generalizing lo with
  | zero => omega
  | succ n ih =>
    rw [witnessListCoversAux, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hk_lo with rfl | hlt
    · have h1 := h.1
      simp only [hkp, ↓reduceIte, Bool.or_eq_true, List.any_eq_true] at h1
      rcases h1 with ⟨⟨k', ws⟩, hmem, heq⟩ | ⟨⟨k', ws⟩, hmem, heq⟩
      · simp only [beq_iff_eq] at heq
        subst heq
        exact ⟨ws, List.mem_append_left _ hmem⟩
      · simp only [beq_iff_eq] at heq
        subst heq
        exact ⟨ws, List.mem_append_right _ hmem⟩
    · exact ih (lo + 1) h.2 (by omega) (by omega)

theorem notPerfectPowerModAux_spec (m lim : Nat) (l : List (Nat × List Nat))
    (h : notPerfectPowerModAux m lim l = true) {k : Nat} {ws : List Nat}
    (hmem : (k, ws) ∈ l) (hkle : k ≤ lim) :
    hasNonResidue m k ws = true := by
  induction l with
  | nil => simp at hmem
  | cons kw rest ih =>
    rcases kw with ⟨k', ws'⟩
    rw [notPerfectPowerModAux] at h
    rcases List.mem_cons.mp hmem with heq | htail
    · cases heq
      simp only [hkle, ↓reduceIte, Bool.and_eq_true] at h
      exact h.1
    · split_ifs at h
      · rw [Bool.and_eq_true] at h
        exact ih h.2 htail
      · exact ih h htail

theorem not_kth_pow_of_nonresidue {m k w : Nat} (hw : w.Prime) (hkdvd : k ∣ w - 1)
    (hmod : m % w ≠ 0) (hpow : powMod (m % w) ((w - 1) / k) w ≠ 1) :
    ∀ y : Nat, y ^ k ≠ m := by
  intro y hy
  subst hy
  have hndvd_m : ¬ w ∣ y ^ k := fun hd => hmod (Nat.mod_eq_zero_of_dvd hd)
  have hndvd_y : ¬ w ∣ y := fun hd => hndvd_m (hd.trans (dvd_pow_self y (by
    intro hk0; subst hk0; simp at hkdvd; have := hw.two_le; omega)))
  have hcop : Nat.Coprime y w := by
    rw [Nat.coprime_comm]
    exact (Nat.Prime.coprime_iff_not_dvd hw).mpr hndvd_y
  have htot : y ^ (w - 1) ≡ 1 [MOD w] := by
    have h1 := Nat.ModEq.pow_totient hcop
    rwa [Nat.totient_prime hw] at h1
  have hmul : k * ((w - 1) / k) = w - 1 := Nat.mul_div_cancel' hkdvd
  have h2 : (y ^ k) ^ ((w - 1) / k) ≡ 1 [MOD w] := by
    rw [← pow_mul, hmul]
    exact htot
  have h3 : (y ^ k % w) ^ ((w - 1) / k) ≡ (y ^ k) ^ ((w - 1) / k) [MOD w] :=
    (Nat.mod_modEq (y ^ k) w).pow _
  have h4 : (y ^ k % w) ^ ((w - 1) / k) % w = 1 % w := h3.trans h2
  rw [powMod_eq] at hpow
  rw [Nat.mod_eq_of_lt hw.one_lt] at h4
  exact hpow h4

/-- If every prime factor of `m` is `≥ 2 * r + 1` and `notPerfectPowerMod r m = true`,
then `m` is not a prime power `p ^ e` with `e ≥ 2`. -/
theorem not_prime_pow_of_notPerfectPowerMod {r m : Nat}
    (hmin : ∀ p : Nat, p.Prime → p ∣ m → 2 * r + 1 ≤ p)
    (h : notPerfectPowerMod r m = true) :
    ∀ p e : Nat, p.Prime → 2 ≤ e → m ≠ p ^ e := by
  intro p e hp he hme
  unfold notPerfectPowerMod at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hd1, hlim_max⟩, haux1⟩, haux2⟩ := h
  have hpmin : 2 * r + 1 ≤ p := hmin p hp (hme ▸ dvd_pow_self p (by omega))
  set k := e.minFac with hk_def
  have hk : k.Prime := Nat.minFac_prime (by omega)
  obtain ⟨q, hq⟩ := Nat.minFac_dvd e
  have hq1 : 1 ≤ q := by
    by_contra hc
    have hq0 : q = 0 := by omega
    rw [hq0, mul_zero] at hq
    omega
  set y := p ^ q
  have hmy : y ^ k = m := by
    rw [hme, hq, mul_comm, pow_mul]
  have h2r_ge : 2 ^ Nat.log2 (2 * r + 1) ≤ 2 * r + 1 := Nat.log2_self_le (by omega)
  have hy_ge : 2 * r + 1 ≤ y := calc
    2 * r + 1 ≤ p := hpmin
    _ = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ q := Nat.pow_le_pow_right hp.one_le hq1
  have hpow_le : 2 ^ (Nat.log2 (2 * r + 1) * k) ≤ m := by
    calc 2 ^ (Nat.log2 (2 * r + 1) * k)
      _ = (2 ^ Nat.log2 (2 * r + 1)) ^ k := by rw [pow_mul]
      _ ≤ y ^ k := Nat.pow_le_pow_left (h2r_ge.trans hy_ge) k
      _ = m := hmy
  have hlt_m : m < 2 ^ (Nat.log2 m + 1) := Nat.lt_log2_self
  have hkd_le : Nat.log2 (2 * r + 1) * k ≤ Nat.log2 m := by
    by_contra hc
    have h1 : 2 ^ (Nat.log2 m + 1) ≤ 2 ^ (Nat.log2 (2 * r + 1) * k) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hk_le_div : k ≤ Nat.log2 m / Nat.log2 (2 * r + 1) := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < Nat.log2 (2 * r + 1))]
    rw [Nat.mul_comm]
    exact hkd_le
  have hk_le_lim : k ≤ Nat.log2 m / Nat.log2 (2 * r + 1) + 1 := by omega
  have hk_lt_small : k < SMALL := by
    have : SMALL = 1000000 := rfl
    omega
  have hkt : trialPrime k = true := trialPrime_of_prime hk hk_lt_small
  obtain ⟨ws, hmem⟩ := witnessListCoversAux_spec 3606 2 primeWitnessList_covers k hk.two_le (by omega) hkt
  have hnr : hasNonResidue m k ws = true := by
    rcases List.mem_append.mp hmem with h1 | h2
    · exact notPerfectPowerModAux_spec m _ primeWitnessList1 haux1 h1 hk_le_lim
    · exact notPerfectPowerModAux_spec m _ primeWitnessList2 haux2 h2 hk_le_lim
  unfold hasNonResidue at hnr
  rw [List.any_eq_true] at hnr
  obtain ⟨w, hwmem, hwcond⟩ := hnr
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hwcond
  have hvalid := primeWitnessList_valid
  unfold witnessListValid at hvalid
  rw [List.all_eq_true] at hvalid
  have hkw := hvalid (k, ws) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hkw
  obtain ⟨hw_tr, hw_dvd⟩ := hkw.2 w hwmem
  exact not_kth_pow_of_nonresidue (trialPrime_sound hw_tr) (Nat.dvd_of_mod_eq_zero hw_dvd) hwcond.1 hwcond.2 y hmy

end T2
