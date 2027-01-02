# Odd Perfect Numbers: Equal Non-Special Exponents for Every Odd Prime `3 ≤ r ≤ 167`

Companion paper, verification archive, and prior-work search logs: https://mathdiscoveries.org/results/odd-perfect-equal-exponents.

Pure-kernel Lean 4 (`v4.35.0`) + Mathlib formalization ruling out
odd perfect numbers $N = \pi^\alpha q_1^{r-1} \cdots q_t^{r-1}$ with equal
non-special exponents $r - 1$ (`2β = r - 1`) for **every odd prime
$3 \le r \le 167$** (all 38 odd primes, $1 \le \beta \le 83$), together with
Theorem 1 of the companion paper (implied by Kanold's 1941 congruence): for
every odd prime $r \ge 3$, in an odd perfect number whose prime exponents are
each odd or equal to $r - 1$, the prime $r$ does not have an odd exponent, so
$r$ is not the special prime of a number of this shape (`notSpecial_of_prime`).

This covers all 9 classical prime cases through $r = 37$
(Steuerwald 1937, Kanold 1941, McDaniel 1970, Hagis–McDaniel 1972,
McDaniel–Hagis 1975, Cohen–Williams 1985), proved again here, and all 29 other
odd prime cases through $r = 167$, among them all five cases
$\beta \in \{9, 15, 20, 21, 23\}$ ($r \in \{19, 31, 41, 43, 47\}$) that
Cohen and Williams (1985) attempted without success, $r \in \{53, 59, 61, 67, 71, 73, 79, 83\}$
(Theorem 2), and all 16 upper-range primes $89 \le r \le 167$ (Theorem 3),
verified unconditionally in the Lean 4 kernel via deduplicated `FastCert`
certificates (`Opn/FastCheck.lean`, `Opn/FastSound.lean`, `Opn/PowerWitnessTable.lean`,
and `Opn/Ext167/`). Odd primes $r \ge 173$ remain open.

Main results: 3 of 3 numbered paper theorems proved unconditionally in pure-kernel Lean 4 (4 claims tagged `is_main` in `Opn/fidelity.json`, counting the three numbered theorems plus the separately compared unified corollary `no_odd_perfect_equal_exponents_all_primes_le_167` combining Theorems 2 and 3), with the prime-parameter hypotheses of Theorems 2 and 3 witnessed as inhabited in `Opn/Sanity.lean` (`r = 79` and `r = 89`; separate examples `perfect_six`, `equalExponents_3_2205`, and `equalExponents_19_1937102445` witness perfectness and equal exponents in different numbers), while the satisfiability of Theorem 1's odd-perfect-number hypotheses remains conditional on a counterexample to `OpnChallenge.NoOddPerfectOddOrEqualPrimePred`, which remains open (all selected for Palomar Comparator checking — verification runs in the Palomar submission pipeline after submission: Theorem 1, Theorem 2 across all 22 odd primes `3 ≤ r ≤ 83`, Theorem 3 across all 16 odd primes `89 ≤ r ≤ 167`, and their separately selected unified corollary across all 38 odd primes `3 ≤ r ≤ 167`; 0 certificate-only; 0 written-only; 3,822 explicitly listed public theorems and lemmas verified in `Opn/Verify.lean`). Abstract claims: 3 of 3 in pure-kernel Lean 4.

## Build & Verify

```bash
lake build Challenge Solution Opn
lake env lean Opn/Verify.lean
lake env lean Opn/Sanity.lean
```

Palomar Comparator checking (`Challenge.lean` against `Solution.lean` via `comparator.json`) is not bundled as a local `lake` command in this repository's `lakefile`; it runs automatically in the pinned Palomar preflight workflow (`.github/workflows/palomar-preflight.yml`) or against a separate Palomar Comparator installation.

Verification digests: in `Opn/fidelity.json` and `Opn/receipt.json`, the field `sources_sha256` (`41b7c2bbab2cbcd940e919b3c6a7247bb39155b89819ae71f0fb34ce82de83da`) is the aggregate SHA-256 over the `239` tracked Lean source files listed in `per_file_sha256`, not a digest of `sources/statements.md`. The shipped informal statement transcription `sources/statements.md` has verified SHA-256 `0266d99b22ff3ad24250ddc3f38a8a47562e80bba39985bdd44d75786a05191a` (note that `Opn/receipt.json` records only the pre-export path `source_doc: lean/sources/statements.md` without a separate file digest).

## Disclosure & License

Generated and checked by AI systems. No human mathematician has yet refereed the proof. Independent mechanical Lean checking and automated editorial review run through the Palomar submission pipeline after submission. Licensed under Apache-2.0.

## Prior Work and Antecedents

- **Graeme L. Cohen and R. J. Williams**, *"Extensions of some results concerning odd perfect numbers"* (`https://doi.org/10.1080/00150517.1985.12429857`) — Excludes beta = 6, 8, 11, 14, 18 (including prime cases r = 13, 17, 23, 29, 37 independently proved here), states Kanold's (1941) fact p != r (proved for all odd primes r >= 3 in notSpecial_of_prime), and describes unsuccessful attempts at beta = 9, 15, 20, 21, 23 (r = 19, 31, 41, 43, 47, treated in Theorem 2 of the companion paper). The companion paper reports reading it in full (pp. 70-76).
- **Wayne L. McDaniel and Peter Hagis Jr.**, *"Some results concerning the non-existence of odd perfect numbers of the form p^alpha M^{2beta}"* (`https://doi.org/10.1080/00150517.1975.12430680`) — Excludes beta = 5, 12, 17, 24, 62 (including prime case r = 11 independently proved here), following Steuerwald (1937, beta = 1), Kanold (1941, beta = 2), and Hagis and McDaniel (1972, beta = 3). The companion paper reports reading it in full (pp. 25-28).
- **Patrick A. Brown**, *"More on the Nonexistence of Odd Perfect Numbers of a Certain Form"* (`https://arxiv.org/abs/1512.01270`) — Excludes beta = 2 (mod 5) (following Fletcher-Nielsen-Ochem 2012), consulted in the prior-work check alongside Yamada (arXiv:2312.17059) and Gallardo-Rahavandrainy (arXiv:2304.04109). Read in full (pp. 1-9).
- **Tomohiro Yamada**, *"Odd perfect numbers of a special form"* (`https://doi.org/10.4064/cm103-2-13`) — Lemma 3.1 (p. 305) gives the prime-power form of the counting bound for non-special primes congruent to 1 mod r. Read in full (pp. 303-307).
- **Tomohiro Yamada**, *"On a theorem of Kanold on odd perfect numbers"* (`https://arxiv.org/abs/2312.17059`) — Improves Kanold's fourth-power divisibility to t^5 | N for a common divisor t of all 2 beta_i + 1 (Theorem 1); published in Indian J. Pure Appl. Math. 56 (2025), 1278-1284. Read in full (arXiv v2, pp. 1-8).
- **Hans-Joachim Kanold**, *"Untersuchungen über ungerade vollkommene Zahlen"* (`https://doi.org/10.1515/crll.1941.183.98`) — Section IV proves the congruence pi = 1 (mod r) for the special prime when every non-special exponent plus one is a positive power of the same prime r, which implies Theorem 1 of the companion paper (notSpecial_of_prime), and excludes the case in which every non-special exponent is 4 (r = 5). Both are proved here independently (notSpecial_of_prime by a congruence for the divisor sum). The companion paper reports reading it in full (pp. 98-109).
- **R. Steuerwald**, *"Verschärfung einer notwendigen Bedingung für die Existenz einer ungeraden vollkommenen Zahl"* (S.-B. Bayer. Akad. Wiss. (1937), 69-72) — Its condition, that at least one ordinary exponent be at least four, excludes the case r = 3, which is proved here independently. The companion paper reports reading it in full (pp. 69-72).
- **Peter Hagis Jr. and Wayne L. McDaniel**, *"A new result concerning the structure of odd perfect numbers"* (`https://doi.org/10.1090/S0002-9939-1972-0292740-5`) — Excludes the case in which every non-special exponent is 6 (r = 7), which is proved here independently. The companion paper reports reading it in full (pp. 13-15).
- **Shi-Chao Chen and Hao Luo**, *"Odd multiperfect numbers"* (`https://arxiv.org/abs/1102.4396`) — Full text of arXiv:1102.4396v1 read (pp. 1-10; journal version not read). Corollary 3.2 Remark (p. 7) excludes the partial equal-exponent subcase with 5 among the non-special primes (5 not dividing 2*beta + 1), special prime congruent to 1 (mod 20), and special exponent congruent to 13 (mod 20).
- **Akira Toyohara, Ye Tao, and Siqiong Yao**, *"Every quasiperfect number has at least eight distinct prime factors"* (`https://arxiv.org/abs/2608.02066`) — Abstract and Sections 1-2 of arXiv:2608.02066v1 read; remaining computational sections not read. Background methodological precedent on finite case-elimination computations with Lean formalization for quasiperfect numbers (distinct from odd perfect numbers).
- **Pascal Ochem and Joshua Zelinsky**, *"On odd perfect numbers with exactly one even exponent greater than 2"* (`https://arxiv.org/abs/2607.19746`) — Full text read (arXiv v1, pp. 1-15). Theorem 1 (p. 1) proves that if all even exponents of an odd perfect number equal 2 except one notable exponent q >= 4, then 3^(23 * 10^9) divides N; distinct exponent regime from the uniform equal-exponent hypothesis H(r) proved here.

Note: Checksums printed in the paper or companion dossier identify the audited source files as of that document's build. `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from those digests to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, `source_sha256` is the pre-export source digest before reader-copy edits, and `dossier_sha256` records the pre-edit dossier digest for Lean files whose comments changed after the dossier was built while their Lean code stayed identical. Verification receipts and fidelity manifests (`receipt.json`, `fidelity.json`) are reissued on recertification and do not carry `dossier_sha256` entries in `READER_CHECKSUMS.json` (and appear there only when reader-copy sanitization modifies them), so their digests can differ from the printed ones.
- John Cowles, Ruben Gamboa, "Perfect Numbers in ACL2" ([arXiv:1509.06081](https://arxiv.org/abs/1509.06081)).
- **Tomohiro Yamada**, *"Odd perfect numbers of a special form"* ([arXiv:1706.09341](https://arxiv.org/abs/1706.09341))
- Aldi Nestor de Souza, "Where do odd perfect numbers live?" ([arXiv:1801.06182](https://arxiv.org/abs/1801.06182)).
- Joshua Zelinsky, "On the number of total prime factors of an odd perfect number" ([arXiv:1810.13063](https://arxiv.org/abs/1810.13063)).
- Sean Bibby, Pieter Vyncke, Joshua Zelinsky, "On the third largest prime divisor of an odd perfect number" ([arXiv:1908.09420](https://arxiv.org/abs/1908.09420)).
- Tomohiro Yamada, "Explicit sieve estimates and nonexistence of odd multiperfect numbers of a certain form" ([arXiv:2103.16936](https://arxiv.org/abs/2103.16936)).
- Pedro Caceres, Zeraoulia Rafik, "Iterating sum of power divisor function and New equivalence to the Riemann hypothesis" ([arXiv:2209.13010](https://arxiv.org/abs/2209.13010)).
- Pascal Wallisch, "Products of Geometric Sums and Prime Exponents in Odd Primitive Nondeficient Numbers" ([arXiv:2612.17714](https://arxiv.org/abs/2612.17714)).
- Simon Davis, "A Proof of the Odd Perfect Number Conjecture" ([arXiv:hep-th/0401052](https://arxiv.org/abs/hep-th/0401052)).
- Wayne L. McDaniel, "The non-existence of odd perfect numbers of a certain form" ([doi:10.1007/bf01220877](https://doi.org/10.1007/bf01220877)).
- R. J. Levit, "The non-existence of a certain type of odd perfect number" ([doi:10.1090/s0002-9904-1947-08810-8](https://doi.org/10.1090/s0002-9904-1947-08810-8)).
