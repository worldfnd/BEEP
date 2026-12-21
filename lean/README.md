<!-- [AI-drafted (claude-opus-5-5), 2026-11-14, at the author's request: this README and the formalization of Theorem 5.3 (then Theorem 30), with BEEP.lean, check.sh, lakefile.toml and lean-toolchain; please review] -->
<!-- [AI-revised (claude-opus-5-5), 2026-11-16, at the author's request: the folder is copied from typst/lean of the repository random-domain-ligerito to lean/ of the repository BEEP; the paper's numbers are those of its numbering within sections (Theorem 30 is now Theorem 5.3, Lemma 33 is Lemma 5.5, Definitions 28, 29 and 32 are Definitions 5.1, 5.2 and 5.4), and the paths are those of the new repository; please review] -->
<!-- [AI-revised (claude-fable-5-2), 2026-11-16, at the author's request: the formalization of Theorem 3.4 is new, and this README describes both; please review] -->
<!-- [AI-revised (claude-fable-5-2), 2026-11-17, at the author's request: each formalization is now a folder of three files (definitions, statements, proofs), so that knowing what is proved only takes reading the definitions and the statements. This README is reorganized accordingly: the first section is new, each of the two sections on a theorem now has a part for each file, and the paper's numbers are those of November 17 (Definition 2.2, Lemmas 2.5 and 2.8, Construction 4.5, Theorem 4.6, Remark 5.6). The sections on the differences with the paper and the earlier records of the checks are the previous text; please review] -->
<!-- [AI-revised (claude-fable-5-2), 2026-11-17, later, at the author's remark that the definitions spoke of a prover's strategy: `hits` takes the pair `(b₁, b₂)`; point 4 of the first list of differences, point 5 of the second, and the last record of the checks with its table are new; please review] -->

<!-- [AI-revised (claude-fable-5-2), 2026-12-09, at the author's request ("update the Lean formalization so it matches the new Section 3"): `BEEP/Scalar` now formalizes Section 3 of the paper as of December 8, 2026 (the agreement loss, linear claims and replies, the bad folding challenges of Definition 3.3, the two parts of Theorem 3.4, Lemma 3.13, Theorem 1.2 and the example of Remark 3.7). Rewritten in this README: the section on Theorem 3.4, and in the section on the checks the description of `check.sh`, the examples of `BEEP/Scalar`, the last three entries of the record and the instructions that follow them. Also new: the versions of Lean and Mathlib (v4.36.0, as in `lean-toolchain` and `lakefile.toml` since December 6), the sentence on `BEEP/IOP`; in the section "What to read", the first of the three reasons, the names of the first theorems of `BEEP/Scalar/Theorem.lean`, the two exceptions to the names `x_proof`, the date of the PDF and the paragraph on `θ` and `λ`; and in the section on Theorem 5.3 two references to `BEEP/Scalar` (Lemma 3.10 is now Lemma 3.12, and `BEEP/Scalar` no longer has `hits`). The rest of the section on Theorem 5.3 and the earlier entries of the record are the previous text; please review] -->

<!-- [AI-revised (claude-fable-5-2), 2026-12-16, at the author's request, which was to check that the Lean statements are those of the paper and to follow the definitions of the paper: `BEEP/Scalar/Defs.lean` now has the definitions of Section 3.1 of the paper as of December 16, 2026 (the proximity parameter `δ`, a set `D` of pairs of codewords, constraints and constrained codes, DEEP-MCA-bad challenges), `BEEP/Scalar/Theorem.lean` states Theorem 3.4, Lemmas 3.7, 3.8 and 3.12 and Theorem 1.2 with them, and the definitions of December 9 are now forms that only `BEEP/Scalar/Proof.lean` uses. In `BEEP/Affine` the definitions take the proximity parameter `δ` and have the names of the paper, the theorem is `affine_main`, and the definitions with an integer agreement threshold are forms of `BEEP/Affine/Proof.lean`. Rewritten in this README: the two sections on the theorems; in the section "What to read", the row of `Theorem.lean` in the table, the paragraph on the first theorems of `Theorem.lean`, the date of the PDF and the paragraph on `θ`; in the section on the checks, the numbers of theorems, the examples and the last entry of the record. The rest is the previous text; please review] -->

<!-- [AI-revised (claude-fable-5-2), 2026-12-16, later, at the author's request, which was to formalize Theorem 4.6: the folder `BEEP/Fold` is new (the definitions of Sections 2.4 and 4.1, Construction 4.3, and Theorem 4.6 with its two parts), and `BEEP/Scalar`, on which it builds, now takes the symbols of the code in any `F`-vector space and indexes a message by any finite type. New in this README: the section on Theorem 4.6; the examples for `BEEP/Fold`; and, at the end of the record of the checks, three entries with a second table. Rewritten: the title, the first table and the two paragraphs around it; in the section "What to read", the second reason, the paragraph on the first theorems of `Theorem.lean` and the commit of the PDF; in the section on Theorem 3.4, a fourth bullet on the versions of the files, the sentence after the one on `fold_challenge_le`, points 1 and 10 of the differences and the paragraph "Not formalized"; in the section on the checks, the four steps of `check.sh`, the first lines of the examples for `BEEP/Scalar`, the paragraph on the trivial list sizes, the entry of the record on the six files (one clause) and the instructions for Lake. The rest is the previous text; please review] -->

<!-- [AI-revised (claude-fable-5-2), 2026-12-18, at the author's request, which was to update the formalization after the changes to the main results of Section 4: `BEEP/Fold` now formalizes Construction 4.3 and Theorem 4.6 of the paper as of December 18, 2026 (commit `c77ddc0`), in which the construction is an IOR from `R_Ĉ` to `R_C` with a new oracle, queries and the batching of the linear claims before the folds, and the theorem has the errors `κ_pin`, `κ_query` and `κ_batch` and a last paragraph on two special cases. The statements of December 16 are unchanged: they are now the basic form of the last paragraph. Rewritten in this README: the section on Theorem 4.6; in the section "What to read", the paragraph on the first theorems of `Theorem.lean` and the sentence on the PDF; in the section on the checks, the numbers of theorems in steps 3 and 4, the examples for `BEEP/Fold`, and three new entries at the end of the record, with a third table. In the section on Theorem 3.4, the sentence after "`fold_challenge_le` is the error of the fold challenge" says again that Theorem 4.6 is formalized in `BEEP/Fold` (a merge had brought back its older text). The rest is the previous text; please review] -->
<!-- [AI-revised (claude-opus-5-5), 2026-12-21, at the author's request, which was to move this folder without `BEEP/IOP` into this repository: the paragraph on `BEEP/IOP` after the first table, step 2 of `check.sh` and the paragraph on `lake build`; `BEEP.lean` no longer imports `BEEP/IOP` and `lakefile.toml` no longer requires ArkLib; please review] -->

# Lean formalizations of Theorems 3.4, 4.6 and 5.3 of the BEEP paper

Lean 4 (v4.36.0) with Mathlib v4.36.0. There is one folder for each theorem. `BEEP/Fold` builds
on `BEEP/Scalar`, because the proof of Theorem 4.6 uses Theorem 3.4 for each of the codes that
it folds; `BEEP/Affine` depends on neither.

| paper (`../paper/main.typ`) | folder | namespace |
|---|---|---|
| Theorem 3.4 (label `t:main_thm`): folding challenges in `F`, any linear code | `BEEP/Scalar` | `BEEP.Scalar` |
| Theorem 4.6 (label `t:beep_soundness`): completeness and round-by-round knowledge soundness of Construction 4.3, the BEEP IOR | `BEEP/Fold` | `BEEP.Fold` |
| Theorem 5.3 (label `t:affine_main_0`): folding challenges `σ + τ X`, Reed-Solomon codes | `BEEP/Affine` | `BEEP.Affine` |

The folder `BEEP/IOP`, a separate development added on December 6, 2026 that depends on ArkLib,
is not in this repository: `BEEP.lean` does not import it and `lakefile.toml` does not require
ArkLib.

## What to read

Each folder has the same three files:

| file | contents |
|---|---|
| `Defs.lean` | the definitions that the statement of the theorem uses; no lemma and no proof |
| `Theorem.lean` | the statement of the theorem, as in the paper, with the lemmas of the paper that only need the definitions of `Defs.lean` and a few reading aids; every proof is one line, which calls a theorem of `Proof.lean` |
| `Proof.lean` | the lemmas of the paper's proof, the definitions that only the proof uses, and the proofs |

**To know what is proved, read `Defs.lean` and then `Theorem.lean`.** There is no need to read
`Proof.lean`, for three reasons, which `check.sh` checks:

- Lean checks the proof of every statement of `Theorem.lean`, and none of these statements depends
  on a missing proof (`sorry`) or on an axiom other than the three standard ones;
- these statements mention only declarations of `Defs.lean` and of Mathlib, and `Defs.lean`
  imports Mathlib only. In `BEEP/Fold` the statements also mention declarations of
  `BEEP/Scalar/Defs.lean` (the codes of Section 3, the distance, list decodability, the MCA
  error), which `BEEP/Fold/Defs.lean` imports: to know what Theorem 4.6 says, read
  `BEEP/Scalar/Defs.lean`, `BEEP/Fold/Defs.lean` and `BEEP/Fold/Theorem.lean`;
- `Proof.lean` contains definitions and theorems only (no notation, no instance, no attribute, no
  axiom), so it cannot change how a statement of `Theorem.lean` is read.

`Theorem.lean` starts with the theorem as the paper states it (`main_thm` and `main_thm_mca` in
`BEEP/Scalar`, for the two parts of Theorem 3.4; `beepSwitch_complete`, `beepSwitch_rbr` and
`beepSwitch_rbr_mca` in `BEEP/Fold`, for the completeness and the two parts of Theorem 4.6;
`affine_main` in `BEEP/Affine`); the other theorems are lemmas of the paper, Theorem 1.2 (in
`BEEP/Scalar`), the two special cases of the last paragraph of Theorem 4.6 and the statements on
the extractor (in `BEEP/Fold`), and reading aids. In `Proof.lean` the proof of a
theorem `x` of `Theorem.lean` is the theorem `x_proof`, which has the same statement (one
exception: `foldW_eq_fold` of `BEEP/Fold` is the theorem `foldW_eq`).

The numbers are those of the PDF compiled from `../paper/main.typ` (branch
`samples-once-list-free`) on December 16, 2026 for `BEEP/Scalar` and `BEEP/Affine` (commit
`3931d64`), and on December 18, 2026 for `BEEP/Fold` (commit `c77ddc0`; the results of Sections
2, 3 and 5 that this README cites have the same numbers in that PDF). The paper numbers its
results within sections; the labels
are the stable names. The files are written in the
style of `2-deep-fold-lemma/lean/DeepFold/Lemma1.lean` of the repository `random-domain-ligerito`
(the formalization of Lemma 1 of the "deep improvement" note, which is not part of this
repository): a reading guide for newcomers to Lean (the notation in `Defs.lean`, the tactics in
`Proof.lean`), and a comment before almost every line of every proof. They have no `sorry`, and
all their theorems depend only on the standard axioms `propext`, `Classical.choice` and
`Quot.sound`.

The weights of the fold are `θ₁(α)`, `θ₂(α)` in the paper (since November 17, 2026), and their
Lean names are `θ₁`, `θ₂` in both folders (they were `lam₁`, `lam₂` until December 16, 2026, and
the comments of `BEEP/Affine` wrote `λ₁(α)`, `λ₂(α)`). As in the paper, a parameterized line is
also written `θ`, without an index.

## Theorem 3.4: `BEEP/Scalar`

Theorem 3.4 is the main theorem of the paper, for any linear code, any weights `θ₁, θ₂` with
`a₁ d₂ ≠ a₂ d₁` and any zero evader. For most `z`, it bounds the largest number `|A_z|` of
DEEP-MCA-bad challenges (Definition 3.3) that a constraint with first entry `z` can have. Its first
part has the factor `(|F| L)³`. Its second part has the factor `(ε_MCA |F| L)³` when a `δ`-MCA
error is known, at the cost of `2 L_{≡2}` more DEEP-MCA-bad challenges. `BEEP/Scalar` formalizes
both parts, with the agreement loss `s`, together with Lemmas 3.7, 3.8 and 3.12 and Theorem 1.2
(the informal version of the theorem in the introduction).

The versions of these files:

- Until December 8, 2026 they formalized the theorem of the posted version of the paper: it was
  about the DEEP-MCA-bad elements (the folding challenges of Theorem 1.2), without agreement loss
  and with the factor `(|F| L)³`. (Lemma 1 of the "deep improvement" note, formalized in
  `DeepFold/Lemma1.lean`, is the case of that version with the weights `(1, α)` and a zero evader
  made of `m` independent samples of a scalar family.)
- On December 9 they were rewritten for Section 3 of the paper as of December 8 (branch
  `lean-section3`): the two parts of the theorem, with the agreement loss. The definitions had an
  integer agreement threshold `a` in place of `(1 - δ) n`, Correlated Agreement with `C^{≡2}` only,
  and a "linear claim" with a "reply" in place of a constraint.
- Since December 16 `Defs.lean` has the definitions of Section 3.1 as the paper now writes them:
  the proximity parameter `δ`, pretenders and MCA-bad elements with respect to a set `D` of pairs
  of codewords, constraints and constrained codes, consistent pretenders and DEEP-MCA-bad
  challenges. The proof of December 9 is kept: its definitions are now forms that only
  `Proof.lean` uses, and `Proof.lean` proves that they are equivalent to the definitions of the
  paper (see below).
- Later on December 16, for the formalization of Theorem 4.6, the code became more general: its
  symbols are in any `F`-vector space `A`, and a message is indexed by any finite type `κ`
  (`Setup F A κ ι Z`; the code of Section 3 is the case `A = F`, `κ = Fin ℓ`). The definitions,
  the statements and the proofs are those of the bullet above with these types (see point 10 of
  the differences below).

### The statements: `BEEP/Scalar/Theorem.lean`

The file has 19 theorems.

| paper | Lean (namespace `BEEP.Scalar.Setup`) |
|---|---|
| Theorem 3.4, first part: for any `t ≥ N + 1`, `Pr[|A_z| ≥ t] ≤ (|F| L)³ ε / (t (t - 1) (t - N))` | `main_thm` |
| Theorem 3.4, second part: `Pr[|A_z| ≥ t + 2 L_{≡2}] ≤ (ε_MCA |F| L)³ ε / (t (t - 1) (t - N))` | `main_thm_mca` |
| Lemma 3.7: a parameterized line contains at most `1 + δ n/(s + 1)` pretenders with respect to `D`; "they exist and are unique" | `card_pretenders_on_line_le`; `line_eq_fold` |
| Lemma 3.8: a parameterized line contains at most `N` consistent pretenders, for any constraint | `card_consistentPretenders_on_line_le` |
| Lemma 3.12: at most `2 L_{≡2}` DEEP-MCA-bad challenges are not MCA-bad with respect to `C^{≡2}` | `card_deepBad_not_mcaBad_le` |
| Theorem 1.2, with `M = |F|` and with `M = ε_MCA |F|` | `main_thm_informal`, `main_thm_informal_mca` |
| the folding challenges of Theorem 1.2 are DEEP-MCA-bad challenges with respect to the constraint `(z, 0, 0, b₁, b₂, 0)` | `pretChallenges_subset` |
| the polynomial `⟨c_X, v_X⟩` has the value `⟨c_α, v_α⟩` at `α`, and degree at most `2` (Section 3.1) | `eval_pairPoly`, `pairPoly_natDegree_le` |
| the note in Definition 3.3: if `(c₁, c₂) ∈ C^{≡2}_ctt`, then `(α, c_α)` is consistent for all `α` | `consistent_fold_of_mem` |
| `α` is a DEEP-MCA-bad challenge exactly when it has a consistent `α`-pretender | `deepMCABad_iff` |
| what `|A_z| ≥ t` means | `le_maxDeepBad_iff` |
| with a smaller set `D` there are more pretenders and more MCA-bad elements | `isPretender_of_subset`, `mcaBad_of_subset` |
| "with agreement loss `s`, or without it": an MCA error without agreement loss is one with agreement loss `s` | `mcaBad_zero_of_mcaBad`, `mcaError_of_zero` |
| if `|A_z| < t`, a uniform challenge is DEEP-MCA-bad with probability at most `(t - 1)/|F|` (Remark 3.5) | `fold_challenge_le` |

`main_thm` reads: let `δ ≥ 0`, let `C` be `(δ, L)`-list decodable, let `ε` be an error bound of the
zero evader, let `s` be the agreement loss, and let `N = max(2, 1 + δ n/(s + 1))`; then for every
real number `t ≥ N + 1`, for `z` uniform in `Z`,
`Pr[|A_z| ≥ t] ≤ (|F| L)³ ε / (t (t - 1) (t - N))`. Here `n` is the block length and `|A_z|` is the
largest number of DEEP-MCA-bad challenges of a constraint with first entry `z`. So, except with
this probability over `z`, every constraint with first entry `z` has fewer than `t` DEEP-MCA-bad
challenges (`le_maxDeepBad_iff`).

`main_thm_mca` has three more hypotheses, those of the paper: `C` has `δ`-MCA error `ε_MCA` with
agreement loss `s` (an error without agreement loss is one, by `mcaError_of_zero`);
`δ + s/n < Δ(C)`; and `C^{≡2}` is `(δ + s/n, L_{≡2})`-list decodable.

`main_thm_informal` and `main_thm_informal_mca` read: let `δ ≥ 0`; without agreement loss, for `z`
uniform in `Z`, the probability that some `b₁, b₂` have `|A_{z, b₁, b₂}| > ⌊δ n⌋ + 1` is at most
`(M L)³/(⌊δ n⌋ + 1)² · ε`, with `M = |F|` or `M = ε_MCA |F|` (and for any weights; Theorem 1.2 has
the weights `(1, α)`). The `ε_BEEP,1` of the paper has `(δ n + 1)²` where the Lean statements have
`(⌊δ n⌋ + 1)²`. So:

* When `δ n` is an integer, this is Theorem 1.2 as stated. The introduction of the paper says that
  Theorem 3.4 gives the errors of Theorem 1.2 when `δ n ≥ 1` is an integer.
* When `δ n > 1` is not an integer, the bound of the paper is the smaller one, and we do not
  obtain it. The event is `|A_z| ≥ ⌊δ n⌋ + 2`, a threshold below the `N + 1 = δ n + 2` of
  Theorem 3.4. The proof works with the integer `max(2, 1 + ⌊δ n/(s + 1)⌋)` in place of `N` (an
  agreement set has an integer number of elements), and it gives
  `(M L)³ ε / ((⌊δ n⌋ + 2)(⌊δ n⌋ + 1))`, which can be larger than `(M L)³ ε/(δ n + 1)²`: for
  `δ n = 1.9` the two denominators are `6` and `8.41`.
* When `δ n < 1`, Theorem 3.4 does not apply to this event: its `N` is at least `2`, so its
  thresholds are `t ≥ 3`, and the event is that some `A_{z, b₁, b₂}` has at least `2` elements.
  The statement holds for another reason: an agreement set then has all the `n` positions, and
  with such sets at most one element of `F` is MCA-bad (`mcaBad_eq_of_card_le` in `Proof.lean`),
  so the event is empty.

In the case `M = ε_MCA |F|`, the bound comes from the proof of the second part of Theorem 3.4 and
not from its statement: the folding challenges of Theorem 1.2 are MCA-bad with respect to
`C^{≡2}`, the proof bounds the number of the DEEP-MCA-bad challenges that are, and the term
`2 L_{≡2}` of the statement is not needed for them. The Lean proof has this bound for every
constraint with first entry `z` (`maxBadMCA` in `Proof.lean` is the largest of these numbers).
The paper states it for the set `A_z^MCA` of the MCA-bad elements of `A_z`, which is the set of
one constraint with the most DEEP-MCA-bad challenges. The folding challenges of Theorem 1.2
belong to the set of the constraint `(z, 0, 0, b₁, b₂, 0)`, which can be another one, so
Theorem 1.2 needs the bound for every constraint. The argument of the paper gives it, since it
is the same for each constraint.

`fold_challenge_le` is the error of the fold challenge that follows the samples in a protocol that
uses Theorem 3.4: it gives the term `(t_j - 1)/|F|` of the error `κ_{fold,j}` of Theorem 4.6.
Theorem 4.6 itself is formalized in `BEEP/Fold` (the next section), with `main_thm` and
`main_thm_mca` for each of the codes `C_1, ..., C_r`.

Lemmas 3.9, 3.10 and 3.11 are proved in `Proof.lean` and are not stated in `Theorem.lean`: their
statements are about objects of the proof (the vector `U`, the sets `P` and `T_z`), which
`Defs.lean` does not define.

### The definitions: `BEEP/Scalar/Defs.lean`

| paper | Lean (namespace `BEEP.Scalar.Setup`, unless the full name is given) |
|---|---|
| the code through its encoding map, the weights of the fold, the zero evader (Sections 2.2, 2.3, 3.1) | the structure `BEEP.Scalar.Setup` |
| the weights `θ₁(α)`, `θ₂(α)` and the folds `u_α`, `v_α`, `b_α`, `c_α` | `θ₁`, `θ₂`, `fold` |
| a set `D` of pairs of codewords; `C^{≡2}` as such a set | a set of pairs of messages; `allPairs` |
| `(u₁, u₂)` agrees with a pair of codewords on `S`; Correlated Agreement with `D` over `S`, and up to `s` positions | `Agrees`, `CA`, `CAUpTo` |
| `α`-pretender with respect to `u₁, u₂` and `D`; MCA-bad with respect to `D`; `δ`-MCA with respect to `D` with error `ε` (Definition 3.1) | `IsPretender`, `MCABad`, `MCAError` |
| `θ₁(X)`, `θ₂(X)` and the polynomial `⟨c_X, v_X⟩` | `θX₁`, `θX₂`, `pairPoly` |
| a constraint `ctt = (z, v₁, v₂, b₁, b₂, h)`; the constraint `(z, 0, 0, b₁, b₂, 0)`; the constrained code `C^{≡2}_ctt` (Definition 3.2) | the structure `Constraint`; `constraintZero`; `constrainedCode` |
| consistency, consistent `α`-pretender, DEEP-MCA-bad challenge (Definition 3.3) | `Consistent`, `ConsistentPretender`, `DeepMCABad` |
| the set `A_ctt`, and `|A_z|` (Theorem 3.4) | `deepBadChallenges`, `maxDeepBad` |
| `A_{z, b₁, b₂}` of Theorem 1.2 | `pretChallenges`, with the agreement loss `0` |
| `N = max(2, 1 + δ n/(s + 1))` | `BEEP.Scalar.boundN` |
| the relative Hamming distance; `C` is `(δ, L)`-list decodable; `x < Δ(C)`; `C^{≡2}` is `(δ, L)`-list decodable (Section 2.2) | `BEEP.Scalar.relDist`; `ListDecodable`; `LtMinDist`; `ListDecodable₂` |
| error bound of the zero evader (Definition 2.2) | `IsErrorBound` |

The module documentation of the file has the setting and the full dictionary between the paper
and the Lean names.

### The lemmas and the proofs: `BEEP/Scalar/Proof.lean`

The proofs count positions and field elements. For this they use forms of the definitions that
are closer to the counting: an integer agreement threshold `a` (agreement sets with `|S| ≥ a`),
Correlated Agreement with `C^{≡2}` only, and a constraint given by its entries (`z`, the linear
constraint weights `v₁, v₂` and a reply `r`). These are the definitions of December 9; they are in
the section `Forms` of `Proof.lean`, and the name of a form ends with a prime when the definition
of the paper has that name. The file has three parts: the proof of the theorem for the forms; the
section `Bridge`, which proves that each form is equivalent to the definition of the paper for
`a = ⌈(1 - δ) n⌉`; and the section `Paper`, which proves the statements of `Theorem.lean`.

| paper | Lean (namespace `BEEP.Scalar.Setup`, unless the full name is given) |
|---|---|
| Lemma 3.7, for the agreement threshold `a` | `few_pretenders_on_line` |
| Lemma 3.8, in the form that the proof of Lemma 3.11 uses | `card_collinear_le` |
| Lemma 3.9 (colinearity of codewords) | `BEEP.Scalar.defect_eq_zero_iff` |
| Lemma 3.10 (`U` vanishes under `φ_z` for consistent tuples) | `evader_defect_eq_zero` |
| Lemma 3.11 (`|A_z| (|A_z| - 1) (|A_z| - N) ≤ |T_z|`, and the same for `A_z^MCA` and `T_z^MCA`) | `third_moment_bound` |
| the double count of the proof of Theorem 3.4, for `P` and for `P^MCA` | `count_gen` |
| Lemma 3.12, for the forms | `card_consistent_fold_le`, `card_bad_not_mcaBad_le` |
| the two parts of Theorem 3.4 for the forms, and the bound for `|A_z^MCA|` of the proof of the second part | `main_thm_int`, `main_thm_mca_int`, `main_thm_mcaBad_int` |
| the forms are the definitions of the paper for `a = ⌈(1 - δ) n⌉` | `isPretender_allPairs_iff`, `mcaBad_allPairs_iff`, `deepMCABad_iff_badChallenge`, `maxDeepBad_eq`, `pretChallenges_eq` |
| the hypotheses of the paper give those of the forms | `listDecodable'_of_listDecodable`, `agreementDetermines_of_ltMinDist`, `listDecodable₂'_of_listDecodable₂`, `mcaError'_of_mcaError` |
| the integer `N` of the forms is at most the `N` of the paper | `boundNat_cast_le` |
| Theorem 1.2 for `δ n < 1`: with the agreement threshold `n`, at most one element is MCA-bad (not in the paper) | `mcaBad_eq_of_card_le` |
| the proofs of the theorems of `Theorem.lean` | the theorems `x_proof` |

The proof follows the paper step by step: `exists_weights_form` and `eq_zero_of_two_folds` (the
first sentence and the "linearly independent" step of the proof of Lemma 3.7), then
`few_pretenders_on_line`; `line_fst`, `line_snd`, `onLine_of_defect_eq_zero` and
`defect_eq_zero_of_onLine` (the line through two tuples, and the two directions of Lemma 3.9);
`evader_defect_eq_zero` (Lemma 3.10, by the linearity of `φ_z`); `card_collinear_le` (Lemma 3.8),
`card_goodTriples` and `card_goodTriples_le` (Lemma 3.11); `card_closePts` (`|P| ≤ |F| L`, and
`|P^MCA| ≤ ε_MCA |F| L`) and `sum_card_vanishTriples` (the double count `∑_z |T_z| ≤ |P|³ M`);
`card_consistent_fold_le` (a pair of codewords that is not in the constrained code has
`(α, c_α)` consistent for at most two `α`) and `card_bad_not_mcaBad_le` (Lemma 3.12); and
`maxBad_le` (`|A_z| ≤ |A_z^MCA| + 2 L_{≡2}`, the last step of the proof of the theorem).

Three points of the paper's proof that the formalization settles. In `card_collinear_le` the line
through two chosen tuples falls into one of the cases of the paper: either its pair of codewords
belongs to the constrained code, and then Lemma 3.7 applies, or it does not, and then the
DEEP-MCA-bad challenges on the line are roots of a nonzero polynomial of degree at most `2`; this
is where the maximum with `2` in `N` comes from. In Lemma 3.11 the count needs no correction for
`α₃ ∉ {α₁, α₂}`: the line through the chosen tuples at `α₁` and `α₂` contains these two among its
at most `N` chosen tuples, so at least `|A_z| - N` of the others are off it. And the hypothesis
`t ≥ N + 1` is used only to divide by `t (t - 1) (t - N)`, which it makes positive (the counting
forms of `Proof.lean` hold for every `t`).

### How the formalization differs from the paper's presentation

None of these changes the content of Theorem 3.4.

1. **Codewords are messages.** The code is given by its injective linear encoding map
   `Enc_C : F^ℓ → F^n` (Section 2.2), the field `enc` of `Setup`, and a codeword is represented by
   its message: `c : κ → F` stands for the codeword with entries `R.enc c i`, where `κ` is the
   finite type that indexes a message (`Fin ℓ` for a code of dimension `ℓ`). The paper does
   the same when it applies the zero evader to a codeword (`φ_z(Enc_C(w)) := φ_z(w)`) and when it
   pairs a codeword with a vector (`⟨Enc_C(w), v⟩ := ⟨w, v⟩`). A set `D` of pairs of codewords is
   a set of pairs of messages, and the list decodability counts messages, which is the same as
   counting codewords since the encoding map is injective.
2. **The agreement sets.** An agreement set `S` has `(1 - δ) n ≤ |S|`, an inequality of real
   numbers, as in the paper. "A subset of `S` with at least `|S| - s` elements" is a set `S' ⊆ S`
   with `|S| ≤ |S'| + s`, which avoids the truncated subtraction of `ℕ`.
3. **The hypotheses on the code.** `relDist` is the relative Hamming distance of two words over
   any alphabet. `ListDecodable δ L` and `ListDecodable₂ δ L₂` are the list decodability of `C`
   and of `C^{≡2}` (whose words have their entries in `F × F`). The hypothesis `δ + s/n < Δ(C)` is
   `LtMinDist (δ + s/n)`, which says that any two distinct codewords are at relative distance
   more than `δ + s/n`; the number `Δ(C)` itself is not defined (it would need a code with at
   least two codewords).
4. **The zero evader.** It is the field `φ` of `Setup`: a linear map `F^ℓ → F^m` for every `z` in a
   finite type `Z`. `IsErrorBound ε` is Definition 2.2: `ε ≥ 0`, and every nonzero `v` has
   `Pr_z[φ_z(v) = 0] ≤ ε` (the bound `ε ≤ 1` of the paper is not needed). The theorems that speak
   of a probability assume that `Z` is nonempty.
5. **Constraints and `|A_z|`.** A constraint is an element of the structure `Constraint`: `z`, the
   linear constraint weights `v₁, v₂`, the vectors `b₁, b₂`, and a polynomial `h` with a proof
   that its degree is at most `2`. `deepBadChallenges ctt` is the set `A_ctt`, and `maxDeepBad z`
   is the supremum of its size over the constraints with first entry `z`, which is the paper's
   `|A_z|` (the paper lets `A_z` be one of these sets of maximal size). The sizes are at most
   `|F|`, so the supremum is a maximum, and `le_maxDeepBad_iff` says what `t ≤ maxDeepBad z` means
   without it. No prover appears in the definitions or in the statements.
6. **DEEP-MCA-bad challenges.** Definition 3.3 asks that `α` is MCA-bad with respect to
   `C^{≡2}_ctt` and that it has a consistent `α`-pretender. `DeepMCABad` has both conditions; the
   first one follows from the second (`deepMCABad_iff`).
7. **The threshold `t`** is a real number with `t ≥ N + 1`, where `N` is the real number of the
   paper. (Theorem 4.6 takes integers `t_j`.)
8. **Hypotheses.** The theorems that bound a probability or a number of challenges assume
   `δ ≥ 0` where the paper has `δ ∈ (0, 1)`. That `n` is a power of two, that `δ < 1` (and
   `δ < Δ(C)` in Theorem 1.2), that `ε ≤ 1` and that `L ≥ 1` are not used. Lemma 3.9 only needs
   `α₁ ≠ α₂` (the paper takes the three `α_i` pairwise distinct).
9. **Theorem 1.2.** Its bound is stated with `(⌊δ n⌋ + 1)²` where the paper has `(δ n + 1)²`, the
   case `δ n < 1` has its own proof, and the weights are any `θ₁, θ₂` (see above).
10. **The alphabet.** Section 3 of the paper takes `C ⊂ F^n`. Here the symbols of the code are
    in any `F`-vector space `A`, and a message is indexed by any finite type `κ`: the structure
    is `Setup F A κ ι Z`, a word is a function `ι → A`, the distance counts the positions at
    which two words differ, and the fold of two words is `θ₁(α) u₁ + θ₂(α) u₂` in `A^n`. The
    code of the paper is the case `A = F`, `κ = Fin ℓ`. The proof of Theorem 4.6 applies
    Theorem 3.4 to the interleaved codes `C^{≡k/2^j}`, whose symbols are vectors over `F`, and
    `BEEP/Fold` uses the statements here for them. Until December 16, 2026 the symbols were in
    `F`. The generalization changed the types of the words and of the messages; in `Proof.lean`,
    two steps that computed in `F` now compute in a module
    (`linear_combination (norm := module)`), two `simp only` lists lost `smul_eq_mul`, and
    `allPairs`, `triples` and `goodTriples` take the setup as an explicit argument.

Not formalized: Remark 3.5 beyond `fold_challenge_le`, and Remarks 3.13 and 3.14; the bound that
the paper gives after Theorem 1.2 for a uniform pair `(z, α)` (a union bound from Theorem 1.2);
the error bounds of the univariate and multilinear evaders (Lemmas 2.5 and 2.8; the examples of
`check.sh` prove the case of one sample of the univariate evader over `ZMod 5`) and the list
sizes of the codes, which the statements take as hypotheses. For Section 4, see the next
section.

## Theorem 4.6: `BEEP/Fold`

Theorem 4.6 is about Construction 4.3, the BEEP IOR: an interactive oracle reduction from the
relation `R_Ĉ` of a linear code `Ĉ` of dimension `k ℓ` to the relation `R_C`, with `log k + 3`
rounds. In Round 1 the prover sends a new oracle `f`, supposedly a codeword of the
`k`-interleaved code `C^{≡k}`, and the verifier samples `z`, once. In Round 2 the verifier
queries the input oracle `ĝ` at `Q` positions. In Round 3 the linear constraints of the instance
and the claims of the queries are batched into one linear claim. Each of the `log k` rounds that
follow folds the rows in half, together with a round of sumcheck for that claim. The theorem
says that the reduction is perfectly complete and that it has round-by-round knowledge soundness
with relaxation `(R_Ĉ^δ̂, R_C^δ)`, with the errors `κ_pin + κ_sample`, `κ_query` and `κ_batch` in
Rounds 1, 2 and 3 and the error `κ_fold,i` in the fold to level `i`. In its second part, for
codes with known MCA errors `ε_MCA,j`, the terms of `κ_sample` have the factor
`(ε_MCA,j |F| L_j)³` in the place of `(|F| L_j)³`, at the cost of `2 L_{i-1}/|F|` more in
`κ_fold,i`. Its last paragraph is about two special cases. When `Ĉ = C^{≡k}` and the prover sends
no new oracle, Round 2 is skipped, `δ̂ = δ_0` and there is no error `κ_query`. In the *basic
form*, in which moreover the instance has one linear constraint, Round 3 is skipped too, there
is no error `κ_batch`, and the error of Round 1 is `κ_sample`.

`BEEP/Fold` formalizes the definitions of Section 2.4 that the theorem uses (interactive oracle
reductions, and Definitions 2.9, 2.11 and 2.12), those of Section 4 (the relation `R_{C'}`, at
its start, and in Section 4.1
Definition 4.1, Construction 4.3 and Definition 4.5), and the theorem with its two parts, for
the construction and for the two special cases. It is
written on Mathlib and on `BEEP/Scalar`, in the style of the other two folders, and it uses
neither ArkLib nor `BEEP/IOP`. It was written on December 16, 2026, for the paper at commit
`4d9a040` of the branch `samples-once-list-free`, in which Construction 4.3 was what is now its
basic form. On December 18, 2026 it was extended to the construction and the theorem of the
paper at commit `c77ddc0`: the definitions and the statements of December 16 are unchanged, and
they are now those of the basic form.

### The statements: `BEEP/Fold/Theorem.lean`

The file has 29 theorems. `P` is the data that Section 4.1 fixes (the structure
`BEEP.Fold.Setup`: the code `C`, the number `r = log k` of folds and a chain of zero evaders).
There is one protocol for the construction and one for each special case:

- `P.beepSwitch encHat Q J` is Construction 4.3, where the code `Ĉ` is given by its encoding map
  `encHat`, `Q` is the number of queries and `J` is the number of linear constraints of an
  instance;
- `P.beepBatch J` is Construction 4.3 when `Ĉ = C^{≡k}` and the prover sends no new oracle;
- `P.beep` is the basic form of Construction 4.3.

| paper | Lean (namespace `BEEP.Fold.Setup`, unless the full name is given) |
|---|---|
| Theorem 4.6: Construction 4.3 is a perfectly complete IOR from `R_Ĉ` to `R_C` | `beepSwitch_complete` |
| Theorem 4.6, first part: round-by-round knowledge soundness with relaxation `(R_Ĉ^δ̂, R_C^δ)` and the errors `κ_pin + κ_sample`, `κ_query`, `κ_batch`, `κ_fold,i`, for `ε_j^DEEP = (|F| L_j)³ ε_j / (t_j (t_j - 1)(t_j - N_j))` | `beepSwitch_rbr` |
| Theorem 4.6, second part: the same for `ε_j^DEEP = (ε_MCA,j |F| L_j)³ ε_j / (t_j (t_j - 1)(t_j - N_j))`, with `t_i - 1 + 2 L_{i-1}` in the place of `t_i - 1` in `κ_fold,i` | `beepSwitch_rbr_mca` |
| "with `log k + 3` rounds" | `beepSwitch_rounds` |
| the last paragraph, `Ĉ = C^{≡k}` and no new oracle: the three statements with `δ̂ = δ_0`, `log k + 2` rounds and without `κ_query` | `beepBatch_complete`, `beepBatch_rbr`, `beepBatch_rbr_mca`; `beepBatch_rounds` |
| the last paragraph, the basic form: the three statements with `log k + 1` rounds, without `κ_query` and `κ_batch`, and with the error `κ_sample` for Round 1 | `beep_complete`, `beep_rbr`, `beep_rbr_mca`; `beep_rounds` |
| the two parts for every extractor that is the identity in Rounds 1 to 3 and that solves the system (e:beep_system) of the paper's proof in the folds; such an extractor exists | `beepSwitch_rbr_of_isExtractor`, `beepSwitch_rbr_mca_of_isExtractor`; `exists_isExtractorSwitch` |
| the same for the two special cases | `beepBatch_rbr_of_isExtractor`, `beepBatch_rbr_mca_of_isExtractor`, `exists_isExtractorBatch`; `beep_rbr_of_isExtractor`, `beep_rbr_mca_of_isExtractor`, `exists_isExtractor` |
| the claim in the paper's proof: when `δ_0 < Δ(C)`, a solution of the first line of the system satisfies its second line | `foldM_eq_of_caUpTo` |
| Definition 2.12 with an extractor that is any function, in a form without an extractor | `BEEP.Fold.IOR.rbrKnowledgeSound_iff` |
| how the definitions read: the relations for instances with `J` linear constraints; the rows of `C_j`, its encoding map, its fold | `BEEP.Fold.relJ_iff`, `BEEP.Fold.relJRelaxed_iff`; `BEEP.Fold.card_row`, `code_enc_apply`, `code_fold`, `foldW_eq_fold` |

`beepSwitch_rbr` reads: let `δ ≥ 0`, let `s` be an agreement loss, let
`δ_j = δ + (r - j) s/n`, and let `δ̂ ≤ 1`. For each `j ∈ {0, ..., r}` let `C_j = C^{≡k/2^j}` be
`(δ_j, L_j)`-list decodable and let `ε_j` be an error bound of the zero evader of level `j`. For
each `j ∈ [r]` let `t_j ≥ N_j + 1` be an integer, where `N_j = max(2, 1 + δ_j n/(s + 1))`. For
each `j ∈ {2, ..., r}` let `p_j > 0`. Then `P.beepSwitch encHat Q J` has round-by-round knowledge
soundness (Definition 2.12) with relaxation `(R_Ĉ^δ̂, R_C^δ)` and the errors
`κ_pin + κ_sample = L_0² ε_0 / 2 + ∑_{j ∈ [r]} ε_j^DEEP / p_j^(j-1)` in Round 1,
`κ_query = (1 - δ̂)^Q` in Round 2, `κ_batch = 1/|F|` in Round 3, and
`κ_fold,i = (t_i - 1)/|F| + ∑_{j=i+1}^r (⌈p_j |F|⌉ - 1)/|F|` in the fold to level `i`. (The
paper of December 18 has the letters `i` and `j` exchanged: it writes `κ_fold,j` for the fold to
level `j`, with sums over `i`. This section and the Lean files write them as the Lean
definitions do.)

`beepSwitch_rbr_mca` has two more hypotheses, those of the paper: `δ_0 < Δ(C)`, and `C_j` has
`δ_j`-MCA error `ε_MCA,j` with agreement loss `s` for each `j ∈ [r]` (an error without agreement
loss is one, by `mcaError_of_zero` of `BEEP/Scalar`).

`beepBatch_rbr` and `beepBatch_rbr_mca` have the same hypotheses, without `δ̂`: the relaxation is
`(R_{C^{≡k}}^{δ_0}, R_C^δ)` and the errors are `κ_pin + κ_sample` in Round 1, `κ_batch` in Round
3 and `κ_fold,i` in the folds. `beep_rbr` and `beep_rbr_mca` are the statements of December 16:
they assume `k ≥ 2` (`1 ≤ P.r`), they ask for `L_j` and `ε_j` for `j ∈ [r]` only (the second part
also for `L_0`), and their errors are `κ_sample` in Round 1 and `κ_fold,i` in the folds.

**The extractor.** Definition 2.12 asks for an extractor and does not bound it. So, as the
definition is written, round-by-round knowledge soundness says no more than a form without an
extractor: for some knowledge state function, in every round, the probability that some witness
has state `1` after the verifier's message while no witness has state `1` before it is at most
the error of the round (`IOR.rbrKnowledgeSound_iff`; the extractor may output any witness with
state `1`). Theorem 4.6 adds a sentence: "The extractor is polynomial on `n`, `ℓ`, `k`,
`log |F|`, and `binom(n, s)`, and it does not use a decoder for the codes `C_j`". Running times
are not formalized. In their place, the six statements `*_of_isExtractor`
say that there is a knowledge state function with which the condition of Definition 2.12 holds,
with the same errors, for **every** extractor that solves the system of linear equations of the
paper's proof (`IsExtractorSwitch`, `IsExtractorBatch` and `IsExtractor` in `Defs.lean`). Such an
extractor returns its input in the rounds before the folds (Rounds 1 to 3), as the extractor of
the paper's proof does. In the fold to level `i`, for an input `w` whose codeword is `δ_i`-close
to the oracle
`f_i`, let `S_α` be the set of the positions on which `Enc(w)` and `f_i` agree: if some pair of
the constrained code of the round agrees with the two halves of `f_{i-1}` on a subset of `S_α`
that misses at most `s` positions, then the two halves of the output are such a pair. The
procedure of the paper (go through the `binom(|S_α|, s)` subsets and solve a linear system for
each) computes such an output when `δ_0 < Δ(C)`, which the paper assumes. That it does is
argued in words, with `foldM_eq_of_caUpTo` for
the second line of its system; the procedure itself is not written in Lean.

### The definitions: `BEEP/Fold/Defs.lean`

| paper | Lean (namespace `BEEP.Fold`) |
|---|---|
| an IOR; a transcript of `j` rounds (Section 2.4) | the structure `IOR`; `Transcript` |
| perfect completeness (Definition 2.9) | `IOR.Complete` |
| a knowledge state function with relaxation (Definition 2.11) | the structure `KState` |
| round-by-round knowledge soundness (Definition 2.12): the extractors, the condition, the notion | `IOR.Extractor`, `IOR.RBRErrors`, `IOR.RBRKnowledgeSound` |
| the code `C`, `r = log k`, and a chain of zero evaders with its link maps (Definition 4.1) | the structure `Setup` |
| the codes `C_j = C^{≡k/2^j}`, as codes of Section 3 with the weights `(1 - α, α)` | `Setup.code` |
| rows, halves and folds of words and of messages | `Row`, `halfW`, `halfM`, `foldW`, `foldM` |
| the relation `R_{C'}` (Section 4) and its relaxation `R_{C'}^δ` (Definition 4.5); the same for instances with `J` linear constraints; `R_{C^{≡k}}` for one linear constraint | `rel`, `relRelaxed`; `relJ`, `relJRelaxed`; `Setup.relIn`, `Setup.relInRelaxed` |
| the code `Ĉ`, given by its encoding map; the row `x` of `M_Ĉ` | a linear map `encHat`; `encRow encHat x` |
| Construction 4.3, Rounds 2 and 3: the linear claims (e:codeswitch_lin_claims), and their combination `(μ_0, v_0)` with `γ` | `switchClaims`, `batch` |
| Construction 4.3, the fold rounds: the prover's message, the checks and the updates of a fold, the output | `Setup.FoldMsg`, `Setup.Claim`, `Setup.Claim.step`, `Setup.Claim.output` |
| Construction 4.3: the prover's messages, the verifier's messages, the claim after `γ` and after each fold, the verifier, the honest prover; the IOR | `Setup.MsgSwitch`, `ChalSwitch`, `Setup.claimSwitch`, `Setup.verifierSwitch`, `Setup.proverSwitch`; `Setup.beepSwitch` |
| the same when `Ĉ = C^{≡k}` and the prover sends no new oracle | `Setup.MsgBatch`, `ChalBatch`, `Setup.claimBatch`, `Setup.verifierBatch`, `Setup.proverBatch`; `Setup.beepBatch` |
| the same in the basic form | `Setup.Msg`, `Chal`, `Setup.claim`, `Setup.verifier`, `Setup.prover`; `Setup.beep` |
| `δ_j`, `ε_j^DEEP`; the errors of the theorem, of its case without a new oracle and of the basic form | `Setup.δAt`, `Setup.epsDeep`; `Setup.errorsSwitch`, `Setup.errorsBatch`, `Setup.errors` |
| in the proof: the constraint of a fold, the set `S_α`, the system of the extractor, the extractors | `Setup.cttOf`, `agreeSet`, `Setup.FoldExtracts`; `Setup.IsExtractorSwitch`, `Setup.IsExtractorBatch`, `Setup.IsExtractor` |

The notions of Section 3 that the theorem uses are those of `BEEP/Scalar/Defs.lean` for the
code `P.code j`: `relDist`, `ListDecodable`, `IsErrorBound`, `MCAError`, `boundN`, and for the
extractor `CAUpTo` and `constrainedCode`. The module documentation of `BEEP/Fold/Defs.lean` has
the setting, the full dictionary and the list of the differences from the paper.

### The lemmas and the proofs: `BEEP/Fold/Proof.lean`

The proof is the one of the paper.

| paper (the proof of Theorem 4.6) | Lean (namespace `BEEP.Fold.Setup`, unless the full name is given) |
|---|---|
| the events `E_j` and `D_{j,i}`; "`D_{j,i}` holds for some `j`" (the paper writes `D_{i,j}`) | `EvE`, `Dev`; `Bad` |
| `Pr_z[D_{j,0}] ≤ ε_j^DEEP / p_j^(j-1)` (e:beep_markov), by Markov's inequality | `prob_Dev_le`, with `BEEP.Fold.prob_markov_swap` |
| `Pr_z[some D_{j,0}] ≤ κ_sample`, by a union bound | `prob_Bad_zero_le` |
| if `D_{j,i}` does not hold, at most `⌈p_j |F|⌉ - 1` challenges `α_{i+1}` give `D_{j,i+1}` (e:beep_few) | `card_Bad_next_le` |
| the event `G(z)`, and `Pr_z[G(z)] ≤ L_0² ε_0 / 2 = κ_pin` (e:beep_pin) | `Pin`; `prob_Pin_le`, from `BEEP.Fold.prob_pin_le` for any code of Section 3 |
| the error of Round 1 | `sample_round_le` (in the basic form, `prob_Bad_zero_le`) |
| the error of Round 2: the codeword of the only message that can change the state is `δ̂`-far from `ĝ` and agrees with it at the `Q` queries | `query_round_le`, with `BEEP.Fold.prob_query_le` |
| the error of Round 3: `⟨w̃, v_0⟩ - μ_0 = γ · d` with `d ≠ 0` | `batch_round_le`, with `BEEP.Fold.dot_batch_sub` and `BEEP.Fold.prob_batch_le` |
| the knowledge state function (e:beep_state_sample), (e:beep_state_query), (e:codeswitch_state), (e:beep_state); Condition 3 of Definition 2.11 for it | `stateSwitch`, `kstateSwitch`; `stateSwitch_full` (without a new oracle: `stateBatch`, `kstateBatch`, `stateBatch_full`; in the basic form: `stateAt`, `kstate`, `stateAt_full`), from `goodPin_last_iff` |
| the system of the extractor has a solution when `α_i` is not DEEP-MCA-bad | `BEEP.Fold.caUpTo_of_not_deepMCABad` |
| a solution is `δ_{i-1}`-close, and it satisfies the claims of the round before | `BEEP.Fold.relDist_le_of_caUpTo`, `good_extr` |
| the error of a fold round (`α_i ∈ B₁ ∪ B₂`) | `fold_round_le`; `foldPin_round_le` for the two protocols with Round 3 |
| the condition of Definition 2.12, for any thresholds, any bounds on `Pr[E_j]` and every extractor that solves the system | `rbrSwitch_core`, `rbrBatch_core`, `rbr_core` |
| an extractor that solves the system, defined with the axiom of choice | `extAtSwitch`, `extAtBatch`, `extAt`, with `isExtractorSwitch_extAtSwitch`, `isExtractorBatch_extAtBatch`, `isExtractor_extAt` |
| completeness | `HonestPin`, `honestPin_step`, `honestSwitch_all`, `honestBatch_all`; in the basic form `Honest`, `honest_step`, `honest_all` |
| the bounds on `Pr[E_j]` (e:beep_Ej): Theorem 3.4 for `C_j`, first and second part | `prob_EvE_le`, `prob_EvE_mca_le`, from `main_thm` and `main_thm_mca` of `BEEP/Scalar` |
| `C_j` has the minimum distance of `C`; a list of `C_{j-1}` is a list of pairs of codewords of `C_j` | `ltMinDist_code`, `listDecodable₂_code` |

The events `D_{j,i}` are defined for a word in the place of the oracle `f_i` (the paper defines
them for `z` and the challenges `α_1, ..., α_i`, which determine `f_i`), and the bound
(e:beep_markov) is proved for every such word by induction on `j - 1 - i`. The three `*_core`
statements are for any thresholds `T_j ≥ 1` and any bounds `η_j` on `Pr[E_j]`, and the two parts
of the theorem are their cases `T_j = t_j` and `T_j = t_j + 2 L_{j-1}`. The fold rounds are
proved once, for the three protocols: `fold_round_le` takes the vector of the link check and the
condition on the witness before the round as arguments. In the basic form that condition does
not ask `φ^(0)_z(w) = b_0` after `z`, because there the reply `b_0` comes with the first fold; in
the two other protocols it does, as in (e:codeswitch_state).

### How the formalization differs from the paper's presentation

1. **`k ≥ 2` in the basic form only.** The theorems on the completeness and on the soundness
   of `P.beep` assume `1 ≤ P.r`. The paper's
   proof modifies the protocol so that the prover's reply `b_0` to `z` is part of its message of
   the next round that takes place, and in the basic form with `k = 1` there is no such round.
   Section 4.1 allows `k = 1`. The theorems about `P.beepSwitch` and `P.beepBatch` hold for
   every `r ≥ 0`.
2. **The first part does not assume `δ_0 < Δ(C)`.** The paper assumes it for the whole theorem.
   Its proof uses it in one place: to show that a solution of the first line of the system of
   the extractor satisfies the second line, `(1 - α_i) w_{1*} + α_i w_{2*} = w`. The knowledge
   state function does not need that line, so here the system has no second line, and the
   first part needs no hypothesis on the minimum distance. The second part has the hypothesis,
   because the second part of Theorem 3.4 has it.
3. **Weaker hypotheses on the parameters.** `δ ≥ 0` (the paper has `δ ∈ (0, 1)`), `δ̂ ≤ 1` (the
   paper has `δ̂ ∈ (0, 1)`), and `p_j > 0`
   for `j ≥ 2` (the paper has `p_j ∈ [1/|F|, 1]`). The number `p_1`, which the paper sets to
   `1`, plays no role: it appears in `κ_sample` as `p_1^0`. The numbers `Q` and `J` are any
   natural numbers (the paper has `Q ≥ 1` and `Ĵ ≥ 1`), and the encoding map of `Ĉ` is any linear
   map (the paper's `Ĉ` has dimension `k ℓ`, that is, an injective encoding map). As in
   `BEEP/Scalar`, that `n` is a power of two, that `ε_j ≤ 1` and that `L_j ≥ 1` are not used.
4. **The protocols are the modified ones of the paper's proof,** with the rounds counted from
   `0`. In `P.beepSwitch`: in round `0` the prover sends `f` and the verifier sends `z`; in round
   `1` the prover sends `b_0` and the verifier sends the queries; in round `2` the prover's
   message is empty and the verifier sends `γ`; round `i + 2` is the fold to level `i`. In
   `P.beepBatch`: in round `0` the prover's message is empty and the verifier sends `z`; in round
   `1` the prover sends `b_0` and the verifier sends `γ`; round `i + 1` is the fold to level `i`.
   In `P.beep`: in round `0` the prover's message is empty and the verifier sends `z`; round `i`
   is the fold to level `i`, and the prover's message of round `1` contains `b_0`.
5. **The number of linear constraints is a parameter, and the special cases are protocols of
   their own.** In the paper an instance carries its number `Ĵ` of linear constraints, and the
   verifier's message `γ` is in `F^(Ĵ + Q)`. Here the types of the verifier's messages of an IOR
   do not depend on the instance, so `J` is a parameter of `P.beepSwitch` and `P.beepBatch`, and
   an instance is a tuple of `J` constraints (`relJ`, `relJRelaxed`; for a code of Section 3,
   such as `C^{≡k}`, `relJ_iff` and `relJRelaxed_iff` say that these are the relations `rel` and
   `relRelaxed` for the list of the constraints).
   `P.beepBatch J` is not `P.beepSwitch` with `Q = 0`, and `P.beep` is not `P.beepBatch 1`: each
   is defined without the rounds that are skipped. So `P.beepBatch 1` has the round of `γ`, with
   the errors `κ_pin + κ_sample` and `κ_batch`, where the paper skips Round 3. That the prover
   "can opt to not send `f`" is the choice between `P.beepSwitch` and `P.beepBatch`.
6. **The model of an IOR.** The prover and the verifier are functions. The verifier is a
   function of the instance, of the oracle and of the whole transcript: there is no query model,
   and the proof length and the query complexity are not formalized. (In Round 2 the verifier of
   `P.beepSwitch` uses the oracle `ĝ` only through the values `ĝ(x_1), ..., ĝ(x_Q)`.) The
   verifier's messages
   are uniform in any finite nonempty type (Section 2.4 takes them in `{0,1}^(r_j)`, while
   Construction 4.3 samples them from `Z`, from `[n̂]^Q` and from powers of `F`). The errors are
   numbers (the paper lets
   them depend on the instance).
7. **Knowledge state witnesses are typed** by round: before the folds a witness is a message of
   level `0`, and after the challenge `α_i` it is a message of level `i`. The paper leaves the
   witness untyped and puts "`w ∈ F^(ℓ_i)`" in the
   state.
8. **The extractor** is any function, as in Definition 2.12; see above for what replaces the
   sentence of the theorem on its running time.
9. **Interleaved codes, and the code `Ĉ`.** A word of `C_j` is a function `ι → Row r j → F`,
   where a row is a bit
   string of length `r - j` whose first bit selects the half. Its symbols are its columns, and
   every distance counts columns. The paper defines `R_{C'}` for a code `C' ⊂ F^(n')` and uses
   it for `C^{≡k}`, with the distance by columns in its proof. The output relation is the one
   of `C_r = C^{≡1}`, whose words have one row. The code `Ĉ` of `P.beepSwitch` has its symbols
   in `F`, as in the paper (`Ĉ ⊂ F^(n̂)`), and the distance of `R_Ĉ^δ̂` counts its positions. So
   `P.beepSwitch` with `Ĉ = C^{≡k}` takes `C^{≡k}` as a code with `k n` positions: a query reads
   one entry of the `k × n` matrix `ĝ`, and `δ̂` is a fraction of the entries (the paper does not
   say which of the two it means in this case; the examples of `check.sh` are of this kind).
10. **Smaller points.** The polynomial `h_j` is sent as its three coefficients, and the honest
   prover computes it as the inner product of the paper's second expression (multilinear
   extensions are not formalized, and `ℓ` need not be a power of two). The link maps
   are indexed by the level that they map to (`P.ψ j z` is the paper's `ψ_{j+1,z}`). A chain of
   zero evaders is a family of linear maps with the equality of Definition 4.1; that `ε_j` is
   an error bound of the zero evader of level `j` is a hypothesis of the theorems. The row `x`
   of the encoding matrix `M_Ĉ` is read off the encoding map (`encRow`), and the vector `γ` is
   indexed by the disjoint union of `[J]` and `[Q]`.

Not formalized: Lemma 2.13 (the composition of IORs) and the composition of Construction 4.3
with itself, Example 4.2 (the multilinear chain),
Remarks 4.4 and 4.7, Section 4.3 (the example instantiations), and the running time of the
extractor.

## Theorem 5.3: `BEEP/Affine`

`BEEP/Affine` formalizes Theorem 5.3 of the paper (Section 5, "BEEP with affine folding for
Reed-Solomon codes") together with the lemma behind it, Lemma 5.5. In the paper, Definitions 5.1
and 5.2 and the statement of the theorem have not changed since November 17, 2026 (the text
around them and the proofs have). Since December 16, 2026 the definitions of `Defs.lean` take
the proximity parameter `δ`, as the paper does (they took an integer agreement threshold `s` in
place of `(1 - δ) n`), and they have the names of the paper.

### The statements: `BEEP/Affine/Theorem.lean`

| paper | Lean (namespace `BEEP.Affine.Setup`) |
|---|---|
| Theorem 5.3 | `affine_main` |
| `α` is a DEEP-MCA-bad challenge exactly when some `α`-pretender `c` is such that `(α, c)` is consistent | `deepMCABad_iff` |
| what `|A_z| ≥ t` means | `le_maxDeepBad_iff` |
| if `|A_z| < t`, a uniform challenge is DEEP-MCA-bad with probability at most `(t - 1)/|F|²` | `fold_challenge_le` |

`affine_main` reads: let `δ ≥ 0`, let `ℓ + 1 ≤ n`, let `C⁺ = RS_{ℓ+1}` be `(δ, L)`-list decodable,
and let `N = max(q, (δn + 2)(δn + 1)/2)`; then for every integer `t ≥ N + 1`, for `z` uniform in
`F^m`, `Pr[|A_z| ≥ t] ≤ (q² L)³ ((ℓ + 1)/q)^m / (t (t - 1) (t - N))`, where `q = |F|`, `n` is the
block length, and `|A_z|` is the largest number of DEEP-MCA-bad challenges at `z` over all
`b₁, b₂`.

`fold_challenge_le` is the error of the fold challenge that follows the samples in a protocol that
uses Theorem 5.3. The paper describes no such protocol for affine folds (Section 5 says why), and
none is formalized here.

### The definitions: `BEEP/Affine/Defs.lean`

| paper | Lean (namespace `BEEP.Affine.Setup`, unless the full name is given) |
|---|---|
| the evaluation points, the code dimension, the weights of the fold (Section 5.1) | the structure `BEEP.Affine.Setup` |
| the polynomials of degree less than `k`, as a finite set; the challenge `σ + τ X` of a pair `(σ, τ)` | `BEEP.Affine.polysLT`, `BEEP.Affine.chal` |
| the weights `θ₁(α)`, `θ₂(α)` and the affine fold | `θ₁`, `θ₂`, `affineFold` |
| the code `RS_k` as a set of words | `rsWords` |
| the set `C_θ^{≡2}`; Correlated Agreement with it over `S` up to one position | `Pairs`, `CAUpToOne` |
| `α`-pretender and MCA-bad challenge (Definition 5.1) | `IsPretender`, `MCABad` |
| consistency and DEEP-MCA-bad challenge (Definition 5.2) | `Consistent`, `DeepMCABad` |
| `A_{z, b₁, b₂}` and `|A_z|` | `deepBadChallenges`, `maxDeepBad` |
| the relative Hamming distance; `C⁺` is `(δ, L)`-list decodable (Section 2.2) | `BEEP.Affine.relDist`; `ListDecodable` |
| `N = max(|F|, (δ n + 2)(δ n + 1)/2)` | `BEEP.Affine.boundN` |

The module documentation of the file has the setting and the full dictionary between the paper
and the Lean names.

### The lemmas and the proofs: `BEEP/Affine/Proof.lean`

As in `BEEP/Scalar`, the proofs count with forms of the definitions that have an integer agreement
threshold `s` (agreement sets with `|S| ≥ s`), so that `δ n` becomes `n - s`: `IsPretender'`,
`MCABad'`, `DeepBad`, `ListDecodable'`, `hits`, `maxHits`, in the section `Forms`. These were the
definitions of `Defs.lean` until December 16, 2026. The last section, `Paper`, proves that for
`s = ⌈(1 - δ) n⌉` they are the definitions of the paper.

| paper | Lean (namespace `BEEP.Affine.Setup`) |
|---|---|
| Lemma 5.5, second case of the proof (a line of `C_θ^{≡2}`) | `affine_line_pairs` |
| Lemma 5.5 | `affine_line` |
| Theorem 5.3, for a given choice of `b₁, b₂` at every `z` and the agreement threshold `s` (counting form, probability form) | `affine_main_gen_nat`, `affine_main_gen` |
| Theorem 5.3 for the agreement threshold `s` (counting form, probability form), and the fold challenge | `affine_main_count`, `affine_main_int`, `fold_challenge_le_int` |
| the forms are the definitions of the paper for `s = ⌈(1 - δ) n⌉` | `isPretender_iff`, `mcaBad_iff`, `deepMCABad_iff_deepBad`, `deepBadChallenges_eq`, `maxDeepBad_eq` |
| the list decodability of the paper gives the one of the forms | `listDecodable'_of_listDecodable` |
| the proofs of the four theorems of `Theorem.lean` | `affine_main_proof`, `deepMCABad_iff_proof`, `le_maxDeepBad_iff_proof`, `fold_challenge_le_proof` |

The proof follows the paper step by step: `affine_line` (Lemma 5.5, with the pigeonhole argument
of its first case and the count of pairs of positions of its second case, `pair_count_arith`
being the final arithmetic); `onLine_of_defect_eq_zero` and `defect_eq_zero_of_onLine` (first
step: three tuples on one line iff `U = 0`); `eval_defect_eq_zero` (second step: `φ_z(U) = 0` for
consistent tuples, using that evaluation is multiplicative); `card_collinear_le`,
`card_goodTriples`, `card_goodTriples_le` (third step:
`|A_z| (|A_z| - 1) (|A_z| - N) ≤ |T_z|`, the analogue of Lemma 3.11); `card_pretPts` and
`sum_card_consTriples` (last step: `|P| ≤ |F|² L`, and a nonzero `U` of degree at most `ℓ + 1`
has at most `ℓ + 1` roots in each coordinate of `z`). The structure is that of
`BEEP/Scalar/Proof.lean` (`few_pretenders_on_line` there corresponds to `affine_line_pairs`
here), but neither folder imports the other: the objects differ (polynomials, challenges in
`F × F`).

The integer `N` of the forms, `max(q, (n - s + 2)(n - s + 1)/2)` with `s = ⌈(1 - δ) n⌉`, is at
most the `N` of the paper (`n - s ≤ δ n`), so `affine_main_int` is slightly stronger than the
theorem when `δ n` is not an integer.

### How the formalization differs from the paper's presentation

None of these changes the content of Theorem 5.3; `affine_main` is in the paper's form.

1. **Codewords are polynomials**, as in Section 5.1 of the paper: `RS_e` is Mathlib's
   `degreeLT F e`.
   The pretenders are polynomials of degree at most `ℓ`. The list decodability of `C⁺`
   (`ListDecodable`) counts codewords, that is, words (`rsWords`), with the relative Hamming
   distance; this is the same as counting polynomials when `ℓ + 1 ≤ n` (`card_close_rsWords` in
   `Proof.lean`), which `affine_main` assumes.
2. **Challenges are pairs** `(σ, τ) ∈ F × F`, with the polynomial `chal (σ, τ) = σ + τ X`.
3. **Lines with rational coefficients** (Definition 5.4) are written with a common denominator:
   `θ(α) = P/D + α · Q/D` with polynomials `D ≠ 0`, `P`, `Q`, and "`c` lies on the line at `α`" is
   `D c = P + α Q`. This way the whole proof stays with polynomials (no `RatFunc`). These lines
   are objects of the proof: no statement of `Theorem.lean` mentions them.
4. **The vectors `b₁, b₂`.** `deepBadChallenges z b` is the set `A_{z, b₁, b₂}` of the paper,
   `maxDeepBad z` is the largest `|A_{z, b₁, b₂}|` over all `b = (b₁, b₂)`, and the paper's
   `b₁*, b₂*` are, inside the proof, a function `B` from `z` to pairs (`exists_worst_answers` in
   `Proof.lean`).
5. **DEEP-MCA-bad challenges.** Definition 5.2 asks that `α` is MCA-bad and that some
   `α`-pretender `c` has `(α, c)` consistent. `DeepMCABad` has both conditions; the first one
   follows from the second (`deepMCABad_iff`).
6. **Standing assumptions.** `ℓ ≥ 1` (Section 5.1) and `m ≥ 1` are not needed, and `L ≥ 1` is
   not assumed. `affine_main` assumes `δ ≥ 0` where the paper has `δ ∈ (0, 1)`, and `ℓ + 1 ≤ n`.
   The paper has this last hypothesis only when it defines `RS_e` for `1 ≤ e ≤ n`; the
   statement of Theorem 5.3 does not repeat it. It is needed: without it a codeword of `C⁺` has
   several polynomials of degree at most `ℓ`, while the list size counts codewords.

Not formalized: Remark 5.6.

## Checking them

All the checks in one go:

    lean/check.sh

The script needs `lake` on the `PATH` (elan installs it in `~/.elan/bin`) and the compiled Mathlib
of this Lake project, which `lake exe cache get` downloads into `lean/.lake` (several GB). To use
the Lean toolchain and the Mathlib of another Lake project, give its folder in the environment
variable `BEEP_LAKE_DIR`. The script writes only to the scratch folder `$TMPDIR/beep-lean-check`
(or `/tmp/beep-lean-check`), and it refuses to run while a benchmark campaign holds
`/tmp/bitz-bench.lock`.

It passes `-DautoImplicit=false -DrelaxedAutoImplicit=false`, the options of `lakefile.toml`, to every
`lean` call. In this order, it

1. checks that the `Defs.lean` of `BEEP/Scalar` and of `BEEP/Affine` import Mathlib only and that
   `BEEP/Fold/Defs.lean` imports `BEEP/Scalar/Defs.lean` only; that each `Proof.lean` imports the
   `Defs.lean` of its folder only (`BEEP/Fold/Proof.lean` also `BEEP/Scalar/Theorem.lean`); and
   that the three `Proof.lean` contain no command other than definitions and theorems;
2. checks that Mathlib can be imported, and then type-checks the nine files and compiles them
   into the scratch folder, with `BEEP/Scalar` before `BEEP/Fold`. It does not type-check the
   root file `BEEP.lean`, which only imports the three `Theorem.lean`;
3. checks three files of examples, which import the compiled files, and prints the axioms of 17
   theorems of `BEEP/Affine` (the 4 theorems of its `Theorem.lean`, 12 lemmas of `Proof.lean` and
   1 theorem of the examples), of 38 of `BEEP/Scalar` (the 19 theorems of its `Theorem.lean`,
   10 lemmas of `Proof.lean` and 9 theorems of the examples) and of 82 of `BEEP/Fold` (the 29
   theorems of its `Theorem.lean`, 30 lemmas of `Proof.lean` and 23 theorems of the examples); it
   stops with an error if one of them depends on anything but `propext`, `Classical.choice` and
   `Quot.sound`;
4. checks that the statement of each of the 19 theorems of `BEEP/Scalar/Theorem.lean`, of the 29
   of `BEEP/Fold/Theorem.lean` and of the 4 of `BEEP/Affine/Theorem.lean` mentions only
   declarations of the `Defs.lean` of its folder and of Mathlib (in `BEEP/Fold`, also of
   `BEEP/Scalar/Defs.lean`), and that each of these theorems depends only on the three axioms
   above. This step takes the list of theorems from the compiled files, so it also covers a
   theorem that is added to a `Theorem.lean` later.

The examples:

- **Examples for `BEEP/Affine`**: a `Setup` over `ZMod 5` with the weights `(1, α)` and one
  with the weights `(1 - α, α)` of Section 4. `affine_main` is applied to both with `δ = 1/4`,
  three samples, the trivial list size and `t = 6` (here `N = 5`), every hypothesis proved; and
  to the first one with an assumed list decodability, for any `δ ≥ 0` and any `t ≥ N + 1`.
  `fold_challenge_le` is applied to the second one.
- **Examples for `BEEP/Scalar`**: the Reed-Solomon code of dimension 2 on four points of
  `ZMod 5`, with its symbols in the field itself (with proofs that its encoding map is injective
  and that its relative minimum distance is `3/4`), the univariate zero evader with one sample
  and a proof that `1/5` is an error bound of it, the weights `(1, α)` and `(1 - α, α)`. The
  theorems are applied with every hypothesis proved, with the trivial list sizes and the trivial
  MCA error `1`:
  - `main_thm` for both setups with `δ = 1/4` and no agreement loss, for the thresholds `t = 3`
    and `t = 7/2`, and with `δ = 1/2` and the agreement loss `1`;
  - `main_thm_mca` with `δ = 1/4`, without agreement loss and with the agreement loss `1`;
  - Lemmas 3.7, 3.8 and 3.12 (`card_pretenders_on_line_le`,
    `card_consistentPretenders_on_line_le`, `card_deepBad_not_mcaBad_le`);
  - Theorem 1.2 with `δ = 1/4`, for which `⌊δ n⌋ = 1`, and with `δ = 1/8`, for which `⌊δ n⌋ = 0`.

  And a concrete case in which the definitions are inhabited: for the weights `(1, α)`, the words
  `u₁ = (0, 0, 1, 0)` and `u₂ = (0, 0, -1, 0)`, `δ = 1/4` and no agreement loss, the zero codeword
  is a `1`-pretender with respect to `C^{≡2}`, `α = 1` is a folding challenge of Theorem 1.2 for
  `b₁ = b₂ = 0` and every `z`, and so it is a DEEP-MCA-bad challenge with respect to the
  constraint `(z, 0, 0, 0, 0, 0)`: `|A_z| ≥ 1`.

- **Examples for `BEEP/Fold`**: Theorem 4.6 for `k = 2` rows (`r = 1`), with the same
  Reed-Solomon code, `Z = ZMod 5`, and the chain of zero evaders with one sample in which the
  evader of a `2 × 2` message `g` is `g₁₀ + g₁₁ z + g₂₀ z² + g₂₁ z³`, the evader of a row is
  `g₀ + g₁ z`, and the link map is `ψ(b, b') = b + z² b'`; `δ = 1/4` and no agreement loss. The
  first five items are about the basic form, and the last two about the construction and its
  case without a new oracle.
  - `beep_complete`.
  - `beep_rbr` with every hypothesis proved: the list size `L_1 = 1` (the code is uniquely
    decodable at `δ = 1/4`), the error bound `ε_1 = 1/5`, and `t_1 = 5` (here `N_1 = 2`). The
    errors of this statement are proved to be `κ_sample = 5/12` and `κ_fold,1 = 4/5`. Both are
    below 1, so in this instance the statement is not one that holds for every protocol.
  - `beep_rbr_of_isExtractor` with the same values, `exists_isExtractor`, and
    `IOR.rbrKnowledgeSound_iff` applied to the statement above.
  - `beep_rbr_mca` and `beep_rbr_mca_of_isExtractor` with `δ_0 = 1/4 < Δ(C) = 3/4`, the trivial
    MCA error `1`, the trivial list sizes and `t_1 = 3`; and `foldM_eq_of_caUpTo` in the fold to
    level 1.
  - A second instance with two folds: `k = 4` rows (`r = 2`), the same code, the chain with the
    link maps `ψ_{1,z}(b, b') = b + z⁴ b'` and `ψ_{2,z}(b, b') = b + z² b'`, `δ = 1/8`, the
    agreement loss `s = 1` (so `δ_0 = 5/8`, `δ_1 = 3/8`, `δ_2 = 1/8`), `t_1 = t_2 = 3` and
    `p_2 = 1/2`. `beep_complete`, `beep_rbr` and `beep_rbr_mca` are applied with every
    hypothesis proved, with the trivial list sizes, the trivial error bound `1` of the evaders
    and the trivial MCA error `1`.
  - For the first instance (`k = 2`): `beepBatch_complete` and `beepBatch_rbr` for instances
    with three linear constraints, and `beepSwitch_complete` and `beepSwitch_rbr` for the code
    `Ĉ` that is `C^{≡2}` on its `4 · 2` entries (its symbols are in `ZMod 5`), with two queries,
    three linear constraints and `δ̂ = 1/2`. Every hypothesis is proved: the list sizes
    `L_0 = L_1 = 1` (the codes `C^{≡2}` and `C` are uniquely decodable at `δ = 1/4`), the error
    bounds `ε_0 = 1` (the trivial one) and `ε_1 = 1/5`, and `t_1 = 5`. The errors of these
    statements are proved to be `κ_pin + κ_sample = 1/2 + 5/12 = 11/12`, `κ_query = 1/4`,
    `κ_batch = 1/5` and `κ_fold,1 = 4/5`, all below 1. Also: the two `*_rbr_of_isExtractor`
    statements with the same values, `exists_isExtractorBatch` and `exists_isExtractorSwitch`,
    the numbers of rounds (`3` and `4`), `IOR.rbrKnowledgeSound_iff` applied to the statement
    for `P.beepSwitch`, the two `*_rbr_mca` statements and their `*_of_isExtractor` forms with
    the trivial MCA error `1` and `t_1 = 3`, and `relJ_iff` and `relJRelaxed_iff`.
  - For the second instance (`k = 4`, two folds): `beepBatch_rbr` with two linear constraints,
    and `beepSwitch_rbr` and `beepSwitch_rbr_mca` for the code `Ĉ` that is `C^{≡4}` on its
    entries, with five queries, no linear constraint and `δ̂ = 1/3`; with the trivial list
    sizes, error bounds and MCA errors.

With the trivial list sizes the bounds exceed 1, so the examples that use them show that the
hypotheses can be met and that the theorems apply, not a useful bound. (In the first instance of
`BEEP/Fold` the second part cannot have both errors below 1 with the trivial MCA error:
`κ_sample < 1` needs `t_1 (t_1 - 1)(t_1 - 2) > 25`, so `t_1 ≥ 5`, and `κ_fold,1 < 1` needs
`t_1 + 2 L_0 < 6`.)

The record of the checks. The first three entries are about the two files that held the
formalizations until November 17, 2026, `BEEP/AffineMain.lean` (Theorem 5.3, namespace `BEEP`) and
`BEEP/MainTheorem.lean` (Theorem 3.4, namespace `BEEP.Main`).

- On November 14, 2026, in the repository `random-domain-ligerito`, with `BEEP/AffineMain.lean` at
  `shasum` `a86a02cd3f4d927cf6165255c1885f186b23052d`, Lean printed nothing but the axioms, every
  theorem depending on `[propext, Classical.choice, Quot.sound]`. The same day, a separate agent read
  its definitions and statements against Section 5 of the paper (without the reasoning that
  produced them) and found no mismatch; the Lean statements are the paper's, or slightly stronger.
- On November 16, 2026, in this repository, with `BEEP/AffineMain.lean` at `shasum`
  `aa578a3d2c2525706bd756ba97a699020d8e761d` (only comments differ from the file above: they cite the
  paper's current numbers), the script printed nothing but the axioms. The same day the paper
  became `../paper/main.typ` (it was `typst/deep+.typ`) and `BEEP/MainTheorem.lean` was written.
  With `BEEP/AffineMain.lean` at `shasum` `d484d8253b6ac000e52677b2908441d8ecb4984c` (again only
  comments differ: the new path of the paper) and `BEEP/MainTheorem.lean` at `shasum`
  `0ba955d0d4475ef15d80f14e3d6e70e315d7ce8c`, Lean printed nothing but the axioms, every theorem
  depending on `[propext, Classical.choice, Quot.sound]`, and the script took 35 to 65 s, with the
  machine short of memory.
- The same day, a separate agent read the definitions and statements of `BEEP/MainTheorem.lean`
  against Sections 2.2, 2.3 and 3 of the paper (without the reasoning that produced them; the file
  was at `shasum` `370fff12ea96969b6249e9ffa3740017afa14057`) and found no mismatch: every Lean
  statement is the paper's, or slightly stronger, and `main_thm_delta` is Theorem 3.4 as stated,
  with the paper's hypotheses or weaker ones. Its three remarks on the comments were applied.
  Added after that review, and so not read by it: `satisfiesMCA_ceil_iff`, `card_sub_ceil_le` and
  `main_thm_delta_floor` (the last one after its remark that the paper uses `δ n` as an integer).
  No definition or statement that it read was changed.
- On November 17, 2026 the two files (`BEEP/AffineMain.lean` at `shasum`
  `d484d8253b6ac000e52677b2908441d8ecb4984c`, `BEEP/MainTheorem.lean` at `shasum`
  `4cf6c22bac6be84fa75968070941e68587ed8db9`: the file of November 16 with the author's edit of its
  first comment and a pair of brackets added in `SatisfiesMCA`) became the six files of `BEEP/Scalar` and
  `BEEP/Affine`, by a script that moved every definition, lemma and proof without retyping it.
  A Lean program then compared each of the 273 declarations of the two old files (the definitions
  and theorems, and what Lean generates for them) with the declaration of the same name in the new
  files, up to the names of the namespaces: 269 have the same kind, the same statement (binder
  names and kinds included) and, for the 75 definitions, the same body; the other 4 are auxiliary
  lemmas that Lean generates inside the proofs of four theorems that are now called `x_proof`. The
  new files have 10 more theorems, the `x_proof`, each with the statement of its `x`. So no
  definition and no statement changed. The script printed what the section above describes and
  nothing else, in about a minute.
- Later the same day, after the author remarked that `hits` took a "strategy" (a function `B` from
  `z` to the pairs `(b₁, b₂)`) although no prover appears in Theorem 3.4: `hits` now takes the
  pair itself, so that `hits z b` is the paper's `A_{z, b₁, b₂}`; `maxHits` is written with it, and
  `fold_challenge_le` is stated for every `b` (the same in `BEEP/Affine`). `maxHits` is the same
  function as before: before and after the change, Lean accepts by `rfl` that `maxHits z` is the
  largest number of `α` with `DeepBad z b α` over all `b`. A Lean program printed the 283
  declarations of the six files before and after the change, with `hits` replaced by its
  definition: 273 are identical, and the other 10 are the ones whose own arguments changed (in
  each folder `hits`, `card_hits_le_maxHits`, `fold_challenge_le`, `fold_challenge_le_proof` and an
  auxiliary lemma of its proof). So the statements of the other theorems of the two
  `Theorem.lean` did not change. With the six files at the `shasum`s below, the script printed
  what the section above describes and nothing else, in about a minute, and `lake build`
  succeeded.

  | file | `shasum` |
  |---|---|
  | `BEEP/Scalar/Defs.lean` | `2b6c6c52a230a2a30c7f12c147aa1a8a50d5f37b` |
  | `BEEP/Scalar/Theorem.lean` | `d5457a083972ec2ddb1c54aa63200b46cd6c4e3a` |
  | `BEEP/Scalar/Proof.lean` | `4ecc22c0f29cf6a25861a91855c479eb0d28f928` |
  | `BEEP/Affine/Defs.lean` | `7e100dd7acdccd82d5d8757b334cd38a53d36fe2` |
  | `BEEP/Affine/Theorem.lean` | `846b1a6ad9e67cf1361f693240d23770cae733b0` |
  | `BEEP/Affine/Proof.lean` | `90c38caff0cda0fe2cee885b5c75854faec747e2` |

- On December 9, 2026, `BEEP/Scalar` was rewritten for Section 3 of the paper as of December 8,
  2026 (branch `samples-once-list-free`, commit `8aae3ca`), as the section on Theorem 3.4 above
  describes. The objects of the entries above (`hits`, `maxHits`, `DeepBad`,
  `main_thm_delta_floor`) are gone from `BEEP/Scalar`; `BEEP/Affine` still has its own. The files
  of `BEEP/Affine` were not changed in this revision: they are those of commit `8aae3ca` (two of
  them were edited on November 18 and 19, after the table above). `check.sh` changed in three
  ways that are not about Section 3: it uses the Lean toolchain and the Mathlib of this Lake
  project (v4.36.0) instead of the build of `~/math in lean` (v4.30.0), it no longer type-checks
  `BEEP.lean`, and its last step also checks the axioms of every theorem of the two
  `Theorem.lean`. With `BEEP/Scalar` as it was before the independent read of the next entry (32
  theorems in its `Theorem.lean`), the script exited with status 0 in 2 min 24 s: it printed 14
  and 46 lines of axioms, all `[propext, Classical.choice, Quot.sound]`, and the two lines of its
  last step. Under Mathlib v4.36.0, `BEEP/Affine/Proof.lean` compiles with five deprecation
  warnings (`dif_pos` at line 758, and `Set.mem_setOf_eq` at lines 920, 928, 1014 and 1022).
- The same day, a separate agent read `BEEP/Scalar/Defs.lean` and `BEEP/Scalar/Theorem.lean`
  against Sections 1 to 3 of the paper (without the reasoning that produced them), compiled them,
  and checked the statements and their axioms on its own. It found no mismatch: every definition
  is the paper's notion, and `main_thm_delta`, `main_thm_delta_zero`, `main_thm_delta_mca`,
  `main_thm_delta_mcaBad` and `card_bad_not_mcaBad_le_delta` are Theorem 3.4 and Lemma 3.13 as
  stated, with the paper's hypotheses or weaker ones. It found the two statements of Theorem 1.2
  weaker than the paper's in two ways: the `⌊δ n⌋` in the bound (see the section on Theorem 3.4),
  and a hypothesis `⌊δ n⌋ ≥ 1` that they had at the time. It proved in Lean that the excluded
  case holds. After its read: a version of that proof went into `Proof.lean`
  (`mcaBad_eq_of_card_le`), and the hypothesis was removed from `main_thm_informal` and
  `main_thm_informal_mca`; `maxBad_le` and `main_thm_mca_nat`, which `Proof.lean` already proved,
  were added to `Theorem.lean`; and its five remarks on the comments were applied. So it did not
  read these four statements in their current form. The code of `Defs.lean` is the one that it
  read (only comments changed since), and so is the code of the other 30 statements of
  `Theorem.lean`.
- With the six files at the `shasum`s below (34 theorems in `BEEP/Scalar/Theorem.lean`), the
  script exited with status 0 in 2 min 9 s: it printed 14 and 49 lines of axioms, all
  `[propext, Classical.choice, Quot.sound]`, the two lines of its last step (for the 34 theorems
  of `BEEP/Scalar/Theorem.lean` and the 4 of `BEEP/Affine/Theorem.lean`), and no warning other
  than the five above. `lake build BEEP.Scalar.Theorem BEEP.Affine.Theorem` also succeeded, with
  the same five warnings and Lake's note that Mathlib is designed for the module system. Not run
  in this revision: a plain `lake build`, which also compiles `BEEP/IOP` and ArkLib, so the root
  file `BEEP.lean` was not type-checked (`BEEP/IOP` imports neither `BEEP/Scalar` nor
  `BEEP/Affine`).

  | file | `shasum` |
  |---|---|
  | `BEEP/Scalar/Defs.lean` | `d2c83889d65a2874e2e53c4be0c25254031e7df7` |
  | `BEEP/Scalar/Theorem.lean` | `297ce977e84afc6e0895b77b18a0886d6c5950f3` |
  | `BEEP/Scalar/Proof.lean` | `e8bdadedd72a885a4d8e8e784e97f4cbed3dd24b` |
  | `BEEP/Affine/Defs.lean` | `f6b1336fce44dd6a5ba1c11553f9a34db899220a` |
  | `BEEP/Affine/Theorem.lean` | `75193b0120bee5fa7d8e2fb2178f63c4f5f8e4bd` |
  | `BEEP/Affine/Proof.lean` | `90c38caff0cda0fe2cee885b5c75854faec747e2` |

- On December 16, 2026 the statements of the two folders were compared with the paper (branch
  `samples-once-list-free`, commit `3931d64`), and the two folders were revised as the sections
  above describe: in `BEEP/Scalar`, the definitions of Section 3.1 and the statements of
  Theorem 3.4, of Lemmas 3.7, 3.8 and 3.12 and of Theorem 1.2 with them; in `BEEP/Affine`, the
  proximity parameter `δ` in the definitions and the names of the paper. In both folders the
  earlier definitions are now forms of `Proof.lean`, and a script moved the earlier proofs
  without retyping them. The files of December 9 (the entries above) are on the branch
  `lean-section3`, which was not merged into `samples-once-list-free`: on this branch
  `BEEP/Scalar` goes from the files of November to those of this entry. The theorems that the
  entries above call `main_thm_delta`, `main_thm_delta_mca` and `card_bad_not_mcaBad_le_delta`
  are now `main_thm`, `main_thm_mca` and `card_deepBad_not_mcaBad_le`, stated with the
  definitions of the paper. No longer in `BEEP/Scalar/Theorem.lean`: their variants (`_zero`,
  `_real`, `_mcaBad`), the integer and counting forms (now `main_thm_int`, `main_thm_mca_int`,
  `main_thm_mcaBad_int`, `main_thm_count` and `main_thm_mcaBad_count` in `Proof.lean`), and the
  example of a remark that the paper no longer has (`exists_bad_not_mcaBad`). In
  `BEEP/Affine/Theorem.lean`, `affine_main_delta` is now `affine_main`, and the theorem for an
  integer agreement threshold and its counting form are `affine_main_int` and
  `affine_main_count` in `Proof.lean`. In `BEEP/Affine/Proof.lean` the two deprecated names of
  the entry of December 9 are replaced by the names that Mathlib gives for them
  (`dite_eq_left`, `Set.mem_ofPred_eq`), so the five warnings are gone. In `BEEP.lean` one
  comment changed (the line on `Theorem.lean`).
- The same day two separate agents, started by claude-fable-5-2 without the reasoning of this
  revision, read the definitions and the statements against the paper (apart from the legend of
  the colors, Sections 1 to 3 and Section 5 have the same text at commits `fa24506`, which they
  read, and `3931d64`). They read the files before their comments were corrected as they asked;
  the definitions and the statements have not changed since.
  - The first one read `BEEP/Scalar/Defs.lean` and `BEEP/Scalar/Theorem.lean` in full, against
    Theorem 1.2 and Sections 2.2, 2.3 and 3. It found that the 29 definitions are the notions of
    the paper (`constraintZero` is not in the paper), and that the statements of Theorem 3.4 and
    of Lemmas 3.7, 3.8 and 3.12 are those of the paper with fewer side assumptions. With Lean it
    checked, among other things: restatements of the definitions and of two statements with the
    casts written out, by `rfl`; that with `D = C^{≡2}` and `s = 0` the pretenders are the usual
    ones; `main_thm` written without the supremum; Theorem 1.2 as printed when `δ n` is an
    integer; that the hypotheses of both parts of Theorem 3.4 can be met; and a setup with a
    DEEP-MCA-bad challenge. Its two findings on the paper are in the section on Theorem 3.4
    above: Theorem 1.2 with `(δ n + 1)²` is not obtained for every `δ n` that is not an integer
    (with lemmas of `Proof.lean` it proved the bound with the denominator
    `(⌊δ n⌋ + 1)(⌊δ n⌋ + 2)` for `M = |F|`), and the case `M = ε_MCA |F|` needs the bound of
    Lemma 3.11 for every constraint. It did not run `check.sh` and read about half of
    `Proof.lean`.
  - The second one read `BEEP/Affine/Defs.lean` and `BEEP/Affine/Theorem.lean` in full, against
    Section 5. It wrote its own transcription of Section 5.1, of Definitions 5.1 and 5.2 and of
    Theorem 5.3, with codewords as words, challenges as polynomials and all the hypotheses of
    the paper, and it proved in Lean that the definitions of `Defs.lean` are the transcribed
    ones when `ℓ + 1 ≤ n` and that `affine_main` implies the transcribed theorem. It also
    checked instances over `ZMod 5` and `ZMod 7`: the hypotheses can be met, the bound can be
    below `1`, and the event can have positive probability. It noted that the paper never
    writes the hypothesis `ℓ + 1 ≤ n` out. It did not audit `Proof.lean` or this README.
  - Their test files are not part of this folder.
- With the six files at the `shasum`s of the first table below (the files of `BEEP/Scalar` changed
  later that day, see the entries after that table), the script exited with status 0 in
  1 min 17 s, with
  `BEEP_LAKE_DIR` set to another checkout of this repository that has the compiled Mathlib: it
  printed 17 and 38 lines of axioms, all `[propext, Classical.choice, Quot.sound]`, the two
  lines of its last step (for the 19 theorems of `BEEP/Scalar/Theorem.lean` and the 4 of
  `BEEP/Affine/Theorem.lean`), and no warning. Not run in this revision: `lake build`, neither
  for the six files nor for everything that `BEEP.lean` imports.
- The same day, the three files of `BEEP/Scalar` were compiled in two copies that are not part
  of this folder (see point 10 of the differences in the section on Theorem 3.4): one with the
  symbols of the code in an arbitrary `F`-vector space, and one in which, in addition, the
  messages are indexed by an arbitrary finite type. In both, the 19 theorems of `Theorem.lean`
  depend only on the three standard axioms.

  | file | `shasum` |
  |---|---|
  | `BEEP/Scalar/Defs.lean` | `c2a449052cbcb4ece597627bfe0aa271e29fef17` |
  | `BEEP/Scalar/Theorem.lean` | `17e90ef0105ba15427cb31dafffc633e662f68ea` |
  | `BEEP/Scalar/Proof.lean` | `a12cebf27f8e0cb8fae884861f78e4ab662127f2` |
  | `BEEP/Affine/Defs.lean` | `e293c8bf555cd645f4b6e481fac9d47060213de0` |
  | `BEEP/Affine/Theorem.lean` | `8e92b9b1f48e698535237e0c54d2bcb705cdf8c5` |
  | `BEEP/Affine/Proof.lean` | `13ef7b2bc5a21d83b2930f88a0f30af9eec5c148` |

- Later on December 16, 2026, `BEEP/Fold` was written (Theorem 4.6, for the paper at commit
  `4d9a040` of the branch `samples-once-list-free`), as the section on Theorem 4.6 above
  describes, and `BEEP/Scalar` was generalized for it (point 10 of the differences in the
  section on Theorem 3.4): a script changed the types in its three files, and its comments were
  updated. The 19 statements of `BEEP/Scalar/Theorem.lean` are those of the entry above, for
  the more general codes. The files of `BEEP/Affine` did not change. In `BEEP.lean` the comment
  and one import are new. `check.sh` compiles the three new files after those of
  `BEEP/Scalar`, has examples for them, and checks their imports and their statements.
- The same day two separate agents, started by claude-fable-5-2 without the reasoning of this
  revision, read `BEEP/Fold/Defs.lean` and `BEEP/Fold/Theorem.lean` against Sections 2.4 and
  4.1 of the paper (commit `4d9a040`).
  - The first one compared Definitions 2.9, 2.11 and 2.12 and the statement of Theorem 4.6 with
    the Lean ones: the quantifiers, the transcripts in the two conditions of Definition 2.12,
    the three conditions of a knowledge state function, the relations and their relaxations,
    the errors by round, and the hypotheses of the two parts. It found no mismatch, and it made
    four points. Definition 2.12 does not bound the extractor, so the Lean statement, like the
    definition, is equivalent to a form without an extractor (it proved this in Lean), and the
    sentence of the theorem on the running time of the extractor has no Lean counterpart. The
    theorem needs `k ≥ 2`. The first part holds without `δ_0 < Δ(C)`. Section 2.4 takes the
    verifier's messages in `{0,1}^(r_j)`. It did not read the proofs.
  - The second one compared Construction 4.3 line by line with `Setup.beep` (the checks, the
    updates of `μ`, `v`, `b` and `f`, the output, the halves and the indices) and the parameters
    of the theorem with `δAt`, `epsDeep` and `errors`, with 46 restatements that Lean accepts,
    many of them by `rfl`. It found no mismatch. It wrote the instance with two folds of the
    examples of `check.sh`, and it found the values of the first instance for which the errors
    of the first part are below `1`.
  - After these reads, and in answer to the first point: `IOR.RBRKnowledgeSound` was written
    with the new definitions `IOR.Extractor` and `IOR.RBRErrors` (it is the same statement);
    `agreeSet`, `cttOf`, `FoldExtracts`, `IsExtractor` and an instance for `StateWit` were added
    to `Defs.lean`; and `beep_rbr_of_isExtractor`, `beep_rbr_mca_of_isExtractor`,
    `exists_isExtractor`, `foldM_eq_of_caUpTo` and `IOR.rbrKnowledgeSound_iff` were added to
    `Theorem.lean`. The agents did not read these. The other definitions, and the statements
    `beep_complete`, `beep_rbr`, `beep_rbr_mca`, `beep_rounds` and the four reading aids, are
    those that they read (only comments changed, and the proof that the encoding of `C_j` is
    injective moved inside `Setup.code`).
  - Their test files are not part of this folder.
- With the nine files at the `shasum`s of the second table below, the script exited with status 0
  in 1 min 42 s, with `BEEP_LAKE_DIR` set to another checkout of this repository that has
  the compiled Mathlib: it
  printed 17, 38 and 37 lines of axioms, all `[propext, Classical.choice, Quot.sound]`, the
  three lines of its last step (for the 19 theorems of `BEEP/Scalar/Theorem.lean`, the 13 of
  `BEEP/Fold/Theorem.lean` and the 4 of `BEEP/Affine/Theorem.lean`), and no warning. Not run in
  this revision: `lake build`, neither for the nine files nor for everything that `BEEP.lean`
  imports.

  | file | `shasum` |
  |---|---|
  | `BEEP/Scalar/Defs.lean` | `623041ae4df45075b10897eb909c1ebb871f349d` |
  | `BEEP/Scalar/Theorem.lean` | `d8213abfcf5d4e13f3cecbaa1734e150df06d7bf` |
  | `BEEP/Scalar/Proof.lean` | `2b1fedc26866fe6a0fb71b61c561e0aaf3900646` |
  | `BEEP/Fold/Defs.lean` | `ff17628cb415b30b944eec1e0ad96d1585bef372` |
  | `BEEP/Fold/Theorem.lean` | `c67bb6273635f3cecfba6d0f5e6ba499bd034a02` |
  | `BEEP/Fold/Proof.lean` | `8d0e9a9a06068c9a52400d4996b92ca95e3154b7` |
  | `BEEP/Affine/Defs.lean` | `e293c8bf555cd645f4b6e481fac9d47060213de0` |
  | `BEEP/Affine/Theorem.lean` | `8e92b9b1f48e698535237e0c54d2bcb705cdf8c5` |
  | `BEEP/Affine/Proof.lean` | `13ef7b2bc5a21d83b2930f88a0f30af9eec5c148` |

- On December 18, 2026, `BEEP/Fold` was extended to Construction 4.3 and Theorem 4.6 of the
  paper at commit `c77ddc0` of the branch `samples-once-list-free`, as the section on
  Theorem 4.6 above describes: the two new protocols `P.beepSwitch` and `P.beepBatch`, their
  definitions, 16 new statements and their proofs. The definitions and the statements of
  December 16 did not change: a Lean program compared a structural hash (`Expr.hash`) of the
  type and of the value of each of the 192 constants of the compiled `BEEP/Fold/Defs.lean` and
  `BEEP/Fold/Theorem.lean` of the entry above with the new ones, and all are equal. In
  `BEEP/Fold/Proof.lean` the proofs of the basic form were reorganized, so that the fold rounds
  are proved once for the three protocols. In `BEEP/Scalar/Theorem.lean` one sentence of a
  comment changed, and in `BEEP.lean` its comment. `check.sh` has the examples for the new
  statements and prints the axioms of more theorems. The files of `BEEP/Affine` and the other
  two files of `BEEP/Scalar` did not change.
- The same day two separate agents, started by claude-fable-5-2 without the reasoning of this
  revision, read the new definitions and statements against the paper (Sections 2.4, 4.1 and
  4.2, which are those of commit `c77ddc0`), each with test files that Lean accepts and a
  control file of false restatements that Lean rejects.
  - The first one compared Construction 4.3 with the new definitions: the rounds and the types
    of the messages, every entry of a transcript that the definitions use, the linear claims
    of Round 2 and their combination in Round 3, the claim after `γ`, the fold rounds, the
    verifier and its output, the honest prover, and the relations. It found no mismatch.
  - The second one compared Theorem 4.6 with the statements: each hypothesis, the relaxation,
    the error of each round and the number of rounds, for the construction and for the two
    cases of the last paragraph, the extractors, and whether a statement could hold for a
    trivial reason. It restated the two parts for `P.beepSwitch` and for `P.beepBatch` with
    the errors, the relations and the hypotheses written out, and it tried `Q = 0`, `J = 0`,
    `r = 0`, `δ̂ < 0` and `δ̂ = 1`. It found no mismatch.
  - Both made points on the comments, which were applied: a sentence on the verifier's
    messages that was out of date, docstrings that described the basic form only, the scope
    of `relJ_iff` and `relJRelaxed_iff`, the hypothesis `δ_0 < Δ(C)` in the sentence on the
    extractor of the paper, the reading of `Ĉ = C^{≡k}` as a code with its symbols in `F`, and
    the name of the input oracle in the definitions (`gHat`; it was `g`, which is the paper's
    name of the witness). After their reads only comments and that name changed: the 276
    constants of the two compiled files have the same hashes as in the version that they read,
    and their test files still compile.
  - They did not read `BEEP/Fold/Proof.lean`. Their test files are not part of this folder.
- With the nine files at the `shasum`s of the third table below, the script exited with status
  0 in 1 min 13 s, with `BEEP_LAKE_DIR` set to a Lake project in a scratch folder that has the
  compiled Mathlib v4.36.0: it printed 17, 38 and 82 lines of axioms, all
  `[propext, Classical.choice, Quot.sound]`, the three lines of its last step (for the 19
  theorems of `BEEP/Scalar/Theorem.lean`, the 29 of `BEEP/Fold/Theorem.lean` and the 4 of
  `BEEP/Affine/Theorem.lean`), and no warning. Not run in this revision: `lake build`, neither
  for the nine files nor for everything that `BEEP.lean` imports.

  | file | `shasum` |
  |---|---|
  | `BEEP/Scalar/Defs.lean` | `623041ae4df45075b10897eb909c1ebb871f349d` |
  | `BEEP/Scalar/Theorem.lean` | `7f4649a35ec07c3882fda7bfdd303054e12fa44f` |
  | `BEEP/Scalar/Proof.lean` | `2b1fedc26866fe6a0fb71b61c561e0aaf3900646` |
  | `BEEP/Fold/Defs.lean` | `c0a56c0d6df2e24079b6ad590517dc005d8003c3` |
  | `BEEP/Fold/Theorem.lean` | `85a969d077e9eb0c989bfa572ff94b66d23a22bc` |
  | `BEEP/Fold/Proof.lean` | `1035ea108190fc6dba844e7547b5cc485196b18d` |
  | `BEEP/Affine/Defs.lean` | `e293c8bf555cd645f4b6e481fac9d47060213de0` |
  | `BEEP/Affine/Theorem.lean` | `8e92b9b1f48e698535237e0c54d2bcb705cdf8c5` |
  | `BEEP/Affine/Proof.lean` | `13ef7b2bc5a21d83b2930f88a0f30af9eec5c148` |

By hand, with Lake. `lake exe cache get` downloads and unpacks the compiled Mathlib v4.36.0
(several GB) into `lean/.lake`. Then

    cd lean && lake build BEEP.Scalar.Theorem BEEP.Fold.Theorem BEEP.Affine.Theorem

compiles the nine files, in the order of their imports, and writes only to `.lake/build` (tested on
December 9, 2026, for the six files of that day, with the Mathlib cache already in `.lake`; not
tested since `BEEP/Fold` exists). After that, a file can be checked
alone:

    cd lean && lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false BEEP/Scalar/Theorem.lean

No output means that the file type-checks. This is also what the Lean extension of VS Code does
when a file of this folder is opened.

A plain `lake build` compiles everything that `BEEP.lean` imports, that is the nine files. It was
last run for the two formalizations alone on November 17, 2026, and it was not run for this
revision.
