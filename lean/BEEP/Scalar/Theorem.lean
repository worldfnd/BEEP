-- [AI-drafted (claude-fable-5-2), 2026-11-16, at the author's request, as part of
-- `BEEP/MainTheorem.lean`, the formalization of Theorem 3.4 (`t:main_thm`) of `paper/main.typ`.
-- AI-revised (claude-fable-5-2), 2026-11-17, at the author's request: that file is now the three
-- files `BEEP/Scalar/Defs.lean` (the definitions that the statement of the theorem uses),
-- `BEEP/Scalar/Theorem.lean` (this one: the statements) and `BEEP/Scalar/Proof.lean` (the lemmas,
-- the other definitions and the proofs).]
-- [AI-revised (claude-fable-5-2), 2026-12-09, at the author's request: the statements became
-- those of Section 3 of the paper as of December 8, 2026 (the agreement loss, the second part of
-- the theorem, Theorem 1.2).]
-- [AI-revised (claude-fable-5-2), 2026-12-16, at the author's request, which was to check that
-- the Lean statements are those of the paper, whose statements had changed, and to follow the
-- definitions of the paper. Every statement of this file is now written with the definitions of
-- Section 3.1 of the paper as of December 16, 2026 (`BEEP/Scalar/Defs.lean`): the proximity
-- parameter `δ`, the pretenders and the MCA-bad elements with respect to a set of pairs of
-- codewords, constraints and constrained codes, consistency, and the DEEP-MCA-bad challenges.
-- The two parts of Theorem 3.4 have the real threshold `t` of the paper. New: Lemmas 3.7 and 3.8.
-- No longer stated here: the forms with an integer agreement threshold and the counting forms
-- (they are lemmas of `BEEP/Scalar/Proof.lean`), two sentences that Theorem 3.4
-- no longer has ("With `s = 0` ..." and "More precisely ..."), and the example of a remark that
-- the paper no longer has. Please review the statements against the paper.]
-- [AI-revised (claude-fable-5-2), 2026-12-16, at the author's request, which was to formalize
-- Theorem 4.6 (`BEEP/Fold`): the symbols of the code are now in any `F`-vector space `A` (they
-- were in `F`), and a message is indexed by any finite type `κ` (it was indexed by `Fin ℓ`), so
-- that Section 3 applies to the interleaved codes `C^{≡ k/2^j}` of Section 4.1, as the proof of
-- Theorem 4.6 needs. `Setup F ι Z` became `Setup F A κ ι Z`, and its field `ℓ` is gone. With
-- `A = F` and `κ = Fin ℓ` this is the setting of Section 3 as the paper states it. The statements
-- did not change otherwise.]
-- [AI-revised (claude-fable-5-2), 2026-12-18: one sentence of the module documentation, on
-- `fold_challenge_le`, says again that Theorem 4.6 is formalized in `BEEP/Fold` (a merge had
-- brought back its older text). Nothing else changed.]
-- [AI-revised (claude-fable-5-2), 2026-12-22, after the author renamed the folder `BEEP/Fold`
-- (Theorem 4.6) to `BEEP/IOR`: three sentences of the module documentation have the new name.
-- Nothing else changed.]

-- A line starting with `--` is a comment, which Lean ignores. The reading guide of
-- `BEEP/Scalar/Defs.lean` explains the notation.

-- Load the proofs. `BEEP/Scalar/Proof.lean` loads `BEEP/Scalar/Defs.lean` (the definitions), which
-- loads Mathlib.
import BEEP.Scalar.Proof

/-!
# BEEP with scalar challenges: Theorem 3.4

The statement of Theorem 3.4 of the BEEP paper (`paper/main.typ`, Section 3, "Better Elimination
of Pretenders", label `t:main_thm`, "For most `z ∈ Z`, there are few DEEP-MCA-bad challenges
`α ∈ F`"), about the objects defined in `BEEP/Scalar/Defs.lean`. Read that file first: its module
documentation has the setting, the dictionary between the paper and Lean, and a guide to the
notation. This file also states Theorem 1.2, the informal version of the theorem in the
introduction, and the lemmas of Section 3 whose statements use only the definitions of
Section 3.1.

Every proof in this file is one line: it calls the theorem of `BEEP/Scalar/Proof.lean` that has
the same name followed by `_proof`. Lean checks these proofs when it compiles this file, and
`lean/check.sh` verifies that no statement below mentions a definition of
`BEEP/Scalar/Proof.lean`, and that none depends on `sorry` or on an axiom other than the three
standard ones. So the statements below are proved, and to know what they say it is enough to read
this file and `BEEP/Scalar/Defs.lean`.

The numbers of theorems, lemmas and definitions are those of the PDF compiled from
`paper/main.typ` on December 16, 2026 (branch `samples-once-list-free`, commit `fa24506`).

## The statements

All the names below are in the namespace `BEEP.Scalar.Setup`. In all of them `u₁, u₂` are two
words, `δ` is the proximity parameter and `s` is the agreement loss.

**Theorem 3.4.** Let `δ ≥ 0`, let `C` be `(δ, L)`-list decodable, let `ε` be an error bound of
the zero evader, and let `N = max(2, 1 + δ n/(s + 1))`. For a constraint `ctt`, `A_ctt` is the
set of the DEEP-MCA-bad challenges with respect to `ctt` and `u₁, u₂`, and `|A_z|` is the largest
`|A_ctt|` among the constraints `ctt` whose first entry is `z`.

* `main_thm` (first part): for every real number `t ≥ N + 1`, for `z` uniform in `Z`,
  `Pr[|A_z| ≥ t] ≤ (|F| L)³ ε / (t (t - 1) (t - N))`.
* `main_thm_mca` (second part): if moreover `C` has `δ`-MCA error `ε_MCA`, `δ + s/n < Δ(C)`, and
  `C^{≡2}` is `(δ + s/n, L₂)`-list decodable, then for every real number `t ≥ N + 1`,
  `Pr[|A_z| ≥ t + 2 L₂] ≤ (ε_MCA |F| L)³ ε / (t (t - 1) (t - N))`.

**The lemmas of Section 3 on the pretenders.**

* `line_eq_fold` (Lemma 3.7, the sentence that introduces `c₁, c₂`): a parameterized line
  `θ(α) = c + α c'` is `θ(α) = θ₁(α) c₁ + θ₂(α) c₂` for exactly one pair of codewords
  `(c₁, c₂)`. The two lemmas below are stated for a line given by such a pair.
* `card_pretenders_on_line_le` (Lemma 3.7): if `(c₁, c₂) ∈ D`, at most `1 + δ n/(s + 1)`
  elements `α` are such that `θ(α)` is an `α`-pretender with respect to `u₁, u₂` and `D`.
* `card_consistentPretenders_on_line_le` (Lemma 3.8): for every constraint, at most `N` elements
  `α` are such that `θ(α)` is a consistent `α`-pretender.
* `card_deepBad_not_mcaBad_le` (Lemma 3.12): if `δ + s/n < Δ(C)` and `C^{≡2}` is
  `(δ + s/n, L₂)`-list decodable, at most `2 L₂` DEEP-MCA-bad challenges with respect to a
  constraint are not MCA-bad with respect to `C^{≡2}`.

The other lemmas of Section 3 are about objects that only the proof uses (the vector `U`, the
sets `P` and `T_z`), which `BEEP/Scalar/Proof.lean` defines. They are proved there: Lemma 3.9 is
`defect_eq_zero_iff`, Lemma 3.10 is `Setup.evader_defect_eq_zero`, and Lemma 3.11 is
`Setup.third_moment_bound`.

**Theorem 1.2**, the informal version of Theorem 3.4 in the introduction.

* `main_thm_informal` (`M = |F|`) and `main_thm_informal_mca` (`M = ε_MCA |F|`): without agreement
  loss, `Pr[max_{b₁, b₂} |A_{z, b₁, b₂}| > ⌊δ n⌋ + 1] ≤ (M L)³/(⌊δ n⌋ + 1)² · ε`. When `δ n` is an
  integer this is Theorem 1.2 as stated; see "Theorem 1.2" below for the other case.
* `pretChallenges_subset`: the folding challenges of the sets `A_{z, b₁, b₂}` are DEEP-MCA-bad
  challenges with respect to the constraint `(z, 0, 0, b₁, b₂, 0)` (Section 1.1, the paragraph
  "Linear claims").

**How the definitions read** (reading aids; they are not part of the theorem).

* `eval_pairPoly`, `pairPoly_natDegree_le`: the polynomial `R.pairPoly c₁ c₂ v₁ v₂`, which
  `BEEP/Scalar/Defs.lean` writes with four terms, has the value `⟨c_α, v_α⟩` at every `α`, and
  degree at most `2`. It is the polynomial `⟨c_X, v_X⟩` of the paper.
* `consistent_fold_of_mem` (the note in Definition 3.3): if `(c₁, c₂)` belongs to the constrained
  code of `ctt`, then `(α, c_α)` is consistent with `ctt` for every `α`.
* `deepMCABad_iff`: `α` is a DEEP-MCA-bad challenge exactly when there is a consistent
  `α`-pretender.
* `le_maxDeepBad_iff`: `|A_z| ≥ t` exactly when some constraint whose first entry is `z` has at
  least `t` DEEP-MCA-bad challenges.
* `isPretender_of_subset`, `mcaBad_of_subset`: for `D ⊆ D'`, a pretender (an MCA-bad element)
  with respect to `D'` is one with respect to `D`. So an element that is MCA-bad with respect to
  `C^{≡2}`, the standard notion, is MCA-bad with respect to every constrained code.
* `mcaBad_zero_of_mcaBad`, `mcaError_of_zero`: an element that is MCA-bad with agreement loss `s`
  is MCA-bad without agreement loss, and so an error of `δ`-MCA without agreement loss is one
  with agreement loss `s` ("with agreement loss `s`, or without it", in Theorem 3.4).

**How the theorem is used** (Remark 3.5).

* `fold_challenge_le`: if `|A_z| < t`, then for every constraint whose first entry is `z` a
  uniform challenge is DEEP-MCA-bad with probability at most `(t - 1)/|F|`. This is the term
  `(t_j - 1)/|F|` of the errors of Theorem 4.6, which is formalized in `BEEP/IOR`.

## How the statements are written

* `|F|`, `n` and `|Z|` are `Fintype.card F`, `Fintype.card ι` and `Fintype.card Z`.
* A probability over a uniform `z ∈ Z` is the number of the `z` with the property divided by
  `|Z|`: `((univ.filter fun z : Z => ...).card : ℝ) / Fintype.card Z`.
* `(k : ℝ)` is the natural number `k` viewed as a real number: the bounds are computed in `ℝ`.
* `N` is `boundN (Fintype.card ι) δ s`, a real number.
* `|A_z|` is `R.maxDeepBad u₁ u₂ δ s z`. The paper takes a constraint `ctt*` whose set `A_ctt` has
  maximal size and lets `A_z = A_{ctt*}`; the theorem only mentions its size.
* The alphabet `A` of the code (an `F`-vector space) and the finite set `κ` that indexes a
  message are arguments of every statement: a word is `u : ι → A` and a message is `c : κ → F`.
  Section 3 of the paper has `A = F` and `κ = {1, ..., ℓ}`; `BEEP/IOR` uses the statements for
  the interleaved codes of Section 4.1, whose symbols are columns.
* A codeword is given by its message: the pretender `c`, the pairs of a set `D` and the pairs of
  a list are elements of `F^ℓ`, and the codeword is `R.enc c`. The encoding map is injective.
* "`C` is `(δ, L)`-list decodable" is `R.ListDecodable δ L`, and "`C^{≡2}` is
  `(δ + s/n, L₂)`-list decodable" is `R.ListDecodable₂ (δ + s / Fintype.card ι) L₂`. In the
  second one a position counts as different when the two pairs differ there in some entry.
* "`C` has `δ`-MCA error `ε_MCA`" is `R.MCAError R.allPairs δ s εM`, with the agreement loss `s`
  of the theorem; `R.allPairs` is `C^{≡2}`. An error without agreement loss is also such an error
  (`mcaError_of_zero`).
* "`δ + s/n < Δ(C)`" is `R.LtMinDist (δ + s / Fintype.card ι)`: any two distinct codewords are at
  relative distance larger than `δ + s/n`.

## Theorem 1.2

Theorem 1.2 says that, except with probability `ε_BEEP,1 = (M L)³/(δ n + 1)² · ε_evader` over
`z`, every set `A_{z, b₁, b₂}` has at most `ε_BEEP,2 · |F| = ⌊δ n⌋ + 1` elements.
`main_thm_informal` and `main_thm_informal_mca` have `(⌊δ n⌋ + 1)²` in place of `(δ n + 1)²`.

* When `δ n` is an integer, the two bounds are the same.
* When `δ n > 1` is not an integer, the bound of the paper is the smaller one, and we do not
  obtain it from Theorem 3.4. The event is `|A_z| ≥ ⌊δ n⌋ + 2` at best, and Theorem 3.4, whose
  `N` is `δ n + 1`, needs `t ≥ δ n + 2 > ⌊δ n⌋ + 2`. The proof of the theorem works with the
  integer `1 + ⌊δ n⌋` in place of `N` (the number of pretenders on a line is an integer), and for
  `t = ⌊δ n⌋ + 2` it gives the denominator `(⌊δ n⌋ + 2)(⌊δ n⌋ + 1)`, which can be smaller than
  `(δ n + 1)²`: for `δ n = 1.9` it is `6`, against `8.41`. The paper says that Theorem 3.4 gives
  the errors of Theorem 1.2 "when `δ n ≥ 1` is an integer".
* When `⌊δ n⌋ = 0`, that is, `δ n < 1`, the bound does not follow from Theorem 3.4: its `N` is at
  least `2`, so its thresholds are `t ≥ 3`, and the event here is that some `A_{z, b₁, b₂}` has
  at least `2` elements. The bound holds for another reason. An agreement set then has all the
  `n` positions, and so at most one element of `F` is MCA-bad (`mcaBad_eq_of_card_le` in
  `BEEP/Scalar/Proof.lean`). So every `A_{z, b₁, b₂}` has at most one element, and the event of
  Theorem 1.2 is empty.

For `M = ε_MCA |F|` the bound does not follow from the statement of Theorem 3.4, whose second
part has the term `2 L₂`. It follows from its proof, in this form: for every constraint `ctt`
with first entry `z`, the proof bounds the number of the DEEP-MCA-bad challenges with respect to
`ctt` that are MCA-bad with respect to `C^{≡2}` (`maxBadMCA` in `BEEP/Scalar/Proof.lean` is the
largest of these numbers). The folding challenges of `A_{z, b₁, b₂}` are such challenges for the
constraint `(z, 0, 0, b₁, b₂, 0)`. The paper states the bound for the set `A_z^MCA` of the
elements of `A_z` that are MCA-bad, where `A_z` is the set of one constraint with the most
DEEP-MCA-bad challenges. The constraint `(z, 0, 0, b₁, b₂, 0)` can be another one, so the bound
is needed, as here, for every constraint; the argument of the paper is the same for each of
them. In Theorem 1.2 the weights are `(1, α)`, and here they are the weights of the setting.

## What is not formalized, and what is not assumed

Not formalized: Remark 3.5 beyond `fold_challenge_le`, Remark 3.13 (two batches of samples),
Remark 3.14, and Section 4 except for Theorem 4.6, which is formalized in `BEEP/IOR`. Also
not stated here: the bound that the paper gives after
Theorem 1.2 for a uniform pair `(z, α)` (a union bound from Theorem 1.2); and the errors of the
zero evaders of Section 2.3 and the list sizes of the codes, which the statements take as the
hypotheses `ε`, `L` and `L₂`.

Not needed, and so not assumed: that `n` is a power of two, that `δ < 1` (and `δ < Δ(C)` in
Theorem 1.2), that `ε ≤ 1`, that `L ≥ 1`, and that `t` is an integer. The statements that bound
a probability or a number of challenges assume `δ ≥ 0`, where the paper takes `δ ∈ (0, 1)`.
-/

-- `open Finset` lets us write `univ`, `filter`, `card`, ... instead of `Finset.univ`,
-- `Finset.filter`, `Finset.card`, ... (Mathlib's library on finite sets), and `open Polynomial`
-- does the same for polynomials (`natDegree`, `eval`).
open Finset Polynomial

-- All names defined below get the prefix `BEEP.Scalar.` (e.g. `BEEP.Scalar.Setup.main_thm`). The
-- namespace is closed by `end BEEP.Scalar` at the end of the file.
namespace BEEP.Scalar

-- Classical logic: every statement `P` may be treated as decidable (true or false). Lean needs
-- this to form `U.filter P` when no algorithm deciding `P` is provided.
open Classical

-- Standing assumptions, added as arguments to every definition and theorem below that uses them.
-- `F` is a finite field: a type with a field structure (`Field F`) and finitely many elements
-- (`Fintype F`, which provides `univ : Finset F` and the number `Fintype.card F`).
variable {F : Type*} [Field F] [Fintype F]
-- `ι` is the finite set of positions of a word, and `n = Fintype.card ι`.
variable {ι : Type*} [Fintype ι]
-- `A` is the alphabet of the code, an `F`-vector space: an abelian group (`AddCommGroup A`) with
-- a scalar multiplication by `F` (`Module F A`). Section 3 of the paper has `A = F`.
variable {A : Type*} [AddCommGroup A] [Module F A]
-- `κ` is the finite set that indexes a message, and `ℓ = Fintype.card κ` is the dimension of the
-- code. Section 3 of the paper has `κ = {1, ..., ℓ}`.
variable {κ : Type*} [Fintype κ]
-- `Z` is the finite set that indexes the zero evader. The theorems that speak of a probability
-- over `z ∈ Z` also assume that `Z` is nonempty (`[Nonempty Z]`), as Definition 2.2 does.
variable {Z : Type*} [Fintype Z]

namespace Setup

-- `R` is the data of the setting. Every definition and theorem below that mentions `R` takes it
-- as its first explicit argument, written with a dot: `R.fold`, `R.IsPretender`, ...
variable (R : Setup F A κ ι Z)

-- From here to the end of the file `u₁ u₂` are the two words. A theorem takes them as arguments
-- only if its statement mentions them.
variable (u₁ u₂ : ι → A)

/-! ### Theorem 3.4 -/

/-- **Theorem 3.4, first part.** Let `δ ≥ 0` (the paper takes `δ ∈ (0, 1)`), let `C` be
`(δ, L)`-list decodable (`hL`), let `ε` be an error bound of the zero evader (`hε`), let `s` be
the agreement loss, and let `N = max(2, 1 + δ n/(s + 1))`. Then for every real number
`t ≥ N + 1` and `z` uniform in `Z`,
`Pr[|A_z| ≥ t] ≤ (|F| L)³ ε / (t (t - 1) (t - N))`. -/
-- (By `le_maxDeepBad_iff` below, "`|A_z| ≥ t`" says, for a natural number `t`, that some
-- constraint whose first entry is `z` has at least `t` DEEP-MCA-bad challenges. So the theorem
-- says: except with this probability over `z`, every constraint `(z, v₁, v₂, b₁, b₂, h)` has fewer
-- than `t` DEEP-MCA-bad challenges. The two words are fixed before `z` is sampled; the rest of
-- the constraint is not.)
theorem main_thm [Nonempty Z] {δ ε : ℝ} (hδ : 0 ≤ δ) (s L : ℕ) (t : ℝ)
    (hL : R.ListDecodable δ L) (hε : R.IsErrorBound ε)
    (ht : boundN (Fintype.card ι) δ s + 1 ≤ t) :
    ((univ.filter fun z : Z => t ≤ (R.maxDeepBad u₁ u₂ δ s z : ℝ)).card : ℝ) /
        Fintype.card Z ≤
      ((Fintype.card F : ℝ) * L) ^ 3 * ε /
        (t * (t - 1) * (t - boundN (Fintype.card ι) δ s)) :=
  R.main_thm_proof u₁ u₂ hδ s L t hL hε ht

/-- **Theorem 3.4, second part.** Under the hypotheses of `main_thm`, assume moreover that `C` has
`δ`-MCA error `ε_MCA` with agreement loss `s` (`hMCA`), that `δ + s/n < Δ(C)` (`hΔ`), and that
`C^{≡2}` is `(δ + s/n, L₂)`-list decodable (`hL₂`). Then for every real number `t ≥ N + 1` and `z`
uniform in `Z`, `Pr[|A_z| ≥ t + 2 L₂] ≤ (ε_MCA |F| L)³ ε / (t (t - 1) (t - N))`. -/
-- (An error of `δ`-MCA without agreement loss also satisfies `hMCA`, see `mcaError_of_zero`.)
theorem main_thm_mca [Nonempty Z] {δ ε εM : ℝ} (hδ : 0 ≤ δ) (s L L₂ : ℕ) (t : ℝ)
    (hL : R.ListDecodable δ L) (hMCA : R.MCAError R.allPairs δ s εM)
    (hΔ : R.LtMinDist (δ + s / Fintype.card ι))
    (hL₂ : R.ListDecodable₂ (δ + s / Fintype.card ι) L₂)
    (hε : R.IsErrorBound ε) (ht : boundN (Fintype.card ι) δ s + 1 ≤ t) :
    ((univ.filter fun z : Z => t + 2 * L₂ ≤ (R.maxDeepBad u₁ u₂ δ s z : ℝ)).card : ℝ) /
        Fintype.card Z ≤
      (εM * Fintype.card F * L) ^ 3 * ε /
        (t * (t - 1) * (t - boundN (Fintype.card ι) δ s)) :=
  R.main_thm_mca_proof u₁ u₂ hδ s L L₂ t hL hMCA hΔ hL₂ hε ht

/-! ### The lemmas of Section 3 on the pretenders -/

/-- **Lemma 3.7, the sentence that introduces `c₁, c₂`.** A parameterized line `θ(α) = c + α c'`
(Definition 3.6) is `θ(α) = θ₁(α) c₁ + θ₂(α) c₂` for exactly one pair of codewords `(c₁, c₂)`:
"they exist and are unique because `a₁ d₂ ≠ a₂ d₁`". -/
-- (`∃! p, P p` says that exactly one `p` has the property `P`. The codewords are given by their
-- messages, and the encoding map is linear, so this is a statement on `F^ℓ`.)
theorem line_eq_fold (c c' : κ → F) :
    ∃! p : (κ → F) × (κ → F), ∀ α : F, c + α • c' = R.fold p.1 p.2 α :=
  R.line_eq_fold_proof c c'

/-- **Lemma 3.7** (a parameterized line contains few pretenders). Let `δ ≥ 0`, let
`θ(α) = θ₁(α) c₁ + θ₂(α) c₂` be a parameterized line, and let `D` be a set of pairs of codewords
with `(c₁, c₂) ∈ D`. Then at most `1 + δ n/(s + 1)` elements `α ∈ F` are such that the codeword
`θ(α)` is an `α`-pretender with respect to `u₁, u₂` and `D`. -/
theorem card_pretenders_on_line_le {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ)
    (D : Set ((κ → F) × (κ → F))) (c₁ c₂ : κ → F) (hD : (c₁, c₂) ∈ D) :
    ((univ.filter fun α : F => R.IsPretender u₁ u₂ D δ s α (R.fold c₁ c₂ α)).card : ℝ) ≤
      1 + δ * Fintype.card ι / (s + 1) :=
  R.card_pretenders_on_line_le_proof u₁ u₂ hδ s D c₁ c₂ hD

/-- **Lemma 3.8** (a parameterized line contains at most `N` consistent pretenders, for any
constraint). Let `δ ≥ 0`, let `ctt` be a constraint, and let `θ(α) = θ₁(α) c₁ + θ₂(α) c₂` be a
parameterized line. Then at most `N = max(2, 1 + δ n/(s + 1))` elements `α ∈ F` are such that
the codeword `θ(α)` is a consistent `α`-pretender (with respect to `u₁, u₂` and the constrained
code of `ctt`). -/
theorem card_consistentPretenders_on_line_le {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ)
    (ctt : R.Constraint) (c₁ c₂ : κ → F) :
    ((univ.filter fun α : F =>
        R.ConsistentPretender u₁ u₂ δ s ctt α (R.fold c₁ c₂ α)).card : ℝ) ≤
      boundN (Fintype.card ι) δ s :=
  R.card_consistentPretenders_on_line_le_proof u₁ u₂ hδ s ctt c₁ c₂

/-- **Lemma 3.12** (DEEP-MCA-bad challenges that are not MCA-bad with respect to `C^{≡2}`). Let
`δ ≥ 0`, assume that `δ + s/n < Δ(C)` (`hΔ`) and that `C^{≡2}` is `(δ + s/n, L₂)`-list decodable
(`hL₂`), and let `ctt` be a constraint. Then at most `2 L₂` DEEP-MCA-bad challenges with respect
to `ctt` are not MCA-bad with respect to `C^{≡2}`. -/
theorem card_deepBad_not_mcaBad_le {δ : ℝ} (hδ : 0 ≤ δ) (s L₂ : ℕ)
    (hΔ : R.LtMinDist (δ + s / Fintype.card ι))
    (hL₂ : R.ListDecodable₂ (δ + s / Fintype.card ι) L₂) (ctt : R.Constraint) :
    ((R.deepBadChallenges u₁ u₂ δ s ctt).filter fun α =>
        ¬ R.MCABad u₁ u₂ R.allPairs δ s α).card ≤ 2 * L₂ :=
  R.card_deepBad_not_mcaBad_le_proof u₁ u₂ hδ s L₂ hΔ hL₂ ctt

/-! ### Theorem 1.2 -/

/-- **Theorem 1.2 with `M = |F|`.** Let `δ ≥ 0` (the paper takes `δ ∈ (0, Δ(C))`), let `C` be
`(δ, L)`-list decodable, and let `ε` be an error bound of the zero evader. For `z ∈ Z` and
`b₁, b₂ ∈ F^m`, let `A_{z, b₁, b₂}` be the set of the MCA-bad elements `α` such that some
`α`-pretender `c` has `φ_z(c) = b_α` (`R.pretChallenges u₁ u₂ δ 0 z b₁ b₂`: both notions are with
respect to `C^{≡2}` and without agreement loss). Then for `z` uniform in `Z`,
`Pr[max_{b₁, b₂} |A_{z, b₁, b₂}| > ⌊δ n⌋ + 1] ≤ (|F| L)³/(⌊δ n⌋ + 1)² · ε`. -/
-- (The maximum is larger than `⌊δ n⌋ + 1` exactly when some `b₁, b₂` have a larger set. The paper
-- has `(δ n + 1)²` in the bound, which is the same when `δ n` is an integer; see "Theorem 1.2" in
-- the documentation at the top of this file.)
theorem main_thm_informal [Nonempty Z] {δ ε : ℝ} (hδ : 0 ≤ δ) (L : ℕ)
    (hL : R.ListDecodable δ L) (hε : R.IsErrorBound ε) :
    ((univ.filter fun z : Z => ∃ b₁ b₂ : Fin R.m → F,
        ⌊δ * Fintype.card ι⌋₊ + 1 < (R.pretChallenges u₁ u₂ δ 0 z b₁ b₂).card).card : ℝ) /
        Fintype.card Z ≤
      ((Fintype.card F : ℝ) * L) ^ 3 / ((⌊δ * Fintype.card ι⌋₊ : ℝ) + 1) ^ 2 * ε :=
  R.main_thm_informal_proof u₁ u₂ hδ L hL hε

/-- **Theorem 1.2 with `M = ε_MCA |F|`.** The same when `C` has `δ`-MCA error `ε_MCA` (`hMCA`):
`Pr[max_{b₁, b₂} |A_{z, b₁, b₂}| > ⌊δ n⌋ + 1] ≤ (ε_MCA |F| L)³/(⌊δ n⌋ + 1)² · ε`. -/
theorem main_thm_informal_mca [Nonempty Z] {δ ε εM : ℝ} (hδ : 0 ≤ δ) (L : ℕ)
    (hL : R.ListDecodable δ L) (hMCA : R.MCAError R.allPairs δ 0 εM)
    (hε : R.IsErrorBound ε) :
    ((univ.filter fun z : Z => ∃ b₁ b₂ : Fin R.m → F,
        ⌊δ * Fintype.card ι⌋₊ + 1 < (R.pretChallenges u₁ u₂ δ 0 z b₁ b₂).card).card : ℝ) /
        Fintype.card Z ≤
      (εM * Fintype.card F * L) ^ 3 / ((⌊δ * Fintype.card ι⌋₊ : ℝ) + 1) ^ 2 * ε :=
  R.main_thm_informal_mca_proof u₁ u₂ hδ L hL hMCA hε

/-- **"The folding challenges in the sets `A_{z, b₁, b₂}` above are DEEP-MCA-bad"** (Section 1.1,
the paragraph "Linear claims"): every element of `A_{z, b₁, b₂}` is a DEEP-MCA-bad challenge with
respect to the constraint `(z, 0, 0, b₁, b₂, 0)`, whose linear constraint weights and polynomial
are zero. -/
theorem pretChallenges_subset (δ : ℝ) (s : ℕ) (z : Z) (b₁ b₂ : Fin R.m → F) :
    R.pretChallenges u₁ u₂ δ s z b₁ b₂ ⊆
      R.deepBadChallenges u₁ u₂ δ s (R.constraintZero z b₁ b₂) :=
  R.pretChallenges_subset_proof u₁ u₂ δ s z b₁ b₂

/-! ### How the definitions read -/

/-- The polynomial `R.pairPoly c₁ c₂ v₁ v₂`, which is the paper's `⟨c_X, v_X⟩` written out (see
its definition), has the value `⟨c_α, v_α⟩` at every `α ∈ F`. -/
theorem eval_pairPoly (c₁ c₂ v₁ v₂ : κ → F) (α : F) :
    (R.pairPoly c₁ c₂ v₁ v₂).eval α = R.fold c₁ c₂ α ⬝ᵥ R.fold v₁ v₂ α :=
  R.eval_pairPoly_proof c₁ c₂ v₁ v₂ α

/-- The polynomial `⟨c_X, v_X⟩` has degree at most `2`. -/
theorem pairPoly_natDegree_le (c₁ c₂ v₁ v₂ : κ → F) :
    (R.pairPoly c₁ c₂ v₁ v₂).natDegree ≤ 2 :=
  R.pairPoly_natDegree_le_proof c₁ c₂ v₁ v₂

/-- **The note in Definition 3.3:** "if `c = c_α` for `(c₁, c₂)` in the constrained code of `ctt`,
then `(α, c)` is consistent for all `α`". -/
theorem consistent_fold_of_mem {ctt : R.Constraint} {c₁ c₂ : κ → F}
    (h : (c₁, c₂) ∈ R.constrainedCode ctt) (α : F) : R.Consistent ctt α (R.fold c₁ c₂ α) :=
  R.consistent_fold_of_mem_proof h α

/-- `α` is a DEEP-MCA-bad challenge with respect to `ctt` exactly when there is a consistent
`α`-pretender. (Definition 3.3 also asks that `α` is MCA-bad with respect to the constrained code
of `ctt`, which the consistent `α`-pretender already gives.) -/
theorem deepMCABad_iff (δ : ℝ) (s : ℕ) (ctt : R.Constraint) (α : F) :
    R.DeepMCABad u₁ u₂ δ s ctt α ↔ ∃ c, R.ConsistentPretender u₁ u₂ δ s ctt α c :=
  R.deepMCABad_iff_proof u₁ u₂ δ s ctt α

/-- `t ≤ |A_z|` exactly when some constraint whose first entry is `z` has at least `t`
DEEP-MCA-bad challenges. That is, `R.maxDeepBad u₁ u₂ δ s z` is the largest `|A_ctt|` among these
constraints. -/
theorem le_maxDeepBad_iff (δ : ℝ) (s : ℕ) (z : Z) (t : ℕ) :
    t ≤ R.maxDeepBad u₁ u₂ δ s z ↔
      ∃ ctt : R.Constraint, ctt.z = z ∧ t ≤ (R.deepBadChallenges u₁ u₂ δ s ctt).card :=
  R.le_maxDeepBad_iff_proof u₁ u₂ δ s z t

/-- For two sets `D ⊆ D'` of pairs of codewords, an `α`-pretender with respect to `D'` is an
`α`-pretender with respect to `D`. -/
theorem isPretender_of_subset {D D' : Set ((κ → F) × (κ → F))} (hD : D ⊆ D')
    (δ : ℝ) (s : ℕ) {α : F} {c : κ → F} (h : R.IsPretender u₁ u₂ D' δ s α c) :
    R.IsPretender u₁ u₂ D δ s α c :=
  R.isPretender_of_subset_proof u₁ u₂ hD δ s h

/-- For two sets `D ⊆ D'` of pairs of codewords, an element that is MCA-bad with respect to `D'`
is MCA-bad with respect to `D`. With `D' = C^{≡2}`: an element that is MCA-bad in the standard
sense is MCA-bad with respect to every set of pairs of codewords. -/
theorem mcaBad_of_subset {D D' : Set ((κ → F) × (κ → F))} (hD : D ⊆ D')
    (δ : ℝ) (s : ℕ) {α : F} (h : R.MCABad u₁ u₂ D' δ s α) : R.MCABad u₁ u₂ D δ s α :=
  R.mcaBad_of_subset_proof u₁ u₂ hD δ s h

/-- An element that is MCA-bad with agreement loss `s` is MCA-bad without agreement loss. -/
theorem mcaBad_zero_of_mcaBad (D : Set ((κ → F) × (κ → F))) (δ : ℝ) (s : ℕ)
    {α : F} (hα : R.MCABad u₁ u₂ D δ s α) : R.MCABad u₁ u₂ D δ 0 α :=
  R.mcaBad_zero_of_mcaBad_proof u₁ u₂ D δ s hα

/-- An error of `δ`-MCA without agreement loss is an error of `δ`-MCA with agreement loss `s`.
So the hypothesis `hMCA` of `main_thm_mca` holds for both kinds of error: "(with agreement loss
`s`, or without it)". -/
theorem mcaError_of_zero (D : Set ((κ → F) × (κ → F))) (δ : ℝ) (s : ℕ) {ε : ℝ}
    (hε : R.MCAError D δ 0 ε) : R.MCAError D δ s ε :=
  R.mcaError_of_zero_proof D δ s hε

/-! ### How the theorem is used -/

/-- **How Theorem 3.4 is used** (Remark 3.5). Let `ctt` be a constraint with first entry `z`, and
assume that `|A_z| < t`, which by Theorem 3.4 holds for most `z`. Then a uniform `α ∈ F` is a
DEEP-MCA-bad challenge with respect to `ctt` with probability at most `(t - 1)/|F|`. -/
theorem fold_challenge_le (δ : ℝ) (s : ℕ) (ctt : R.Constraint) (t : ℕ)
    (hz : R.maxDeepBad u₁ u₂ δ s ctt.z < t) :
    ((R.deepBadChallenges u₁ u₂ δ s ctt).card : ℝ) / Fintype.card F ≤
      ((t : ℝ) - 1) / Fintype.card F :=
  R.fold_challenge_le_proof u₁ u₂ δ s ctt t hz

end Setup

end BEEP.Scalar
