-- [AI-drafted (claude-opus-5-5), 2026-11-14, at the author's request, as part of
-- `BEEP/AffineMain.lean`, the formalization of what is now Theorem 5.3 (`t:affine_main_0`) of
-- `paper/main.typ` (then Theorem 30 of `typst/deep+.typ`). AI-revised (claude-opus-5-5 and
-- claude-fable-5-2), 2026-11-16: the paper's new numbers and paths, in the comments only.
-- AI-revised (claude-fable-5-2), 2026-11-17, at the author's request: that file is now the three
-- files `BEEP/Affine/Defs.lean` (the definitions that the statement of the theorem uses),
-- `BEEP/Affine/Theorem.lean` (this one: the statements) and `BEEP/Affine/Proof.lean` (the lemmas,
-- the other definitions and the proofs). The statements are those of `BEEP/AffineMain.lean`,
-- without change; each proof is now one line, and the proof that was here is in
-- `BEEP/Affine/Proof.lean`. The namespace `BEEP` is now `BEEP.Affine`. Please review the
-- statements against the paper.]
-- [AI-revised (claude-fable-5-2), 2026-11-17, later, at the author's remark: `fold_challenge_le`
-- is stated for every pair `b = (b₁, b₂)` (it was stated for a function from `z` to such pairs).
-- The other statements are unchanged. Please review.]

-- [AI-revised (claude-fable-5-2), 2026-12-16, at the author's request, which was to check that
-- the Lean statements are those of the paper and to follow the definitions of the paper:
-- `affine_main` is Theorem 5.3 with the definitions of `BEEP/Affine/Defs.lean`, which now take
-- the proximity parameter `δ` (it replaces `affine_main_delta`, which wrote the agreement
-- threshold `⌈(1 - δ) n⌉` and the list decodability out in its statement). `fold_challenge_le` is
-- stated with `δ`. New: the reading aids `deepMCABad_iff` and `le_maxDeepBad_iff`. No longer
-- stated here: the theorem for an integer agreement threshold and its counting form, which are
-- `affine_main_int` and `affine_main_count` in `BEEP/Affine/Proof.lean`. Please review the
-- statements against the paper.]

-- A line starting with `--` is a comment, which Lean ignores. The reading guide of
-- `BEEP/Affine/Defs.lean` explains the notation.

-- Load the proofs. `BEEP/Affine/Proof.lean` loads `BEEP/Affine/Defs.lean` (the definitions), which
-- loads Mathlib.
import BEEP.Affine.Proof

/-!
# BEEP with affine challenges: Theorem 5.3

The statement of Theorem 5.3 of the BEEP paper (`paper/main.typ`, Section 5, "BEEP with affine
folding for Reed-Solomon codes", label `t:affine_main_0`, "For most `z ∈ F^m`, there are few
DEEP-MCA-bad challenges"), about the objects defined in `BEEP/Affine/Defs.lean`. Read that file
first: its module documentation has the setting, the dictionary between the paper and Lean, and a
guide to the notation.

Every proof in this file is one line: it calls the theorem with the same name followed by
`_proof`, which `BEEP/Affine/Proof.lean` proves (`affine_main_proof` from Lemma 5.5 of the paper,
the other three from the definitions). Lean accepts this file only if these proofs are complete,
so the statements below are proved, and there is no need to read `BEEP/Affine/Proof.lean` to
know what they say.

## The statements

* `BEEP.Affine.Setup.affine_main` (Theorem 5.3): let `δ ≥ 0`, let `ℓ + 1 ≤ n`, let
  `C⁺ = RS_{ℓ+1}` be `(δ, L)`-list decodable, and let `N = max(q, (δ n + 2)(δ n + 1)/2)`. Then for
  every integer `t ≥ N + 1`, for `z` uniform in `F^m`,
  `Pr[|A_z| ≥ t] ≤ (q² L)³ ((ℓ + 1)/q)^m / (t (t - 1) (t - N))`.
* `BEEP.Affine.Setup.deepMCABad_iff`: `α` is a DEEP-MCA-bad challenge exactly when some
  `α`-pretender `c` is such that `(α, c)` is consistent. (Definition 5.2 also asks that `α` is
  MCA-bad, which follows from this.)
* `BEEP.Affine.Setup.le_maxDeepBad_iff`: `|A_z| ≥ t` exactly when some `b₁, b₂` have at least `t`
  DEEP-MCA-bad challenges.
* `BEEP.Affine.Setup.fold_challenge_le`: if `|A_z| < t`, then for every `b₁, b₂` a uniform
  challenge is DEEP-MCA-bad with respect to `z, b₁, b₂` with probability at most `(t - 1)/q²`.
  This is the error of the fold challenge that follows the samples in a protocol that uses
  Theorem 5.3 (no such protocol is formalized here).

Here `|A_z|` is `R.maxDeepBad u₁ u₂ δ z`, the largest number of DEEP-MCA-bad challenges at `z`
over all `b₁, b₂ ∈ F^m`.

## How the statements are written

* `q = |F|` and `n` are `Fintype.card F` and `Fintype.card ι`.
* A probability over a uniform `z ∈ F^m` is the number of the `z` with the property divided by
  `q^m`: `((univ.filter fun z : Fin m → F => ...).card : ℝ) / (Fintype.card F : ℝ) ^ m`.
* `(k : ℝ)` is the natural number `k` viewed as a real number: the bounds are computed in `ℝ`.
* `N` is `boundN (Fintype.card F) (Fintype.card ι) δ`, the real number
  `max(q, (δ n + 2)(δ n + 1)/2)`.
* The threshold `t` is a natural number, as in the paper ("for any integer `t ≥ N + 1`").

## What is assumed, and what is not

The paper takes `δ ∈ (0, 1)`; the theorem assumes `δ ≥ 0`. The assumptions `ℓ ≥ 1` and `m ≥ 1`
of the paper are not needed, and `L ≥ 1` is not assumed (for `δ ≥ 0` it follows from the list
decodability). The theorem assumes `ℓ + 1 ≤ n`, which the paper has when it defines
`RS_e` for `1 ≤ e ≤ n`: then a codeword of `C⁺` has a single polynomial of degree at most `ℓ`,
and the list decodability of `C⁺`, which counts codewords, bounds the number of these
polynomials.

Until December 16, 2026 this file stated the theorem with the agreement threshold
`⌈(1 - δ) n⌉` in the definitions (`affine_main_delta`), and it also had the theorem for an
integer agreement threshold `s` and its counting form. These two are now `affine_main_int` and
`affine_main_count` in `BEEP/Affine/Proof.lean`.
-/

-- `open Finset Polynomial` lets us write `univ`, `filter`, `card`, ... instead of `Finset.univ`,
-- `Finset.filter`, `Finset.card`, ..., and gives the notation `F[X]`.
open Finset Polynomial

-- All names defined below get the prefix `BEEP.Affine.` (e.g. `BEEP.Affine.Setup.affine_main`).
-- The namespace is closed by `end BEEP.Affine` at the end of the file.
namespace BEEP.Affine

-- Classical logic: every statement `P` may be treated as decidable (true or false). Lean needs
-- this to form `U.filter P` when no algorithm deciding `P` is provided.
open Classical

-- Standing assumptions, added as arguments to every theorem below that uses them.
-- `F` is a finite field: a type with a field structure (`Field F`) and finitely many elements
-- (`Fintype F`, which provides `univ : Finset F` and the number `Fintype.card F`, our `q`).
variable {F : Type*} [Field F] [Fintype F]
-- `ι` is the finite set of positions of a word, and `n = Fintype.card ι`.
variable {ι : Type*} [Fintype ι]

namespace Setup

-- `R` is the data of Section 5.1. Every theorem below takes it as its first explicit argument,
-- and so do the definitions, written with a dot: `R.affineFold`, `R.IsPretender`, ...
variable (R : Setup F ι)

-- In the statements below `u₁ u₂` are the two words and `m` is the number of samples.
variable (u₁ u₂ : ι → F) {m : ℕ}

/-! ### Theorem 5.3 -/

/-- **Theorem 5.3.** Let `δ ≥ 0` (the paper takes `δ ∈ (0, 1)`), let `ℓ + 1 ≤ n`, and let `C⁺` be
`(δ, L)`-list decodable. Let `N = max(q, (δ n + 2)(δ n + 1)/2)`. Then for every integer
`t ≥ N + 1` and `z` uniform in `F^m`,
`Pr[|A_z| ≥ t] ≤ (q² L)³ ((ℓ + 1)/q)^m / (t (t - 1) (t - N))`, where `|A_z|` is the largest number
of DEEP-MCA-bad challenges at `z` over all `b₁, b₂ ∈ F^m`. -/
theorem affine_main {δ : ℝ} (hδ : 0 ≤ δ) (L t : ℕ) (hn : R.ℓ + 1 ≤ Fintype.card ι)
    (hL : R.ListDecodable δ L)
    (ht : boundN (Fintype.card F) (Fintype.card ι) δ + 1 ≤ t) :
    ((univ.filter fun z : Fin m → F => t ≤ R.maxDeepBad u₁ u₂ δ z).card : ℝ) /
        (Fintype.card F : ℝ) ^ m ≤
      ((Fintype.card F : ℝ) ^ 2 * L) ^ 3 * (((R.ℓ : ℝ) + 1) / Fintype.card F) ^ m /
        ((t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - boundN (Fintype.card F) (Fintype.card ι) δ)) :=
  R.affine_main_proof u₁ u₂ hδ L t hn hL ht

/-! ### Reading aids -/

/-- `α` is a DEEP-MCA-bad challenge with respect to `z, b₁, b₂` exactly when some `α`-pretender
`c` is such that `(α, c)` is consistent with `(z, b₁, b₂)`. (Definition 5.2 also asks that `α` is
MCA-bad, which the pretender `c` shows.) -/
theorem deepMCABad_iff (δ : ℝ) (z : Fin m → F) (b : (Fin m → F) × (Fin m → F)) (α : F × F) :
    R.DeepMCABad u₁ u₂ δ z b α ↔ ∃ c, R.IsPretender u₁ u₂ δ α c ∧ R.Consistent z b α c :=
  R.deepMCABad_iff_proof u₁ u₂ δ z b α

/-- **What `|A_z| ≥ t` means.** `t ≤ |A_z|` exactly when some `b = (b₁, b₂)` has at least `t`
DEEP-MCA-bad challenges at `z`. So `|A_z| < t` says that every `b₁, b₂` have fewer than `t`. -/
theorem le_maxDeepBad_iff (δ : ℝ) (z : Fin m → F) (t : ℕ) :
    t ≤ R.maxDeepBad u₁ u₂ δ z ↔
      ∃ b : (Fin m → F) × (Fin m → F), t ≤ (R.deepBadChallenges u₁ u₂ δ z b).card :=
  R.le_maxDeepBad_iff_proof u₁ u₂ δ z t

/-! ### How Theorem 5.3 is used -/

/-- **The fold challenge.** If `|A_z| < t`, then for every `b = (b₁, b₂)`, a uniform challenge
`α ∈ F × F` is DEEP-MCA-bad with respect to `z, b₁, b₂` with probability at most `(t - 1)/q²`.
This is the error of the fold challenge that follows the samples in a protocol that uses
Theorem 5.3. -/
theorem fold_challenge_le (δ : ℝ) (z : Fin m → F) (b : (Fin m → F) × (Fin m → F)) (t : ℕ)
    (hz : R.maxDeepBad u₁ u₂ δ z < t) :
    ((R.deepBadChallenges u₁ u₂ δ z b).card : ℝ) / (Fintype.card (F × F) : ℝ) ≤
      ((t : ℝ) - 1) / (Fintype.card F : ℝ) ^ 2 :=
  R.fold_challenge_le_proof u₁ u₂ δ z b t hz

end Setup

end BEEP.Affine
