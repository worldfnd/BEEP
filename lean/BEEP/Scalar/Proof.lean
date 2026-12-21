-- [AI-drafted (claude-fable-5-2), 2026-11-16, at the author's request, as part of
-- `BEEP/MainTheorem.lean`, the formalization of Theorem 3.4 (`t:main_thm`) of `paper/main.typ`.
-- AI-revised (claude-fable-5-2), 2026-11-17, at the author's request: that file is now the three
-- files `BEEP/Scalar/Defs.lean` (the definitions that the statement of the theorem uses),
-- `BEEP/Scalar/Theorem.lean` (the statements) and `BEEP/Scalar/Proof.lean` (this one: the lemmas,
-- the other definitions and the proofs).]
-- [AI-revised (claude-fable-5-2), 2026-12-09, at the author's request ("update the Lean
-- formalization so it matches the new Section 3"): the proof is now the one of Section 3 of the
-- paper as of December 8, 2026. New: the agreement loss `s` in Lemma 3.9; the bad folding
-- challenges of Definition 3.3 in place of the DEEP-MCA-bad elements, with the two kinds of
-- parameterized lines in Lemma 3.12 (a pair that matches the reply, or the roots of a polynomial
-- of degree at most `2`); the sets `P`, `P^MCA`, `T_z`, `T_z^MCA`, where `T_z` no longer depends
-- on the vectors `b₁, b₂`; Lemma 3.13; and the second part of the theorem. The lemmas on the
-- vector `U` are unchanged. The agreement threshold, which was called `s`, is now called `a`.]
-- [AI-revised (claude-fable-5-2), 2026-12-16, at the author's request, which was to check that
-- the Lean statements are those of the paper and to follow the definitions of the paper:
-- `BEEP/Scalar/Defs.lean` now has the definitions of Section 3.1 of the paper as of December 16,
-- 2026 (the proximity parameter `δ`, a set `D` of pairs of codewords, constraints, DEEP-MCA-bad
-- challenges). The proof of December 9 is kept. Its definitions (the integer agreement threshold
-- `a`, replies, `Matches`, `BadChallenge`, `SatisfiesMCA`) moved here from
-- `BEEP/Scalar/Defs.lean`, as forms that only the proofs use (the section `Forms`; a prime marks
-- the names that the definitions of the paper now have). New: the section `Bridge` (each form is
-- equivalent to the definition of the paper) and the section `Paper` (the statements of
-- `BEEP/Scalar/Theorem.lean`, among them Lemmas 3.7 and 3.8 as the paper states them and the
-- theorem for a real threshold `t`). Removed: the example of a remark that the paper no longer
-- has, and the comparison of two agreement losses for the forms. The comments have the numbers
-- of the PDF of December 16 (Lemmas 3.7 to 3.12, which were Lemmas 3.9 to 3.13 and a claim).]
-- [AI-revised (claude-fable-5-2), 2026-12-16, at the author's request, which was to formalize
-- Theorem 4.6 (`BEEP/Fold`): the symbols of the code are now in any `F`-vector space `A` (they
-- were in `F`), and a message is indexed by any finite type `κ` (it was indexed by `Fin ℓ`), so
-- that Section 3 applies to the interleaved codes `C^{≡ k/2^j}` of Section 4.1, as the proof of
-- Theorem 4.6 needs. `Setup F ι Z` became `Setup F A κ ι Z`, and its field `ℓ` is gone. With
-- `A = F` and `κ = Fin ℓ` this is the setting of Section 3 as the paper states it. The proofs are
-- the same, except for one step of Lemma 3.7 (`few_pretenders_on_line`), which now compares
-- vectors of `A` where it compared elements of `F`.]

-- A line starting with `--` is a comment, which Lean ignores. In this file each comment explains
-- the line, or the few lines, directly below it. The reading guide after the module documentation
-- explains every tactic used in the file; the one of `BEEP/Scalar/Defs.lean` explains the notation.

-- Load the definitions of `BEEP/Scalar/Defs.lean`, and with them Mathlib, Lean's library of
-- formalized mathematics. Every name used below and defined neither in this file nor in
-- `BEEP/Scalar/Defs.lean` (`Finset`, `card_le_card`, `map_smul`, ...) comes from Mathlib.
import BEEP.Scalar.Defs

/-!
# BEEP with scalar challenges: the proof of Theorem 3.4

The proof of Theorem 3.4 of the BEEP paper (`paper/main.typ`, Section 3, label `t:main_thm`):
the six lemmas of the paper's proof, namely Lemma 3.7 (label `l:few_bad_points_on_line`, "A
parameterized line contains few pretenders"), Lemma 3.8 (`l:pretenders_on_line`, "A parameterized
line contains at most `N` consistent pretenders, for any constraint"), Lemma 3.9 (`l:colinear`,
"Colinearity of codewords"), Lemma 3.10 (`l:colinear_zero`), Lemma 3.11 (`l:third_moment_bound`)
and Lemma 3.12 (`l:bad_not_mca`, "DEEP-MCA-bad challenges that are not MCA-bad with respect to
`C^{≡2}`"), the definitions that only the proof uses, and the proofs of the statements of
`BEEP/Scalar/Theorem.lean`. The objects of the statements are defined in `BEEP/Scalar/Defs.lean`.

There is no need to read this file to know what is proved: for that, read `BEEP/Scalar/Defs.lean`
and `BEEP/Scalar/Theorem.lean`. This file is for following the proof. It declares definitions and
theorems only (no notation and no instance), so it cannot change how a statement of
`BEEP/Scalar/Theorem.lean` is read.

## How the file is organized

The definitions of `BEEP/Scalar/Defs.lean` are those of the paper: an agreement set has
`|S| ≥ (1 - δ) n` for a real number `δ`, Correlated Agreement is with a set `D` of pairs of
codewords, and a constraint is one object. The proofs count positions and field elements, and for
this they work with forms of these definitions that are closer to the counting: an integer
agreement threshold `a` (`|S| ≥ a`), Correlated Agreement with `C^{≡2}` only, and a constraint
given by its entries. The section `Forms` below defines them. The name of a form ends with a
prime when the definition of the paper has that name (`IsPretender'`, `MCABad'`, ...). The file
has three parts.

1. The proof of the theorem for the forms (the sections `Weights` to `Main`). It follows the
   paper's proof step by step, and it ends with `main_thm_int` and `main_thm_mca_int`: the two
   parts of the theorem for an agreement threshold `a` and a natural number `t`, with the integer
   `N = boundNat n a s`.
2. The section `Bridge`. Each form is equivalent to the definition of the paper for
   `a = ⌈(1 - δ) n⌉` (`isPretender_allPairs_iff`, `mcaBad_allPairs_iff`,
   `deepMCABad_iff_badChallenge`, `maxDeepBad_eq`, ...). The hypotheses of the paper on the code
   give those of the forms (`listDecodable'_of_listDecodable`, `agreementDetermines_of_ltMinDist`,
   `listDecodable₂'_of_listDecodable₂`, `mcaError'_of_mcaError`). The integer `N` is at most the
   `N` of the paper (`boundNat_cast_le`).
3. The section `Paper`: the statements of `BEEP/Scalar/Theorem.lean`, proved from parts 1 and 2.
   The theorem `x` of that file is proved here under the name `x_proof`.

What a statement of `BEEP/Scalar/Theorem.lean` says depends only on `BEEP/Scalar/Defs.lean`: the
forms appear in the proofs and in no statement of that file (`lean/check.sh` verifies this).

## Results of this file

* `BEEP.Scalar.Setup.eq_zero_of_two_folds`: for `α ≠ β`, if the folds of `e₁, e₂` with `α` and
  with `β` are both zero, then `e₁ = e₂ = 0` (the weights at `α` and at `β` are linearly
  independent).
* `BEEP.Scalar.Setup.eval_pairPoly_proof` and `pairPoly_natDegree_le_proof`: the polynomial
  `⟨c_X, v_X⟩` has the value `⟨c_α, v_α⟩` at `α`, and degree at most `2`.
* `BEEP.Scalar.Setup.few_pretenders_on_line` (Lemma 3.7, for the agreement threshold `a`): the
  set `A_θ^pret` of a parameterized line has at most `1 + (n - a)/(s + 1)` elements.
  `card_pretenders_on_line_le_proof` is the lemma as the paper states it.
* `BEEP.Scalar.Setup.card_collinear_le` (Lemma 3.8, in the form that the proof of Lemma 3.11
  uses): a parameterized line through two of the chosen tuples `(α, c_α)` contains at most `N` of
  them. `card_consistentPretenders_on_line_le_proof` is the lemma as the paper states it.
* `BEEP.Scalar.defect_eq_zero_iff` (Lemma 3.9): for `α₁ ≠ α₂`, three tuples `(α_i, v_i)` lie on
  one parameterized line if and only if `U((α_i, v_i)) = 0`.
* `BEEP.Scalar.Setup.evader_defect_eq_zero` (Lemma 3.10): if `φ_z(v_i) = b_{α_i}` for three
  tuples, then `φ_z(U) = 0`.
* `BEEP.Scalar.Setup.third_moment_bound` (Lemma 3.11): `|A| (|A| - 1) (|A| - N) ≤ |T_z|` for
  every set `A` of DEEP-MCA-bad challenges of one constraint, where `T_z` is taken over the
  tuples whose element belongs to a set `E ⊇ A`. With `E = F` this is the first inequality of the
  lemma, and with `E` the set of the elements that are MCA-bad with respect to `C^{≡2}` it is the
  second one.
* `BEEP.Scalar.Setup.count_gen`: the double count of the proof of Theorem 3.4, for such a set `E`.
* `BEEP.Scalar.Setup.card_consistent_fold_le` and `card_bad_not_mcaBad_le` (Lemma 3.12, for the
  forms). `card_deepBad_not_mcaBad_le_proof` is the lemma as the paper states it.
* `BEEP.Scalar.Setup.main_thm_int`, `main_thm_mcaBad_int`, `main_thm_mca_int`: for the forms, the
  first part of the theorem, the bound for `|A_z^MCA|` that the proof of the second part obtains,
  and the second part.
* `BEEP.Scalar.Setup.mcaBad_eq_of_card_le`: with an agreement threshold `a ≥ n` and without
  agreement loss, at most one element of `F` is MCA-bad. This gives Theorem 1.2 when `δ n < 1`,
  a case that Theorem 3.4 does not cover.
* `BEEP.Scalar.Setup.main_thm_proof`, ..., `fold_challenge_le_proof` (the section `Paper`): the
  proofs of the theorems of `BEEP/Scalar/Theorem.lean`, which states them again and explains them.

## Dictionary paper ↔ Lean, for the objects of the proof

The dictionary of `BEEP/Scalar/Defs.lean` has the objects of the statements.

| paper (Section 3 of `paper/main.typ`) | Lean |
|---|---|
| Definition 3.6, a parameterized line `θ(α) = c_{θ,1} + α · c_{θ,2}` | `c₁ + α • c₂`, for messages `c₁ c₂` |
| the same line with the weights, `θ(α) = θ₁(α) c₁ + θ₂(α) c₂` | `R.fold g₁ g₂ α` (`exists_weights_form`, `line_eq_fold_proof`) |
| a set `S` with `|S| ≥ (1 - δ) n` | a set `S` with `|S| ≥ a`, where `a = ⌈(1 - δ) n⌉` |
| a constraint `ctt = (z, v₁, v₂, b₁, b₂, h)` | its entries `z`, `v₁ v₂` and `r : R.Reply` (`R.reply ctt`, `R.constraintOf z v₁ v₂ r`) |
| `(c₁, c₂) ∈ C^{≡2}_ctt` | `R.Matches z v₁ v₂ r c₁ c₂` ("the pair matches the reply") |
| `(α, c)` is consistent with `ctt` | `R.Consistent' z v₁ v₂ r α c` |
| `α` is a DEEP-MCA-bad challenge with respect to `ctt`; the set `A_ctt` | `R.BadChallenge u₁ u₂ a s z v₁ v₂ r α`; `R.badChallenges u₁ u₂ a s z v₁ v₂ r` |
| `c` is an `α`-pretender, `α` is MCA-bad, both with respect to `C^{≡2}` | `R.IsPretender' u₁ u₂ a s α c`, `R.MCABad' u₁ u₂ a s α` |
| `|A_z|`; `|A_z^MCA|` | `R.maxBad u₁ u₂ a s z`; `R.maxBadMCA u₁ u₂ a s z` (see the comment at its definition) |
| `A_θ^pret` of Lemma 3.7, for a set `D` that contains `(c₁, c₂)` | a subset of `R.lineSet u₁ u₂ a s c₁ c₂` |
| `1 + δ n/(s + 1)` (Lemma 3.7); `N` | `1 + (n - a)/(s + 1)`, with the division of `ℕ`; `boundNat n a s` |
| `U((α_i, v_i)_{i ∈ [3]})` | `defect α₁ v₁ α₂ v₂ α₃ v₃` |
| `P`; `P^MCA` | `R.closePts u₁ u₂ a univ`; `R.closePts u₁ u₂ a E` with `E` the set of MCA-bad elements |
| `T_z`; `T_z^MCA` | `R.vanishTriples (R.closePts u₁ u₂ a E) z`, with `E` as in the previous row |
| the consistent `α`-pretender `c_α` fixed for each `α ∈ A_z` (proof of Lemma 3.11) | `R.wit u₁ u₂ a s z v₁ v₂ r α` |
| the set `W` of the proof of Lemma 3.12 | `W` in `card_bad_not_mcaBad_le` |
-/

/-!
## Reading guide for newcomers to Lean: the proofs

The reading guide of `BEEP/Scalar/Defs.lean` explains the notation (types, statements, arguments,
structures, finite sets, linear algebra, polynomials, numbers). This one explains how to read a
proof.

**Working with proofs.**
* from `h : P ∧ Q` we get `h.1 : P` and `h.2 : Q` (so `h.2.1` is the first part of `h.2`);
* from `h : P ↔ Q` we get `h.mp : P → Q` and `h.mpr : Q → P`;
* `⟨a, b⟩` is a proof of `P ∧ Q` made of `a : P` and `b : Q`, or a proof of `∃ x, P x` made of
  a witness `a` and a proof `b : P a`;
* `¬ P` is by definition `P → False`: a proof of `¬ P` turns a proof of `P` into a
  contradiction;
* `h.trans h'` chains `h : a ≤ b` and `h' : b ≤ c` into `a ≤ c` (also for `=` and `↔`), and
  `h.symm : b = a` flips `h : a = b`; `h.le : a ≤ b` weakens `h : a = b` or `h : a < b`;
* `rfl` proves `a = a`, and more generally `a = b` when both sides are equal by definition.

**Tactic proofs.** After `:= by` comes a list of *tactics*. Lean keeps track of the current
*goal* (what remains to be proved) and of the hypotheses available. In the editor the goal is
displayed after the symbol `⊢`, which is also how tactics refer to it (`at h ⊢` means "in `h`
and in the goal"). Two tactics on one line are separated by `;`. The tactics used here:
* `intro x h`: to prove `∀ x, P x → Q x`, take an arbitrary `x` and assume `h : P x`; `rintro`
  does the same and also splits pairs, as in `rintro ⟨a, b⟩`;
* `exact e`: the term `e` proves the goal;
* `apply e`: the goal follows from `e`, whose hypotheses become the new goals;
* `refine e`: like `exact`, but `e` may contain holes `?_`, which become new goals;
* `have h : P := ...`: prove an auxiliary fact `P` and call it `h` (`have := ...` calls it
  `this`);
* `set x := e with hx`: introduce the abbreviation `x` for `e`, replace `e` by `x` everywhere,
  and record `hx : x = e`;
* `unfold f`: replace `f` by its definition;
* `show P` and `change P`: write the goal as `P`, which must be equal to it by definition;
* `constructor`: split a goal `P ∧ Q` (or `P ↔ Q`) into its two parts;
* `obtain ⟨a, b⟩ := h`: split `h : P ∧ Q` (or `h : ∃ x, P x`) into its two parts; a `-` in
  place of a name discards that part;
* `subst h`: with `h : x = e`, replace the variable `x` by `e` everywhere;
* `rcases h with h₁ | h₂`: argue by cases on `h : P ∨ Q`;
* `by_contra h`: argue by contradiction, with `h` the negation of the goal;
* `choose! S hS using h`: from `h : ∀ a ∈ A, ∃ S, P a S`, make a function `S` with
  `hS : ∀ a ∈ A, P a (S a)` (the axiom of choice);
* `·`: work on the first of the remaining goals (each `·` handles one goal);
* `rw [e₁, e₂]`: rewrite the goal with the equations (or equivalences) `e₁`, then `e₂`, from
  left to right (`← e` rewrites from right to left); `rw [...] at h` rewrites `h` instead.
  Afterwards `rw` closes the goal if it has become of the form `a = a`;
* `simp only [e₁, ...]`: simplify with exactly the listed facts; a definition in the list is
  unfolded;
* `calc`: a chain `a = b := proof`, `_ ≤ c := proof`, ..., in which `_` stands for the right-hand
  side of the previous line;
* `h ▸ e`: rewrite the statement of `e` with the equation `h`.
Tactics that finish a goal by themselves:
* `omega`: linear arithmetic over `ℕ` and `ℤ`, including truncated subtraction (it treats a
  product of two unknowns as one unknown);
* `linarith`: linear arithmetic over ordered fields such as `ℝ`; `nlinarith` (used once): the
  same, after multiplying hypotheses with each other, for inequalities of degree two;
* `norm_num` (used once): computations with explicit numbers, such as `(2 : ℝ) ≤ 2`;
* `positivity`: goals of the form `0 ≤ e` or `0 < e`;
* `ring`: identities in commutative rings (here `F`, `ℕ` and `ℝ`);
* `linear_combination e`: an equation that is `e` (a combination of hypotheses) up to `ring`;
* `module`: identities in vector spaces, such as `a • (v + w) - a • w = a • v`; `abel`:
  identities in abelian groups, such as `v = w + (v - w)`;
* `compute_degree`: bounds on the degree of an explicit polynomial, such as
  `(C a + C d * X).natDegree ≤ 1`;
* `push_cast`: moves casts `↑` inwards, as in `↑(a * b) = ↑a * ↑b`; `exact_mod_cast h`: `h`, up
  to casts;
* `gcongr`: proves `f a ≤ f b` from `a ≤ b` when `f` is monotone.

**Mathlib lemmas.** Names such as `card_le_card` or `mem_filter` are lemmas of Mathlib. The
comments say what they state; their exact statements show up when hovering over them in the
editor, or with the command `#check card_le_card`.

**Reading interactively.** In VS Code with the Lean 4 extension, placing the cursor after a
tactic shows the hypotheses and the goal at that point in the "Lean Infoview" panel. This is the
best way to follow a proof: the comments describe the goal in words, the Infoview shows it
exactly.

**Plan.** The file follows the paper. After the integer form of the number `N` (`boundNat`) and a
few elementary facts, the section `Forms` has the forms of the definitions that the proofs use.
The section `Weights` has the linear independence of the weights (`eq_zero_of_two_folds`) and its
consequences, and the section `PairPoly` has the polynomial `⟨c_X, v_X⟩`. The section `Basics`
has three facts on the forms. The section `Lemma37` proves Lemma 3.7 (`few_pretenders_on_line`).
The section `TheU` has the vector `U` of Lemma 3.9 (`defect`) and the lemma itself
(`defect_eq_zero_iff`). The section `Suprema` has three facts on a supremum of sizes of subsets
of `F`, and `evader_defect_eq_zero` is Lemma 3.10. The section `Counting` follows the proof of
Lemma 3.11 and the double count of the proof of the theorem: the count of the triples with
`U ≠ 0` (`card_goodTriples`), the sets `P` and `T_z` (`closePts`, `vanishTriples`,
`sum_card_vanishTriples`), a consistent pretender chosen for each DEEP-MCA-bad challenge (`wit`),
Lemma 3.8 in the form that the count needs (`card_collinear_le`), Lemma 3.11
(`third_moment_bound`) and the count (`count_gen`). The section `Lemma312` proves Lemma 3.12. The
section `Maxima` relates `|A_z|` and `|A_z^MCA|` to the sets that they maximize, and the section
`Main` proves the theorem for the forms, first as a count and then with probabilities. The
section `Bridge` relates the forms to the definitions of the paper. The last section, `Paper`,
proves the statements of `BEEP/Scalar/Theorem.lean`: Theorem 3.4, Lemmas 3.7, 3.8 and 3.12 as the
paper states them, Theorem 1.2 (for `⌊δ n⌋ ≥ 1` it follows from the proof of Theorem 3.4, and for
`⌊δ n⌋ = 0` from `mcaBad_eq_of_card_le`), and the reading aids.
-/

-- `open Finset` lets us write `univ`, `card_le_card`, `mem_filter`, ... instead of `Finset.univ`,
-- `Finset.card_le_card`, `Finset.mem_filter`, ... (Mathlib's library on finite sets), and
-- `open Polynomial` does the same for polynomials (`F[X]`, `X`, `C`, `eval_add`, ...).
open Finset Polynomial

-- Switch off a warning (a "linter") that complains when a theorem does not use every `variable` of
-- its section. It has no effect on the mathematics.
set_option linter.unusedSectionVars false

-- From here to the end of the file, definitions may use non-constructive ingredients (the axiom
-- of choice in `wit`, real numbers in `main_thm_int`), so Lean does not try to compile them into
-- executable code.
noncomputable section

-- All names defined below get the prefix `BEEP.Scalar.` (e.g.
-- `BEEP.Scalar.Setup.few_pretenders_on_line`), like those of `BEEP/Scalar/Defs.lean`. The
-- namespace is closed by `end BEEP.Scalar` at the end of the file.
namespace BEEP.Scalar

-- Classical logic: every statement `P` may be treated as decidable (true or false). Lean needs
-- this to form `U.filter P` and `if P then _ else _` when no algorithm deciding `P` is provided.
open Classical

-- Standing assumptions, added as arguments to every definition and theorem below that uses them.
-- `F` is a finite field: a type with a field structure (`Field F`) and finitely many elements
-- (`Fintype F`, which provides `univ : Finset F` and the number `Fintype.card F`, our `q`).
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

/-! ### The number `N`, for an integer agreement threshold -/

/-- The number `N` of Theorem 3.4 for an integer agreement threshold `a` (the agreement sets have
`|S| ≥ a`, in place of `|S| ≥ (1 - δ) n`): `N = max(2, 1 + ⌊(n - a)/(s + 1)⌋)`, where `n` is the
block length and `s` is the agreement loss. With `a = ⌈(1 - δ) n⌉` it is at most the `N` of
the paper, which is `boundN n δ s` in `BEEP/Scalar/Defs.lean` (`boundNat_cast_le`). -/
-- (`(n - a) / (s + 1)` is the division of `ℕ`, rounded down, and `n - a` is `0` when `a > n`.)
def boundNat (n a s : ℕ) : ℕ := max 2 (1 + (n - a) / (s + 1))

/-! ### Elementary facts -/

-- The number `N = max(2, 1 + (n - a)/(s + 1))` is at least `2` (`le_max_left : x ≤ max x y`).
theorem two_le_boundNat (n a s : ℕ) : 2 ≤ boundNat n a s := le_max_left _ _

-- ... and at least `1 + (n - a)/(s + 1)` (`le_max_right : y ≤ max x y`).
theorem succ_div_le_boundNat (n a s : ℕ) : 1 + (n - a) / (s + 1) ≤ boundNat n a s :=
  le_max_right _ _

/-- A nonzero polynomial of degree at most `2` vanishes on at most two elements: a set `E` of
roots of `g` has at most two elements. -/
theorem card_le_two_of_roots {g : F[X]} (hg : g ≠ 0) (hdeg : g.natDegree ≤ 2) (E : Finset F)
    (hE : ∀ β ∈ E, g.eval β = 0) : E.card ≤ 2 := by
  -- `E` lies in the set of roots of `g`. In Mathlib the roots of `g` form the multiset `g.roots`
  -- (a root is listed as many times as its multiplicity), and `g.roots.toFinset` is the set of
  -- its elements. For `g ≠ 0`, `β ∈ g.roots` exactly when `g(β) = 0` (`mem_roots`).
  have hsub : E ⊆ g.roots.toFinset := fun β hβ =>
    Multiset.mem_toFinset.mpr ((mem_roots hg).mpr (hE β hβ))
  -- `#E ≤ #(set of roots) ≤ #(multiset of roots) ≤ deg g ≤ 2` (`card_roots'` is the third step).
  calc E.card ≤ g.roots.toFinset.card := card_le_card hsub
    _ ≤ Multiset.card g.roots := Multiset.toFinset_card_le _
    _ ≤ g.natDegree := card_roots' g
    _ ≤ 2 := hdeg

/-- The function `f(h) = h (h - 1) (h - N)` is monotone (as in `BEEP/Affine/Proof.lean`). -/
theorem cubic_mono {t h N : ℕ} (hth : t ≤ h) : t * (t - 1) * (t - N) ≤ h * (h - 1) * (h - N) :=
  -- Multiply the three inequalities `t ≤ h`, `t - 1 ≤ h - 1` and `t - N ≤ h - N`.
  Nat.mul_le_mul (Nat.mul_le_mul hth (Nat.sub_le_sub_right hth 1)) (Nat.sub_le_sub_right hth N)

-- For natural numbers `1 ≤ N < t`, the number `t (t - 1) (t - N)`, computed in `ℝ`, is positive:
-- its three factors are (`Nat.one_lt_cast` and `Nat.cast_lt` move `1 < t` and `N < t` to `ℝ`).
theorem cubic_pos {t N : ℕ} (hN : 1 ≤ N) (ht : N + 1 ≤ t) :
    (0 : ℝ) < (t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - N) := by
  have h1 : (1 : ℝ) < t := Nat.one_lt_cast.mpr (by omega)
  have h2 : (N : ℝ) < t := Nat.cast_lt.mpr (by omega)
  exact mul_pos (mul_pos (by linarith) (sub_pos.mpr h1)) (sub_pos.mpr h2)

-- A smaller event has a smaller probability: for sets `S ⊆ T` of elements of `Z`,
-- `|S| / |Z| ≤ |T| / |Z|`.
theorem prob_mono {S T : Finset Z} (h : S ⊆ T) :
    (S.card : ℝ) / Fintype.card Z ≤ (T.card : ℝ) / Fintype.card Z :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card h)) (Nat.cast_nonneg _)

-- The bound `G / (t (t - 1) (t - N))` decreases when `t` grows and increases when `N` grows: for
-- real numbers `1 < t ≤ t'` and `N ≤ N' < t`, and `G ≥ 0`,
-- `G / (t' (t' - 1) (t' - N)) ≤ G / (t (t - 1) (t - N'))`.
theorem div_cubic_le_div_cubic {G t t' N N' : ℝ} (hG : 0 ≤ G) (ht : 1 < t) (htt : t ≤ t')
    (hN : N ≤ N') (hN' : N' < t) :
    G / (t' * (t' - 1) * (t' - N)) ≤ G / (t * (t - 1) * (t - N')) := by
  -- The denominator on the right is positive: its three factors are.
  have hpos : 0 < t * (t - 1) * (t - N') :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  -- `div_le_div_of_nonneg_left : 0 ≤ G → 0 < y → y ≤ x → G / x ≤ G / y`. It remains to compare
  -- the denominators.
  apply div_le_div_of_nonneg_left hG hpos
  -- `mul_le_mul : x ≤ x' → y ≤ y' → 0 ≤ y → 0 ≤ x' → x y ≤ x' y'`, applied twice: first to
  -- `t (t - 1) ≤ t' (t' - 1)`, then to the products with the third factors.
  exact mul_le_mul (mul_le_mul htt (by linarith) (by linarith) (by linarith)) (by linarith)
    (by linarith) (mul_nonneg (by linarith) (by linarith))

-- The same bound at `t = f + 2`, for natural numbers `f` and `N ≤ f + 1`, is at most
-- `G / (f + 1)²`.
theorem div_cubic_le_div_sq {G : ℝ} (hG : 0 ≤ G) {f N : ℕ} (hN : N ≤ f + 1) :
    G / (((f + 2 : ℕ) : ℝ) * (((f + 2 : ℕ) : ℝ) - 1) * (((f + 2 : ℕ) : ℝ) - (N : ℝ))) ≤
      G / ((f : ℝ) + 1) ^ 2 := by
  -- In `ℝ`: `f ≥ 0` and `N ≤ f + 1`.
  have hf : (0 : ℝ) ≤ f := Nat.cast_nonneg f
  have hN' : (N : ℝ) ≤ (f : ℝ) + 1 := by exact_mod_cast hN
  -- It remains to compare the denominators (`div_le_div_of_nonneg_left`, as above):
  -- `(f + 1)² ≤ (f + 2) (f + 1) (f + 2 - N)`.
  apply div_le_div_of_nonneg_left hG (by positivity)
  -- Write `↑(f + 2)` as `↑f + 2` (`push_cast`).
  push_cast
  -- `(f + 1)² ≤ (f + 2) (f + 1) · 1`, and `1 ≤ f + 2 - N`.
  calc ((f : ℝ) + 1) ^ 2 ≤ ((f : ℝ) + 2) * ((f : ℝ) + 2 - 1) * 1 := by nlinarith
    _ ≤ ((f : ℝ) + 2) * ((f : ℝ) + 2 - 1) * ((f : ℝ) + 2 - (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) (by linarith))

namespace Setup

-- `R` is the data of the setting. Every definition and theorem below that mentions `R` takes it
-- as its first explicit argument, written with a dot: `R.fold`, `R.IsPretender'`, ...
variable (R : Setup F A κ ι Z)

/-! ### The forms of the definitions that the proofs use

The definitions of `BEEP/Scalar/Defs.lean` are those of the paper. The proofs below count sets of
positions, and for this they use forms of these definitions that differ in three ways.

* An agreement set has at least `a` elements (`|S| ≥ a`) for an integer `a`, the agreement
  threshold, instead of at least `(1 - δ) n`. Since `|S|` is an integer, `|S| ≥ (1 - δ) n` says
  the same as `|S| ≥ a` for `a = ⌈(1 - δ) n⌉`. With `a`, the paper's `δ n` becomes `n - a`, and
  `N` becomes the integer `boundNat n a s`.
* Correlated Agreement, pretenders and MCA are with `C^{≡2}` only, that is, with all the pairs of
  codewords (`CA'`, `CAUpTo'`, `IsPretender'`, `MCABad'`, `MCAError'`). `MCABad'` is defined as
  the failure of the MCA property (`SatisfiesMCA`); `mcaBad'_iff_exists_pretender` shows that
  this is the existence of a pretender.
* A constraint `(z, v₁, v₂, b₁, b₂, h)` is given by its entries: `z`, the linear constraint
  weights `v₁, v₂`, and the reply `r = (b₁, b₂, h)` (`Reply`). Membership of a pair in the
  constrained code is written out (`Matches`), and so is the definition of a DEEP-MCA-bad
  challenge (`BadChallenge`: a codeword `c` and a set `S` such that `c` agrees with `u_α` on `S`,
  `(α, c)` is consistent, and no pair of the constrained code agrees with `(u₁, u₂)` on a subset
  of `S` with at least `|S| - s` elements).

The section `Bridge` at the end of the file proves that each form is equivalent to the definition
of `BEEP/Scalar/Defs.lean` with `a = ⌈(1 - δ) n⌉`, and the sections after it restate the results
with the definitions of the paper. No statement of `BEEP/Scalar/Theorem.lean` mentions the forms
of this section.
-/

/-- A reply `(b₁, b₂, h)`: two vectors `b₁, b₂ ∈ F^m` and a polynomial `h ∈ F[X]` of degree at
most `2` (Section 3.1). These are the last three entries of a constraint. -/
structure Reply (R : Setup F A κ ι Z) where
  /-- the vector `b₁ ∈ F^m` -/
  b₁ : Fin R.m → F
  /-- the vector `b₂ ∈ F^m` -/
  b₂ : Fin R.m → F
  /-- the polynomial `h` -/
  h : F[X]
  /-- `h` has degree at most `2` -/
  hdeg : h.natDegree ≤ 2

/-- The reply `(b₁, b₂, 0)`, whose polynomial is the zero polynomial. It is the reply of the
constraint `R.constraintZero z b₁ b₂`. -/
def replyZero (b₁ b₂ : Fin R.m → F) : R.Reply where
  b₁ := b₁
  b₂ := b₂
  h := 0
  -- The zero polynomial has degree `0` (`natDegree_zero`), and `0 ≤ 2`.
  hdeg := natDegree_zero.le.trans (Nat.zero_le 2)

/-- The reply `(b₁, b₂, h)` of the constraint `ctt = (z, v₁, v₂, b₁, b₂, h)`. -/
def reply (ctt : R.Constraint) : R.Reply where
  b₁ := ctt.b₁
  b₂ := ctt.b₂
  h := ctt.h
  hdeg := ctt.hdeg

/-- The constraint `(z, v₁, v₂, b₁, b₂, h)` with the given entries, where `r = (b₁, b₂, h)`. -/
def constraintOf (z : Z) (v₁ v₂ : κ → F) (r : R.Reply) : R.Constraint where
  z := z
  v₁ := v₁
  v₂ := v₂
  b₁ := r.b₁
  b₂ := r.b₂
  h := r.h
  hdeg := r.hdeg

section Forms

-- In this section `u₁ u₂` are the two words, `a` is the agreement threshold (the paper's
-- `(1 - δ) n`) and `s` is the agreement loss. Round brackets make them explicit arguments. A
-- definition takes only those that it mentions.
variable (u₁ u₂ : ι → A) (a s : ℕ)

/-- `(u₁, u₂)` has Correlated Agreement with `C` over `S`: it agrees on `S` with some pair of
codewords. This is `R.CA u₁ u₂ R.allPairs S` (`ca_allPairs_iff`). -/
def CA' (S : Finset ι) : Prop :=
  ∃ c₁ c₂ : κ → F, R.Agrees u₁ u₂ c₁ c₂ S

/-- `(u₁, u₂)` has Correlated Agreement with `C` over `S` up to `s` positions. This is
`R.CAUpTo u₁ u₂ R.allPairs s S` (`caUpTo_allPairs_iff`). -/
def CAUpTo' (S : Finset ι) : Prop :=
  ∃ S' : Finset ι, S' ⊆ S ∧ S.card ≤ S'.card + s ∧ R.CA' u₁ u₂ S'

/-- `α` satisfies the MCA property with respect to `u₁, u₂`: for every set `S` of at least `a`
positions on which the fold `u_α = θ₁(α) u₁ + θ₂(α) u₂` agrees with `C` (that is, with some
codeword of `C`), the pair `(u₁, u₂)` has Correlated Agreement with `C` over `S` up to `s`
positions. -/
def SatisfiesMCA (α : F) : Prop :=
  ∀ S : Finset ι, a ≤ S.card →
    ((∃ c : κ → F, ∀ i ∈ S, R.enc c i = R.fold u₁ u₂ α i) → R.CAUpTo' u₁ u₂ s S)

/-- `α` is MCA-bad with respect to `C^{≡2}`, for the agreement threshold `a`: it does not satisfy
the MCA property. For `a = ⌈(1 - δ) n⌉` this is `R.MCABad u₁ u₂ R.allPairs δ s α`
(`mcaBad_allPairs_iff`). -/
def MCABad' (α : F) : Prop := ¬ R.SatisfiesMCA u₁ u₂ a s α

/-- `C` has MCA with error `ε`, for the agreement threshold `a` and the agreement loss `s`: any
two words have at most `ε |F|` MCA-bad elements. `R.MCAError R.allPairs δ s ε` gives this for
`a = ⌈(1 - δ) n⌉` (`mcaError'_of_mcaError`). -/
-- (This definition is about all pairs of words, so `u₁ u₂` are not among its arguments.)
def MCAError' (ε : ℝ) : Prop :=
  ∀ w₁ w₂ : ι → A,
    ((univ.filter fun α : F => R.MCABad' w₁ w₂ a s α).card : ℝ) ≤ ε * Fintype.card F

/-- The codeword `c` is an `α`-pretender with respect to `u₁, u₂` and `C^{≡2}`, for the agreement
threshold `a`: the fold `u_α` and `c` agree on a set `S` of size at least `a` such that
`(u₁, u₂)` does not have Correlated Agreement with `C` over `S` up to `s` positions. For
`a = ⌈(1 - δ) n⌉` this is `R.IsPretender u₁ u₂ R.allPairs δ s α c` (`isPretender_allPairs_iff`). -/
def IsPretender' (α : F) (c : κ → F) : Prop :=
  ∃ S : Finset ι, a ≤ S.card ∧ (∀ i ∈ S, R.enc c i = R.fold u₁ u₂ α i) ∧ ¬ R.CAUpTo' u₁ u₂ s S

/-- `(α, c)` is consistent with the constraint `(z, v₁, v₂, b₁, b₂, h)`, given by its entries:
`φ_z(c) = b_α` and `⟨c, v_α⟩ = h(α)`. This is `R.Consistent ctt α c` (`consistent_iff`). -/
def Consistent' (z : Z) (v₁ v₂ : κ → F) (r : R.Reply) (α : F) (c : κ → F) : Prop :=
  R.φ z c = R.fold r.b₁ r.b₂ α ∧ c ⬝ᵥ R.fold v₁ v₂ α = r.h.eval α

/-- The pair of codewords `(c₁, c₂)` belongs to the constrained code of the constraint
`(z, v₁, v₂, b₁, b₂, h)`, given by its entries: `φ_z(c₁) = b₁`, `φ_z(c₂) = b₂` and
`⟨c_X, v_X⟩ = h(X)` (`mem_constrainedCode_iff`). We also say that the pair matches the reply. -/
def Matches (z : Z) (v₁ v₂ : κ → F) (r : R.Reply) (c₁ c₂ : κ → F) : Prop :=
  R.φ z c₁ = r.b₁ ∧ R.φ z c₂ = r.b₂ ∧ R.pairPoly c₁ c₂ v₁ v₂ = r.h

/-- `α` is a DEEP-MCA-bad challenge with respect to the constraint `(z, v₁, v₂, b₁, b₂, h)` and
the words `u₁, u₂`, written out, for the agreement threshold `a`: there exist a codeword `c` and
a set `S` with `|S| ≥ a` such that 1) `c` agrees with `u_α` on `S`; 2) `(α, c)` is
consistent; and 3) no pair of codewords of the constrained code agrees with `(u₁, u₂)` on a subset
of `S` with at least `|S| - s` elements. For `a = ⌈(1 - δ) n⌉` this is
`R.DeepMCABad u₁ u₂ δ s ctt α` (`deepMCABad_iff_badChallenge`). -/
def BadChallenge (z : Z) (v₁ v₂ : κ → F) (r : R.Reply) (α : F) : Prop :=
  ∃ (c : κ → F) (S : Finset ι), a ≤ S.card ∧
    (∀ i ∈ S, R.enc c i = R.fold u₁ u₂ α i) ∧
    R.Consistent' z v₁ v₂ r α c ∧
    ¬ ∃ c₁ c₂ : κ → F, R.Matches z v₁ v₂ r c₁ c₂ ∧
        ∃ S' : Finset ι, S' ⊆ S ∧ S.card ≤ S'.card + s ∧ R.Agrees u₁ u₂ c₁ c₂ S'

/-- `C` is list decodable with list size `L` at agreement `a`: every word `w` agrees on at least
`a` positions with at most `L` codewords of `C` (counted through their messages).
`R.ListDecodable δ L` gives this for `a = ⌈(1 - δ) n⌉` (`listDecodable'_of_listDecodable`). -/
def ListDecodable' (L : ℕ) : Prop :=
  ∀ w : ι → A, (univ.filter fun c : κ → F =>
    a ≤ (univ.filter fun i => R.enc c i = w i).card).card ≤ L

/-- Two codewords of `C` that agree on at least `k` positions are equal. This says that the
minimum distance of `C` is larger than `n - k`. `R.LtMinDist (δ + s/n)` gives this for
`k = ⌈(1 - δ) n⌉ - s` (`agreementDetermines_of_ltMinDist`). -/
def AgreementDetermines (k : ℕ) : Prop :=
  ∀ c c' : κ → F, k ≤ (univ.filter fun i => R.enc c i = R.enc c' i).card → c = c'

/-- The interleaved code `C^{≡2}` is list decodable with list size `L₂` at agreement `k`: every
pair of words `(w₁, w₂)` agrees on at least `k` positions with at most `L₂` pairs of codewords
(a position counts if both words agree there with their codewords).
`R.ListDecodable₂ (δ + s/n) L₂` gives this for `k = ⌈(1 - δ) n⌉ - s`
(`listDecodable₂'_of_listDecodable₂`). -/
def ListDecodable₂' (k L₂ : ℕ) : Prop :=
  ∀ w₁ w₂ : ι → A, (univ.filter fun c : (κ → F) × (κ → F) =>
    k ≤ (univ.filter fun i => R.enc c.1 i = w₁ i ∧ R.enc c.2 i = w₂ i).card).card ≤ L₂

/-- The set of the DEEP-MCA-bad challenges with respect to the constraint with the entries `z`,
`v₁, v₂` and `r` (and to `u₁, u₂`). It is the set `A_ctt` of the paper (`deepBadChallenges_eq`). -/
def badChallenges (z : Z) (v₁ v₂ : κ → F) (r : R.Reply) : Finset F :=
  univ.filter fun α => R.BadChallenge u₁ u₂ a s z v₁ v₂ r α

/-- `|A_z|` of Theorem 3.4: the largest number of DEEP-MCA-bad challenges that a constraint with
the first entry `z` can have (`maxDeepBad_eq`). -/
-- `⨆ p, f p` is the supremum of the numbers `f p`, over all `p = ((v₁, v₂), r)`. These numbers
-- are at most `|F|`, so the supremum is their maximum (`le_maxBad_iff`).
def maxBad (z : Z) : ℕ :=
  ⨆ p : ((κ → F) × (κ → F)) × R.Reply,
    (R.badChallenges u₁ u₂ a s z p.1.1 p.1.2 p.2).card

/-- The DEEP-MCA-bad challenges with respect to the constraint with the entries `z`, `v₁, v₂` and
`r` that are MCA-bad with respect to `C^{≡2}`. -/
def badMCAChallenges (z : Z) (v₁ v₂ : κ → F) (r : R.Reply) : Finset F :=
  (R.badChallenges u₁ u₂ a s z v₁ v₂ r).filter fun α => R.MCABad' u₁ u₂ a s α

/-- The largest number of DEEP-MCA-bad challenges that are MCA-bad with respect to `C^{≡2}` that a
constraint with the first entry `z` can have. It is at least `|A_z^MCA|`, the number of the
elements of the set `A_z` of the paper that are MCA-bad with respect to `C^{≡2}` (Lemma 3.11 and
the proof of Theorem 3.4), whichever set of maximal size `A_z` is. The comments below write
`|A_z^MCA|` for this number: a bound for it is a bound for the number of the paper. -/
-- (A supremum of numbers that are at most `|F|`, as in `maxBad`; see `le_maxBadMCA_iff`.)
def maxBadMCA (z : Z) : ℕ :=
  ⨆ p : ((κ → F) × (κ → F)) × R.Reply,
    (R.badMCAChallenges u₁ u₂ a s z p.1.1 p.1.2 p.2).card

/-- The set `A_{z, b₁, b₂}` of Theorem 1.2, for the agreement threshold `a`: the MCA-bad elements
`α` such that some `α`-pretender `c` has `φ_z(c) = b_α`. For `a = ⌈(1 - δ) n⌉` this is
`R.pretChallenges u₁ u₂ δ s z b₁ b₂` (`pretChallenges_eq`). -/
def pretChallenges' (z : Z) (b₁ b₂ : Fin R.m → F) : Finset F :=
  univ.filter fun α => R.MCABad' u₁ u₂ a s α ∧
    ∃ c, R.IsPretender' u₁ u₂ a s α c ∧ R.φ z c = R.fold b₁ b₂ α

end Forms

/-! ### The weights of the fold -/

section Weights

-- In this section `V` and `W` are any `F`-vector spaces: abelian groups (`AddCommGroup`) with a
-- scalar multiplication by `F` (`Module F`). Below they are the alphabet `A` of the code, `F^ℓ`
-- (messages, that is, codewords), `F^m` (values of the zero evader) or `A^n` (words).
variable {V : Type*} [AddCommGroup V] [Module F V]
variable {W : Type*} [AddCommGroup W] [Module F W]

/-- The step behind "linearly independent" in the paper: for `α ≠ β`, the two equations
`θ₁(α) e₁ + θ₂(α) e₂ = 0` and `θ₁(β) e₁ + θ₂(β) e₂ = 0` give `e₁ = e₂ = 0`. In Lemma 3.7,
`(e₁, e₂) = (u₁(i) - c₁(i), u₂(i) - c₂(i))` at a position `i`; in Lemmas 3.8 and 3.12,
`e_i = φ_z(c_i) - b_i`. -/
theorem eq_zero_of_two_folds {α β : F} {e₁ e₂ : V} (hαβ : α ≠ β)
    (hα : R.fold e₁ e₂ α = 0) (hβ : R.fold e₁ e₂ β = 0) : e₁ = 0 ∧ e₂ = 0 := by
  -- The determinant of the 2×2 system is `(β - α)(a₁ d₂ - a₂ d₁)`, which is nonzero
  -- (`sub_ne_zero : x - y ≠ 0 ↔ x ≠ y`, and a product of nonzero factors is nonzero).
  have hk : (β - α) * (R.a₁ * R.d₂ - R.a₂ * R.d₁) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr (Ne.symm hαβ)) (sub_ne_zero.mpr R.det_ne)
  constructor
  · -- Eliminating `e₂` from the two equations: the determinant times `e₁` is the combination
    -- `θ₂(β) · (fold at α) - θ₂(α) · (fold at β)`. After writing the folds and the weights out,
    -- this is an identity of vectors (`module`).
    have h : ((β - α) * (R.a₁ * R.d₂ - R.a₂ * R.d₁)) • e₁ =
        (R.a₂ + β * R.d₂) • R.fold e₁ e₂ α - (R.a₂ + α * R.d₂) • R.fold e₁ e₂ β := by
      simp only [fold, θ₁, θ₂]
      module
    -- Both folds are zero, so the determinant times `e₁` is `0` (`smul_zero : c • 0 = 0`), ...
    rw [hα, hβ, smul_zero, smul_zero, sub_zero] at h
    -- ... and so `e₁ = 0` (`smul_eq_zero : c • v = 0 ↔ c = 0 ∨ v = 0`; `resolve_left` discards
    -- the first case, since the determinant is nonzero).
    exact (smul_eq_zero.mp h).resolve_left hk
  · -- Eliminating `e₁`: the determinant times `e₂` is `θ₁(α) · (fold at β) - θ₁(β) · (fold at α)`.
    have h : ((β - α) * (R.a₁ * R.d₂ - R.a₂ * R.d₁)) • e₂ =
        (R.a₁ + α * R.d₁) • R.fold e₁ e₂ β - (R.a₁ + β * R.d₁) • R.fold e₁ e₂ α := by
      simp only [fold, θ₁, θ₂]
      module
    rw [hα, hβ, smul_zero, smul_zero, sub_zero] at h
    exact (smul_eq_zero.mp h).resolve_left hk

/-- A linear map commutes with the fold: `f(θ₁(α) x₁ + θ₂(α) x₂) = θ₁(α) f(x₁) + θ₂(α) f(x₂)`.
Below `f` is the zero evader `φ_z` or the encoding map. -/
theorem map_fold (f : V →ₗ[F] W) (x₁ x₂ : V) (α : F) :
    f (R.fold x₁ x₂ α) = R.fold (f x₁) (f x₂) α := by
  -- `f` is linear: `map_add : f (x + y) = f x + f y` and `map_smul : f (c • x) = c • f x`.
  simp only [fold, map_add, map_smul]

end Weights

/-- The first sentence of the proof of Lemma 3.7: a parameterized line `θ(α) = c₁ + α c₂` can be
written with the weights, `θ(α) = θ₁(α) g₁ + θ₂(α) g₂` for all `α`, where `g₁, g₂` solve the
system `a₁ g₁ + a₂ g₂ = c₁`, `d₁ g₁ + d₂ g₂ = c₂`. -/
theorem exists_weights_form (c₁ c₂ : κ → F) :
    ∃ g₁ g₂ : κ → F, ∀ α : F, c₁ + α • c₂ = R.fold g₁ g₂ α := by
  -- The determinant `a₁ d₂ - a₂ d₁` of the system is nonzero.
  have hΔ : R.a₁ * R.d₂ - R.a₂ * R.d₁ ≠ 0 := sub_ne_zero.mpr R.det_ne
  -- The solution of the system (Cramer's rule): `g₁ = (d₂ c₁ - a₂ c₂)/Δ` and
  -- `g₂ = (a₁ c₂ - d₁ c₁)/Δ`, with `Δ = a₁ d₂ - a₂ d₁`.
  refine ⟨(R.a₁ * R.d₂ - R.a₂ * R.d₁)⁻¹ • (R.d₂ • c₁ - R.a₂ • c₂),
    (R.a₁ * R.d₂ - R.a₂ * R.d₁)⁻¹ • (R.a₁ • c₂ - R.d₁ • c₁), fun α => ?_⟩
  -- Expanding, the fold of `g₁, g₂` is `(Δ⁻¹ Δ) • (c₁ + α c₂)` (an identity of vectors, in which
  -- `Δ⁻¹` is treated as an unknown scalar: `module`), ...
  have key : R.fold ((R.a₁ * R.d₂ - R.a₂ * R.d₁)⁻¹ • (R.d₂ • c₁ - R.a₂ • c₂))
      ((R.a₁ * R.d₂ - R.a₂ * R.d₁)⁻¹ • (R.a₁ • c₂ - R.d₁ • c₁)) α =
      ((R.a₁ * R.d₂ - R.a₂ * R.d₁)⁻¹ * (R.a₁ * R.d₂ - R.a₂ * R.d₁)) • (c₁ + α • c₂) := by
    simp only [fold, θ₁, θ₂]
    module
  -- ... and `Δ⁻¹ Δ = 1` (`inv_mul_cancel₀`, valid as `Δ ≠ 0`), `1 • v = v` (`one_smul`).
  rw [key, inv_mul_cancel₀ hΔ, one_smul]

/-- If the folds of a pair of codewords `(g₁, g₂)` with two distinct elements `x ≠ y` have the
values `b_x` and `b_y` under `φ_z`, then `φ_z(g₁) = b₁` and `φ_z(g₂) = b₂`. This is the step of
the proofs of Lemmas 3.8 and 3.12 with the vectors `e_i = φ_z(c_i) - b_i`. -/
theorem evader_pair_eq {z : Z} {b₁ b₂ : Fin R.m → F} {g₁ g₂ : κ → F} {x y : F}
    (hxy : x ≠ y) (hx : R.φ z (R.fold g₁ g₂ x) = R.fold b₁ b₂ x)
    (hy : R.φ z (R.fold g₁ g₂ y) = R.fold b₁ b₂ y) : R.φ z g₁ = b₁ ∧ R.φ z g₂ = b₂ := by
  -- For every `α` with `φ_z(g_α) = b_α`, the fold of `e₁, e₂` with `α` is zero.
  have key : ∀ α : F, R.φ z (R.fold g₁ g₂ α) = R.fold b₁ b₂ α →
      R.fold (R.φ z g₁ - b₁) (R.φ z g₂ - b₂) α = 0 := by
    intro α hα
    -- The fold of `e₁, e₂` is `φ_z(g_α) - b_α`, since `φ_z` is linear (`map_fold`, read from
    -- right to left); what remains is an identity of vectors (`module`).
    have h : R.fold (R.φ z g₁ - b₁) (R.φ z g₂ - b₂) α =
        R.φ z (R.fold g₁ g₂ α) - R.fold b₁ b₂ α := by
      rw [R.map_fold]
      simp only [fold]
      module
    -- And `φ_z(g_α) - b_α = 0` by `hα` (`sub_self : x - x = 0`).
    rw [h, hα, sub_self]
  -- So `e₁ = e₂ = 0` (`eq_zero_of_two_folds`), that is, `φ_z(g_i) = b_i` (`sub_eq_zero`).
  have h0 := R.eq_zero_of_two_folds hxy (key x hx) (key y hy)
  exact ⟨sub_eq_zero.mp h0.1, sub_eq_zero.mp h0.2⟩

/-! ### The polynomial `⟨c_X, v_X⟩` -/

section PairPoly

-- The value of `θ₁(X) = a₁ + d₁ X` at `α` is the weight `θ₁(α) = a₁ + α d₁`.
theorem eval_θX₁ (α : F) : (R.θX₁).eval α = R.θ₁ α := by
  -- Evaluation respects sums and products, the value of a constant `C a` is `a`, and the value of
  -- `X` is `α` (`eval_add`, `eval_mul`, `eval_C`, `eval_X`). What is left is `d₁ α = α d₁`.
  simp only [θX₁, θ₁, eval_add, eval_mul, eval_C, eval_X]
  ring

-- The same for `θ₂(X) = a₂ + d₂ X`.
theorem eval_θX₂ (α : F) : (R.θX₂).eval α = R.θ₂ α := by
  simp only [θX₂, θ₂, eval_add, eval_mul, eval_C, eval_X]
  ring

-- `θ₁(X) = a₁ + d₁ X` has degree at most `1`.
theorem natDegree_θX₁_le : (R.θX₁).natDegree ≤ 1 := by
  unfold θX₁
  compute_degree

-- `θ₂(X) = a₂ + d₂ X` has degree at most `1`.
theorem natDegree_θX₂_le : (R.θX₂).natDegree ≤ 1 := by
  unfold θX₂
  compute_degree

/-- **Proof of `eval_pairPoly`.** The value of `⟨c_X, v_X⟩` at `α` is `⟨c_α, v_α⟩`.
`BEEP/Scalar/Theorem.lean` states this theorem again, under the name `eval_pairPoly`. -/
theorem eval_pairPoly_proof (c₁ c₂ v₁ v₂ : κ → F) (α : F) :
    (R.pairPoly c₁ c₂ v₁ v₂).eval α = R.fold c₁ c₂ α ⬝ᵥ R.fold v₁ v₂ α := by
  -- Left: evaluate the four terms of `pairPoly` (`eval_add`, `eval_mul`, `eval_C`, and the two
  -- facts above). Right: write the folds out and expand the dot product, which is bilinear
  -- (`add_dotProduct`, `dotProduct_add`, `smul_dotProduct`, `dotProduct_smul`). Both sides
  -- become `∑_{i,j} θ_i(α) θ_j(α) ⟨c_i, v_j⟩`, up to the order of the factors (`ring`).
  simp only [pairPoly, fold, eval_add, eval_mul, eval_C, eval_θX₁, eval_θX₂,
    add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

/-- **Proof of `pairPoly_natDegree_le`.** The polynomial `⟨c_X, v_X⟩` has degree at most `2`.
`BEEP/Scalar/Theorem.lean` states this theorem again, under the name `pairPoly_natDegree_le`. -/
theorem pairPoly_natDegree_le_proof (c₁ c₂ v₁ v₂ : κ → F) :
    (R.pairPoly c₁ c₂ v₁ v₂).natDegree ≤ 2 := by
  -- Each of the four terms is a product `p q · C k` of two polynomials of degree at most `1` and
  -- a constant, so its degree is at most `1 + 1 + 0` (`natDegree_mul_le`: the degree of a
  -- product is at most the sum of the degrees; `natDegree_C`: a constant has degree `0`).
  have h11 : ∀ (p q : F[X]) (k : F), p.natDegree ≤ 1 → q.natDegree ≤ 1 →
      (p * q * C k).natDegree ≤ 2 := by
    intro p q k hp hq
    calc (p * q * C k).natDegree ≤ (p * q).natDegree + (C k).natDegree := natDegree_mul_le
      _ ≤ (p.natDegree + q.natDegree) + 0 := by
          rw [natDegree_C]
          exact Nat.add_le_add_right natDegree_mul_le 0
      _ ≤ 2 := by omega
  -- The degree of a sum is at most the largest degree of its terms (`natDegree_add_le`, three
  -- times, for the four terms of `pairPoly`).
  unfold pairPoly
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)) ?_)
  · exact h11 _ _ _ R.natDegree_θX₁_le R.natDegree_θX₁_le
  · exact h11 _ _ _ R.natDegree_θX₁_le R.natDegree_θX₂_le
  · exact h11 _ _ _ R.natDegree_θX₂_le R.natDegree_θX₁_le
  · exact h11 _ _ _ R.natDegree_θX₂_le R.natDegree_θX₂_le

-- The polynomial `⟨c_X, v_X⟩ - h(X)` has degree at most `2`, for the polynomial `h` of a reply
-- (`natDegree_sub_le`: the degree of a difference is at most the larger of the two degrees).
theorem natDegree_pairPoly_sub_le (c₁ c₂ v₁ v₂ : κ → F) (r : R.Reply) :
    (R.pairPoly c₁ c₂ v₁ v₂ - r.h).natDegree ≤ 2 :=
  (natDegree_sub_le _ _).trans (max_le (R.pairPoly_natDegree_le_proof c₁ c₂ v₁ v₂) r.hdeg)

end PairPoly

/-! ### Three facts on the forms -/

section Basics

-- In this section `u₁ u₂` are the two words, and `a` is the agreement threshold (the paper's
-- `(1 - δ) n`). Round brackets make them explicit arguments.
variable (u₁ u₂ : ι → A) (a : ℕ)

/-- For the forms, an element `α` is MCA-bad (it does not satisfy the MCA property) exactly when
there exists an `α`-pretender. Definition 3.1 of the paper defines the MCA-bad elements in the
second way. -/
theorem mcaBad'_iff_exists_pretender (s : ℕ) (α : F) :
    R.MCABad' u₁ u₂ a s α ↔ ∃ c, R.IsPretender' u₁ u₂ a s α c := by
  -- Prove the two directions separately (`constructor` splits `↔` into `→` and `←`).
  constructor
  · -- `→`: let `α` be MCA-bad (`h`), and suppose that there is no `α`-pretender (`hno`).
    intro h
    by_contra hno
    -- We contradict `h` by showing that `α` satisfies the MCA property.
    apply h
    -- Let `S` have at least `a` positions (`hS`), and let the fold agree with `c` on `S` (`hc`).
    intro S hS hc
    obtain ⟨c, hc⟩ := hc
    -- If there were no CA over `S` up to `s` positions (`hCA`), then `c` would be an
    -- `α`-pretender.
    by_contra hCA
    exact hno ⟨c, S, hS, hc, hCA⟩
  · -- `←`: let `c` be an `α`-pretender, with its set `S`, and let `α` satisfy MCA (`h`).
    intro hc h
    obtain ⟨c, S, hS, hc, hCA⟩ := hc
    -- The MCA property gives CA over `S` up to `s` positions, which `hCA` excludes.
    exact hCA (h S hS ⟨c, hc⟩)

/-- The note in Definition 3.3, for the forms: if the pair `(c₁, c₂)` matches the reply (that is,
it belongs to the constrained code), then `(α, c_α)` is consistent for every `α`. -/
theorem consistent_fold_of_matches {z : Z} {v₁ v₂ : κ → F} {r : R.Reply}
    {c₁ c₂ : κ → F} (h : R.Matches z v₁ v₂ r c₁ c₂) (α : F) :
    R.Consistent' z v₁ v₂ r α (R.fold c₁ c₂ α) := by
  -- The three conditions of matching: `φ_z(c₁) = b₁`, `φ_z(c₂) = b₂` and `⟨c_X, v_X⟩ = h`.
  obtain ⟨h₁, h₂, hp⟩ := h
  constructor
  · -- `φ_z(c_α) = θ₁(α) φ_z(c₁) + θ₂(α) φ_z(c₂) = b_α`, as `φ_z` is linear (`map_fold`).
    rw [R.map_fold, h₁, h₂]
  · -- `⟨c_α, v_α⟩` is the value of `⟨c_X, v_X⟩` at `α` (`eval_pairPoly_proof`, read from right to
    -- left), which is `h(α)`.
    rw [← R.eval_pairPoly_proof, hp]

/-- The fact that gives Theorem 1.2 from the proof of Theorem 3.4, for the forms: the folding
challenges of Theorem 1.2 are DEEP-MCA-bad challenges with respect to the constraint
`(z, 0, 0, b₁, b₂, 0)`, and they are MCA-bad with respect to `C^{≡2}`. -/
theorem pretChallenges'_subset (s : ℕ) (z : Z) (b₁ b₂ : Fin R.m → F) :
    R.pretChallenges' u₁ u₂ a s z b₁ b₂ ⊆
      R.badMCAChallenges u₁ u₂ a s z 0 0 (R.replyZero b₁ b₂) := by
  -- Let `α ∈ A_{z, b₁, b₂}`: it is MCA-bad (`hmca`), and some `α`-pretender `c`, with its set `S`
  -- (of size at least `a`, on which `c` agrees with `u_α`, and over which there is no CA up to
  -- `s` positions: `hS`, `hagree`, `hCA`), has `φ_z(c) = b_α` (`hφ`).
  intro α hα
  rw [pretChallenges', mem_filter] at hα
  obtain ⟨-, hmca, c, ⟨S, hS, hagree, hCA⟩, hφ⟩ := hα
  -- We must show that `α` is a DEEP-MCA-bad challenge and that it is MCA-bad. For the first part
  -- we take the same `c` and `S`; two things remain to be checked (the two `?_`).
  rw [badMCAChallenges, mem_filter, badChallenges, mem_filter]
  refine ⟨⟨mem_univ _, c, S, hS, hagree, ⟨hφ, ?_⟩, ?_⟩, hmca⟩
  · -- The second condition of consistency: `⟨c, 0_α⟩ = 0`, the value of the zero polynomial.
    -- The fold of `0, 0` is `0` (`smul_zero`, `add_zero`), and `⟨c, 0⟩ = 0` (`dotProduct_zero`).
    show c ⬝ᵥ R.fold (0 : κ → F) 0 α = (0 : F[X]).eval α
    simp only [fold, smul_zero, add_zero, dotProduct_zero, eval_zero]
  · -- No pair of codewords agrees with `(u₁, u₂)` on a subset `S'` of `S` with at least
    -- `|S| - s` elements (whether it matches the reply or not): it would give CA over `S` up to
    -- `s` positions.
    rintro ⟨c₁, c₂, -, S', hS'S, hcard, hag⟩
    exact hCA ⟨S', hS'S, hcard, c₁, c₂, hag⟩

end Basics

/-! ### Lemma 3.7: a parameterized line contains few pretenders -/

section Lemma37

-- The two words, the agreement threshold and the agreement loss.
variable (u₁ u₂ : ι → A) (a s : ℕ)

/-- The set `A_θ^pret` of Lemma 3.7 for the parameterized line `θ(α) = θ₁(α) g₁ + θ₂(α) g₂` and
the set `D = {(g₁, g₂)}`: the elements `α` for which there is a set `S` with `|S| ≥ a` such that
`θ(α)` agrees with `u_α` on `S`, and `(u₁, u₂)` does not agree with the pair `(g₁, g₂)` on any
subset of `S` with at least `|S| - s` elements. For a larger set `D` of pairs of codewords the
set `A_θ^pret` is smaller, so it is enough to bound this one. -/
-- (Every parameterized line `c₁ + α c₂` has this form, by `exists_weights_form`.)
def lineSet (g₁ g₂ : κ → F) : Finset F :=
  univ.filter fun α => ∃ S : Finset ι, a ≤ S.card ∧
    (∀ i ∈ S, R.enc (R.fold g₁ g₂ α) i = R.fold u₁ u₂ α i) ∧
    ¬ ∃ S' : Finset ι, S' ⊆ S ∧ S.card ≤ S'.card + s ∧ R.Agrees u₁ u₂ g₁ g₂ S'

/-- **Lemma 3.7, for the agreement threshold `a`.** The set `A_θ^pret` of a parameterized line
has at most `1 + (n - a)/(s + 1)` elements. -/
-- (In the paper, `1 + δ n/(s + 1)`. Here the division is that of `ℕ`, rounded down: the number of
-- elements is an integer. `card_pretenders_on_line_le_proof` is the lemma as the paper states
-- it, for a set `D` and with `δ`.)
theorem few_pretenders_on_line (g₁ g₂ : κ → F) :
    (R.lineSet u₁ u₂ a s g₁ g₂).card ≤ 1 + (Fintype.card ι - a) / (s + 1) := by
  -- Idea (the paper's proof): let `D` be the set of positions where `(u₁, u₂)` differs from
  -- `(g₁, g₂)`. Each counted `α` has a set `S α`, and the sets `T α = S α ∩ D` have at least
  -- `s + 1` elements, are pairwise disjoint, and have at least `|D| - (n - a)` elements each.
  -- Counting inside `D` gives the bound.
  -- `A`: the elements counted in the statement.
  set A := R.lineSet u₁ u₂ a s g₁ g₂ with hA
  -- `D`: the positions `i` where `(u₁(i), u₂(i)) ≠ (g₁(i), g₂(i))`.
  set D : Finset ι := univ.filter fun i =>
    ¬ (u₁ i = R.enc g₁ i ∧ u₂ i = R.enc g₂ i) with hD
  -- For each `α ∈ A`, the definition of `A_θ^pret` gives a set `S` of size at least `a`, on which
  -- the line and the fold agree, and no large subset of which is an agreement set with
  -- `(g₁, g₂)`.
  have hex : ∀ α ∈ A, ∃ S : Finset ι, a ≤ S.card ∧
      (∀ i ∈ S, R.enc (R.fold g₁ g₂ α) i = R.fold u₁ u₂ α i) ∧
      ¬ ∃ S' : Finset ι, S' ⊆ S ∧ S.card ≤ S'.card + s ∧ R.Agrees u₁ u₂ g₁ g₂ S' := by
    intro α hα
    -- Unfold `α ∈ A`: membership in a filter (`mem_filter`); its second part is the statement to
    -- prove.
    rw [hA, lineSet, mem_filter] at hα
    exact hα.2
  -- Choose such a set `S α` for every `α ∈ A` (the paper's `S_α`).
  choose! S hS using hex
  -- `T α = S α ∩ D`, written as a filter.
  set T : F → Finset ι := fun α => (S α).filter fun i => i ∈ D with hT
  -- (1) `|T α| ≥ s + 1`: otherwise `S α \ D` would be a large subset of `S α` on which
  -- `(u₁, u₂)` agrees with `(g₁, g₂)`.
  have hT1 : ∀ α ∈ A, s + 1 ≤ (T α).card := by
    intro α hα
    -- Suppose `|T α| < s + 1`, that is, `|T α| ≤ s`.
    by_contra hlt
    -- We contradict the third property of `S α` with the subset `S' = S α \ D`. Two things are to
    -- be checked: its size, and the agreement on it.
    apply (hS α hα).2.2
    refine ⟨(S α).filter fun i => i ∉ D, filter_subset _ _, ?_, ?_⟩
    · -- `|S α| = |T α| + |S α \ D| ≤ |S α \ D| + s` (`card_filter_add_card_filter_not`).
      have hsplit := card_filter_add_card_filter_not (s := S α) (fun i => i ∈ D)
      simp only [hT] at hlt
      omega
    · -- At a position `i` of `S α` outside `D`, `(u₁, u₂)` agrees with `(g₁, g₂)`: otherwise
      -- (`hi'`) `i` would be in `D`, by the definition of `D`.
      intro i hi
      rw [mem_filter] at hi
      by_contra hi'
      apply hi.2
      simp only [hD, mem_filter, mem_univ, true_and]
      exact hi'
  -- (2) `|T α| ≥ |D| - (n - a)`: the part of `S α` outside `D` has at most `n - |D|` elements.
  have hTd : ∀ α ∈ A, D.card - (Fintype.card ι - a) ≤ (T α).card := by
    intro α hα
    -- `a ≤ |S α|`, and `|S α| = |T α| + |S α \ D|` (`card_filter_add_card_filter_not`).
    have ha := (hS α hα).1
    have hsplit := card_filter_add_card_filter_not (s := S α) (fun i => i ∈ D)
    -- `|S α \ D| ≤ |Dᶜ| = n - |D|` (`card_compl`).
    have hout : ((S α).filter fun i => i ∉ D).card ≤ Fintype.card ι - D.card := by
      rw [← card_compl]
      exact card_le_card fun i hi => mem_compl.mpr (mem_filter.mp hi).2
    -- `|S α| ≤ n` and `|D| ≤ n` (`card_le_univ`).
    have hSn : (S α).card ≤ Fintype.card ι := card_le_univ _
    have hDn : D.card ≤ Fintype.card ι := card_le_univ _
    -- Unfold `T` and conclude by arithmetic.
    simp only [hT]
    omega
  -- (3) The sets `T α` are pairwise disjoint: two distinct elements of `A` share no position of
  -- `D`. (`(A : Set F)` views the finite set `A` as a set, and `PairwiseDisjoint T` says that
  -- `T α` and `T β` are disjoint whenever `α ≠ β` are in `A`.)
  have hdisj : (A : Set F).PairwiseDisjoint T := by
    -- Let `α, β ∈ A` with `hαβ : α ≠ β`.
    intro α hα β hβ hαβ
    -- Unfold the goal to `Disjoint (T α) (T β)` (`Function.onFun`), and then to
    -- `∀ i ∈ T α, i ∉ T β` (`disjoint_left`). Let `i ∈ T α` (`hiα`) and `i ∈ T β` (`hiβ`).
    rw [Function.onFun, disjoint_left]
    intro i hiα hiβ
    -- `i ∈ S α`, `i ∈ S β` and `i ∈ D`.
    simp only [hT, mem_filter] at hiα hiβ
    have hiD := hiα.2
    simp only [hD, mem_filter, mem_univ, true_and] at hiD
    -- `hiD : ¬ (u₁ i = g₁(i) ∧ u₂ i = g₂(i))`. Applying it, it suffices to prove that
    -- `(u₁, u₂)` agrees with `(g₁, g₂)` at `i`.
    apply hiD
    -- The agreement of the line with the fold at `i`, for `α` and for `β` (`mem_coe` turns
    -- membership in the set `(A : Set F)` back into membership in the finite set `A`), ...
    have eα := (hS α (mem_coe.mp hα)).2.1 i hiα.1
    have eβ := (hS β (mem_coe.mp hβ)).2.1 i hiβ.1
    -- ... with the folds written out and everything evaluated at `i`: the encoding map is linear
    -- (`map_add`, `map_smul`), and words are added and scaled entry by entry (`Pi.add_apply`,
    -- `Pi.smul_apply`). Now
    -- `eα : θ₁(α) g₁(i) + θ₂(α) g₂(i) = θ₁(α) u₁(i) + θ₂(α) u₂(i)`, and `eβ` with `β`.
    simp only [fold, map_add, map_smul, Pi.add_apply, Pi.smul_apply] at eα eβ
    -- These are the two equations of `eq_zero_of_two_folds` for
    -- `(e₁, e₂) = (u₁(i) - g₁(i), u₂(i) - g₂(i))`, after moving everything to one side. The
    -- symbols `u₁(i)`, `g₁(i)`, ... are vectors of the alphabet `A`, so the rearrangement is an
    -- identity of vectors (`linear_combination (norm := module)`).
    have h0 := R.eq_zero_of_two_folds (e₁ := u₁ i - R.enc g₁ i) (e₂ := u₂ i - R.enc g₂ i) hαβ
      (by simp only [fold]; linear_combination (norm := module) -eα)
      (by simp only [fold]; linear_combination (norm := module) -eβ)
    -- So `e₁ = e₂ = 0`, that is, `u₁(i) = g₁(i)` and `u₂(i) = g₂(i)` (`sub_eq_zero`).
    exact ⟨sub_eq_zero.mp h0.1, sub_eq_zero.mp h0.2⟩
  -- The sets `T α` fit disjointly into `D`: `∑_{α ∈ A} |T α| ≤ |D|`.
  have hsum : ∑ α ∈ A, (T α).card ≤ D.card := by
    -- For pairwise disjoint sets, `#(⋃_{α ∈ A} T α) = ∑_{α ∈ A} #(T α)` (`card_biUnion`). Read
    -- from right to left (`←`), this turns the goal into `#(⋃_{α ∈ A} T α) ≤ #D`.
    rw [← card_biUnion hdisj]
    -- The union lies in `D`, since each `T α = S α ∩ D` does (`biUnion_subset`).
    refine card_le_card (biUnion_subset.mpr fun α _ i hi => ?_)
    simp only [hT, mem_filter] at hi
    exact hi.2
  -- First consequence: `#A · (s + 1) ≤ #D`, using (1). A constant sum is `#A • c` (`sum_const`),
  -- and `#A • c = #A * c` (`smul_eq_mul`); `sum_le_sum` compares two sums term by term.
  have h1 : A.card * (s + 1) ≤ D.card :=
    calc A.card * (s + 1) = ∑ α ∈ A, (s + 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ α ∈ A, (T α).card := sum_le_sum hT1
      _ ≤ D.card := hsum
  -- Second consequence: `#A · (#D - (n - a)) ≤ #D`, using (2).
  have h2 : A.card * (D.card - (Fintype.card ι - a)) ≤ D.card :=
    calc A.card * (D.card - (Fintype.card ι - a))
        = ∑ α ∈ A, (D.card - (Fintype.card ι - a)) := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ α ∈ A, (T α).card := sum_le_sum hTd
      _ ≤ D.card := hsum
  -- The final count, as in the paper. We show `(#A - 1)(s + 1) ≤ n - a`.
  have key : (A.card - 1) * (s + 1) ≤ Fintype.card ι - a := by
    rcases Nat.eq_zero_or_pos A.card with hb | hb
    · -- If `#A = 0`, the left-hand side is `0` (`Nat.zero_sub`, `Nat.zero_mul`).
      rw [hb, Nat.zero_sub, Nat.zero_mul]
      exact Nat.zero_le _
    · -- If `#A ≥ 1`, write `#A = m + 1`. The goal becomes `m (s + 1) ≤ n - a`.
      obtain ⟨m, hm⟩ : ∃ m, A.card = m + 1 := ⟨A.card - 1, by omega⟩
      rw [hm] at h1 h2 ⊢
      rw [Nat.add_sub_cancel]
      -- Either `#D ≤ (n - a) + (s + 1)` or `#D > (n - a) + (s + 1)`.
      rcases le_or_gt D.card (Fintype.card ι - a + (s + 1)) with hd | hd
      · -- First case: `m (s + 1) + (s + 1) = (m + 1)(s + 1) ≤ #D ≤ (n - a) + (s + 1)`
        -- (`add_one_mul : (m + 1) x = m x + x`). Here `omega` treats the product `m (s + 1)` as
        -- one unknown number.
        have h3 : (m + 1) * (s + 1) = m * (s + 1) + (s + 1) := add_one_mul m (s + 1)
        omega
      · -- Second case: put `k = #D - (n - a)`, so that `k ≥ s + 1` (`hj`). Then
        -- `m (s + 1) ≤ m k` (`h3`), and `m k + k = (m + 1) k ≤ #D = k + (n - a)` (`h4` and
        -- `h2`), so `m k ≤ n - a`.
        have hj : s + 1 ≤ D.card - (Fintype.card ι - a) := by omega
        have h3 : m * (s + 1) ≤ m * (D.card - (Fintype.card ι - a)) :=
          Nat.mul_le_mul_left m hj
        have h4 : (m + 1) * (D.card - (Fintype.card ι - a)) =
            m * (D.card - (Fintype.card ι - a)) + (D.card - (Fintype.card ι - a)) :=
          add_one_mul m _
        omega
  -- Dividing by `s + 1`: `#A - 1 ≤ (n - a)/(s + 1)`. For natural numbers,
  -- `x ≤ y / k ↔ x k ≤ y` when `k > 0` (`Nat.le_div_iff_mul_le`).
  have hdiv : A.card - 1 ≤ (Fintype.card ι - a) / (s + 1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos s)).mpr key
  -- So `#A ≤ 1 + (n - a)/(s + 1)`.
  omega

end Lemma37

end Setup

/-! ### The vector `U` of Lemma 3.9 -/

section TheU

-- In this section `V` is any `F`-vector space: an abelian group (`AddCommGroup V`) with a scalar
-- multiplication by `F` (`Module F V`). Below it is `F^ℓ`, the space of messages, that is, of
-- codewords.
variable {V : Type*} [AddCommGroup V] [Module F V]

/-- The vector `U((α₁, v₁), (α₂, v₂), (α₃, v₃)) = (α₃ - α₁)(v₂ - v₁) - (α₂ - α₁)(v₃ - v₁)` of
Lemma 3.9. For codewords `v₁, v₂, v₃` it is a codeword. -/
def defect (α₁ : F) (v₁ : V) (α₂ : F) (v₂ : V) (α₃ : F) (v₃ : V) : V :=
  (α₃ - α₁) • (v₂ - v₁) - (α₂ - α₁) • (v₃ - v₁)

/-- The parameterized line through `(α₁, v₁)` and `(α₂, v₂)` contains `(α₁, v₁)`. -/
-- For `α₁ ≠ α₂`, the line through the two tuples is `θ(α) = c₁ + α c₂`, with
-- `c₂ = (α₂ - α₁)⁻¹ (v₂ - v₁)` and `c₁ = v₁ - α₁ c₂`, as in the proof of Lemma 3.11. At `α₁` it
-- passes through `v₁`.
theorem line_fst (α₁ α₂ : F) (v₁ v₂ : V) :
    v₁ = (v₁ - α₁ • ((α₂ - α₁)⁻¹ • (v₂ - v₁))) + α₁ • ((α₂ - α₁)⁻¹ • (v₂ - v₁)) :=
  -- `sub_add_cancel x y : x - y + y = x`, flipped by `.symm`.
  (sub_add_cancel _ _).symm

/-- The parameterized line through `(α₁, v₁)` and `(α₂, v₂)` contains `(α₂, v₂)`. -/
-- At `α₂` the same line passes through `v₂` (this needs `α₁ ≠ α₂`).
theorem line_snd {α₁ α₂ : F} (h12 : α₁ ≠ α₂) (v₁ v₂ : V) :
    v₂ = (v₁ - α₁ • ((α₂ - α₁)⁻¹ • (v₂ - v₁))) + α₂ • ((α₂ - α₁)⁻¹ • (v₂ - v₁)) := by
  -- `α₂ - α₁ ≠ 0` (`sub_ne_zero : x - y ≠ 0 ↔ x ≠ y`, and `Ne.symm h12 : α₂ ≠ α₁`).
  have h21 : α₂ - α₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
  -- First `v₂ = v₁ + ((α₂ - α₁)(α₂ - α₁)⁻¹)(v₂ - v₁)`: rewrite `(α₂ - α₁)(α₂ - α₁)⁻¹ = 1`
  -- (`mul_inv_cancel₀`) and `1 • v = v` (`one_smul`); what is left, `v₂ = v₁ + (v₂ - v₁)`, holds
  -- in every abelian group (`abel`).
  calc v₂ = v₁ + ((α₂ - α₁) * (α₂ - α₁)⁻¹) • (v₂ - v₁) := by
        rw [mul_inv_cancel₀ h21, one_smul]; abel
    -- The last `_` is the right-hand side of the statement. Both sides agree after expanding
    -- (`module`), with `(α₂ - α₁)⁻¹` treated as an unknown scalar.
    _ = _ := by module

/-- **Lemma 3.9, one direction.** If `U = 0` and `α₁ ≠ α₂`, then `(α₃, v₃)` lies on the
parameterized line through `(α₁, v₁)` and `(α₂, v₂)`. -/
theorem onLine_of_defect_eq_zero {α₁ α₂ α₃ : F} {v₁ v₂ v₃ : V} (h12 : α₁ ≠ α₂)
    (h : defect α₁ v₁ α₂ v₂ α₃ v₃ = 0) :
    v₃ = (v₁ - α₁ • ((α₂ - α₁)⁻¹ • (v₂ - v₁))) + α₃ • ((α₂ - α₁)⁻¹ • (v₂ - v₁)) := by
  have h21 : α₂ - α₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm h12)
  -- `U` is `x - y` with `x = (α₃ - α₁)(v₂ - v₁)` and `y = (α₂ - α₁)(v₃ - v₁)`, and
  -- `x - y = 0 ↔ x = y` (`sub_eq_zero`).
  have h' : (α₃ - α₁) • (v₂ - v₁) = (α₂ - α₁) • (v₃ - v₁) := sub_eq_zero.mp h
  -- Divide by `α₂ - α₁`: rewrite `(α₃ - α₁)(v₂ - v₁)` as `(α₂ - α₁)(v₃ - v₁)` (`h'`), and then
  -- `(α₂ - α₁)⁻¹ ((α₂ - α₁) v) = ((α₂ - α₁)⁻¹ (α₂ - α₁)) v = 1 v = v` (`smul_smul`,
  -- `inv_mul_cancel₀`, `one_smul`).
  have h'' : v₃ - v₁ = (α₂ - α₁)⁻¹ • ((α₃ - α₁) • (v₂ - v₁)) := by
    rw [h', smul_smul, inv_mul_cancel₀ h21, one_smul]
  -- `v₃ = v₁ + (v₃ - v₁) = v₁ + (α₂ - α₁)⁻¹ (α₃ - α₁)(v₂ - v₁)`, which is the right-hand side
  -- after expanding (`module`).
  calc v₃ = v₁ + (v₃ - v₁) := by abel
    _ = v₁ + (α₂ - α₁)⁻¹ • ((α₃ - α₁) • (v₂ - v₁)) := by rw [h'']
    _ = _ := by module

/-- **Lemma 3.9, other direction.** Three tuples on one parameterized line `θ(α) = c₁ + α c₂`
have `U = 0`. -/
theorem defect_eq_zero_of_onLine {c₁ c₂ : V} {α₁ α₂ α₃ : F} {v₁ v₂ v₃ : V}
    (h₁ : v₁ = c₁ + α₁ • c₂) (h₂ : v₂ = c₁ + α₂ • c₂) (h₃ : v₃ = c₁ + α₃ • c₂) :
    defect α₁ v₁ α₂ v₂ α₃ v₃ = 0 := by
  -- Replace `v₁, v₂, v₃` by their values on the line.
  subst h₁ h₂ h₃
  -- `U = (α₃ - α₁)(α₂ - α₁) c₂ - (α₂ - α₁)(α₃ - α₁) c₂ = 0`.
  simp only [defect]
  module

/-- **Lemma 3.9.** For `α₁ ≠ α₂`, the three tuples `(α_i, v_i)` belong to the same parameterized
line `θ(α) = c₁ + α c₂` if and only if `U((α_i, v_i)) = 0`. -/
-- (The paper assumes `α₁, α₂, α₃` pairwise distinct; only `α₁ ≠ α₂` is needed.)
theorem defect_eq_zero_iff {α₁ α₂ α₃ : F} {v₁ v₂ v₃ : V} (h12 : α₁ ≠ α₂) :
    defect α₁ v₁ α₂ v₂ α₃ v₃ = 0 ↔
      ∃ c₁ c₂ : V, v₁ = c₁ + α₁ • c₂ ∧ v₂ = c₁ + α₂ • c₂ ∧ v₃ = c₁ + α₃ • c₂ := by
  constructor
  · -- `→`: the line through the first two tuples (`line_fst`, `line_snd`) contains the third
    -- (`onLine_of_defect_eq_zero`). The two `_` are its `c₁` and `c₂`, which Lean infers.
    intro h
    exact ⟨_, _, line_fst α₁ α₂ v₁ v₂, line_snd h12 v₁ v₂, onLine_of_defect_eq_zero h12 h⟩
  · -- `←`: `defect_eq_zero_of_onLine`.
    intro h
    obtain ⟨c₁, c₂, h₁, h₂, h₃⟩ := h
    exact defect_eq_zero_of_onLine h₁ h₂ h₃

end TheU

/-! ### Suprema of sizes of subsets of `F` -/

section Suprema

-- In this section `I` is any nonempty type and `f` assigns a subset of `F` to each of its
-- elements. Below, `I` is a type of constraints: those with a given first entry, in `maxDeepBad`
-- (`BEEP/Scalar/Defs.lean`), and the same constraints given by their other entries, in `maxBad`.
-- The numbers `|f p|` are at most `|F|`, so their supremum `⨆ p, |f p|` is their maximum. The
-- three facts below say this.
variable {I : Type*} (f : I → Finset F)

-- The numbers `|f p|` are bounded above by `|F|` (`card_le_univ`).
theorem bddAbove_card : BddAbove (Set.range fun p => (f p).card) := by
  refine ⟨Fintype.card F, ?_⟩
  rintro k ⟨p, rfl⟩
  exact card_le_univ _

-- Each `|f p|` is at most the supremum (`le_ciSup`, for a family that is bounded above).
theorem card_le_iSup (p : I) : (f p).card ≤ ⨆ p, (f p).card :=
  le_ciSup (bddAbove_card f) p

-- The supremum is attained: a nonempty set of natural numbers that is bounded above contains its
-- supremum (`Nat.sSup_mem`).
theorem exists_card_eq_iSup [Nonempty I] : ∃ p, (f p).card = ⨆ p, (f p).card :=
  Nat.sSup_mem (Set.range_nonempty fun p => (f p).card) (bddAbove_card f)

-- Hence `t ≤ ⨆ p, |f p|` exactly when `t ≤ |f p|` for some `p`.
theorem le_iSup_card_iff [Nonempty I] (t : ℕ) : t ≤ ⨆ p, (f p).card ↔ ∃ p, t ≤ (f p).card := by
  constructor
  · -- `→`: take a `p` that attains the supremum.
    intro h
    obtain ⟨p, hp⟩ := exists_card_eq_iSup f
    exact ⟨p, h.trans hp.symm.le⟩
  · -- `←`: `t ≤ |f p| ≤` the supremum.
    rintro ⟨p, hp⟩
    exact hp.trans (card_le_iSup f p)

end Suprema

namespace Setup

variable (R : Setup F A κ ι Z)

/-- **Lemma 3.10.** If three tuples `(α_i, v_i)` have `φ_z(v_i) = θ₁(α_i) b₁ + θ₂(α_i) b₂` (the
first of the two conditions of consistency in Definition 3.3), then `φ_z(U((α_i, v_i))) = 0`. -/
theorem evader_defect_eq_zero {z : Z} {b₁ b₂ : Fin R.m → F} {α₁ α₂ α₃ : F}
    {v₁ v₂ v₃ : κ → F} (h₁ : R.φ z v₁ = R.fold b₁ b₂ α₁) (h₂ : R.φ z v₂ = R.fold b₁ b₂ α₂)
    (h₃ : R.φ z v₃ = R.fold b₁ b₂ α₃) : R.φ z (defect α₁ v₁ α₂ v₂ α₃ v₃) = 0 := by
  -- `φ_z` is linear (`map_sub`, `map_smul`): this is the property of the zero evader that the
  -- paper uses. Substitute the three values `φ_z(v_i)` and write the folds and the weights out.
  simp only [defect, map_sub, map_smul, h₁, h₂, h₃, fold, θ₁, θ₂]
  -- What remains is an identity of vectors: the coefficients of `b₁` and of `b₂` cancel.
  module

/-! ### Lemma 3.11 and the double count of the proof of Theorem 3.4 -/

section Counting

-- The two words, the agreement threshold and the agreement loss.
variable (u₁ u₂ : ι → A) (a s : ℕ)

/-! #### Counting the triples with `U ≠ 0` -/

/-- For a set `A` of elements and a choice of a codeword `p α` for each of them: the ordered
triples of distinct elements of `A` whose tuples `(α, p α)` have `U ≠ 0`. -/
def goodTriples (_R : Setup F A κ ι Z) (A : Finset F) (p : F → κ → F) : Finset (F × F × F) :=
  (A ×ˢ A ×ˢ A).filter fun t =>
    t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
      defect t.1 (p t.1) t.2.1 (p t.2.1) t.2.2 (p t.2.2) ≠ 0

/-- **The count of the proof of Lemma 3.11.** Let `A` be a set of elements with a codeword `p α`
for each of them, and assume that for every two elements `x ≠ y` of `A`, at most `N - 2` further
ones have their tuple on the parameterized line through `(x, p x)` and `(y, p y)` (that is,
`U = 0`). Then, with `h = |A|`, there are at least `h (h - 1) (h - N)` ordered triples of distinct
elements of `A` whose tuples have `U ≠ 0`. -/
-- (For a pair `x ≠ y`, the line through the two tuples contains them and at most `N - 2` others.
-- So among the `h - 2` elements other than `x` and `y`, at least `(h - 2) - (N - 2) = h - N` are
-- off the line: the count of the paper needs no correction for the two tuples on the line.)
theorem card_goodTriples (A : Finset F) (p : F → κ → F) (N : ℕ)
    (hline : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      (((A.erase x).erase y).filter fun β => defect x (p x) y (p y) β (p β) = 0).card + 2 ≤ N) :
    A.card * (A.card - 1) * (A.card - N) ≤ (R.goodTriples A p).card := by
  -- The abbreviation `h = |A|`.
  set h := A.card with hh
  -- For a fixed ordered pair `x ≠ y`, at least `h - N` third elements give a good triple.
  have inner : ∀ x ∈ A, ∀ y ∈ A.erase x, h - N ≤ (A.filter fun β =>
      x ≠ y ∧ x ≠ β ∧ y ≠ β ∧ defect x (p x) y (p y) β (p β) ≠ 0).card := by
    intro x hx y hy
    -- From `y ∈ A \ {x}`: `x ≠ y` (`ne_of_mem_erase`, flipped) and `y ∈ A`.
    have hxy : x ≠ y := (ne_of_mem_erase hy).symm
    have hyA : y ∈ A := mem_of_mem_erase hy
    -- `#(A \ {x, y}) = h - 2`.
    have hYcard : ((A.erase x).erase y).card = h - 2 := by
      rw [card_erase_of_mem hy, card_erase_of_mem hx, ← hh]
      omega
    -- The `β` with `U = 0`: `#(...) + 2 ≤ N` (the hypothesis).
    have hcol := hline x hx y hyA hxy
    -- `A \ {x, y}` splits into the `β` with `U = 0` and the others.
    have hsplit := card_filter_add_card_filter_not (s := (A.erase x).erase y)
      (fun β => defect x (p x) y (p y) β (p β) = 0)
    -- The others belong to the set counted in the goal.
    have hsubset : (((A.erase x).erase y).filter fun β =>
        ¬ defect x (p x) y (p y) β (p β) = 0) ⊆
        A.filter fun β => x ≠ y ∧ x ≠ β ∧ y ≠ β ∧ defect x (p x) y (p y) β (p β) ≠ 0 := by
      intro β hβ
      rw [mem_filter] at hβ ⊢
      -- `hβ1 : β ≠ y ∧ β ≠ x ∧ β ∈ A` (`mem_erase`, twice).
      have hβ1 := hβ.1
      rw [mem_erase, mem_erase] at hβ1
      exact ⟨hβ1.2.2, hxy, Ne.symm hβ1.2.1, Ne.symm hβ1.1, hβ.2⟩
    have := card_le_card hsubset
    -- Arithmetic: `#(others) = (h - 2) - #(U = 0) ≥ (h - 2) - (N - 2) = h - N`.
    omega
  -- Summing over `y`: for `x ∈ A`, `(h - 1)(h - N) ≤ ∑_{y ∈ A} #{β | (x, y, β) is good}`.
  have step : ∀ x ∈ A, (h - 1) * (h - N) ≤ ∑ y ∈ A, (A.filter fun β =>
      x ≠ y ∧ x ≠ β ∧ y ≠ β ∧ defect x (p x) y (p y) β (p β) ≠ 0).card := by
    intro x hx
    -- `(h - 1)(h - N) = ∑_{y ∈ A \ {x}} (h - N)`, since `#(A \ {x}) = h - 1`
    calc (h - 1) * (h - N) = ∑ y ∈ A.erase x, (h - N) := by
          rw [sum_const, card_erase_of_mem hx, smul_eq_mul]
      -- `≤ ∑_{y ∈ A \ {x}} #{...}`, term by term by `inner`
      _ ≤ ∑ y ∈ A.erase x, (A.filter fun β =>
            x ≠ y ∧ x ≠ β ∧ y ≠ β ∧ defect x (p x) y (p y) β (p β) ≠ 0).card :=
          sum_le_sum (inner x hx)
      -- `≤ ∑_{y ∈ A} #{...}`: a sum of natural numbers can only grow with the index set
      _ ≤ _ := sum_le_sum_of_subset (erase_subset x A)
  -- `#goodTriples = ∑_{x ∈ A} ∑_{y ∈ A} #{β ∈ A | (x, y, β) is good}` (`card_filter`,
  -- `sum_product`).
  have hcount : (R.goodTriples A p).card = ∑ x ∈ A, ∑ y ∈ A, (A.filter fun β =>
      x ≠ y ∧ x ≠ β ∧ y ≠ β ∧ defect x (p x) y (p y) β (p β) ≠ 0).card := by
    simp only [goodTriples, card_filter, sum_product]
  -- `h (h - 1)(h - N) = ∑_{x ∈ A} (h - 1)(h - N) ≤ ∑_x ∑_y #{...} = #goodTriples`.
  calc h * (h - 1) * (h - N) = ∑ x ∈ A, (h - 1) * (h - N) := by
        rw [sum_const, smul_eq_mul, mul_assoc]
    _ ≤ _ := sum_le_sum step
    _ = _ := hcount.symm

/-! #### The sets `P` and `T_z` -/

/-- The tuples `(α, c)` with `α ∈ E` such that the codeword `c` agrees with `u_α` on at least `a`
positions (that is, `c` is `δ`-close to `u_α`). With `E` the whole field this is the set `P` of
the paper, and with `E` the set of MCA-bad elements it is `P^MCA`. -/
def closePts (E : Finset F) : Finset (F × (κ → F)) :=
  univ.filter fun p => p.1 ∈ E ∧
    a ≤ (univ.filter fun i => R.enc p.2 i = R.fold u₁ u₂ p.1 i).card

/-- `|P| ≤ |E| L`: for each of the elements `α ∈ E`, the codewords that agree with `u_α` on at
least `a` positions are at most `L`. With `E` the whole field this is `|P| ≤ |F| L`, and with `E`
the set of MCA-bad elements it is `|P^MCA| ≤ ε_MCA |F| L`. -/
theorem card_closePts (E : Finset F) (L : ℕ) (hL : R.ListDecodable' a L) :
    (R.closePts u₁ u₂ a E).card ≤ E.card * L := by
  -- Sort the tuples by their element `α = p.1`, which belongs to `E`
  -- (`card_eq_sum_card_fiberwise`: `#P = ∑_{α ∈ E} #{p ∈ P | p.1 = α}`).
  have hmaps : Set.MapsTo Prod.fst (R.closePts u₁ u₂ a E : Set (F × (κ → F)))
      (E : Set F) := by
    intro p hp
    rw [mem_coe, closePts, mem_filter] at hp
    exact mem_coe.mpr hp.2.1
  rw [card_eq_sum_card_fiberwise hmaps]
  calc ∑ α ∈ E, ((R.closePts u₁ u₂ a E).filter fun p => p.1 = α).card
      ≤ ∑ α ∈ E, L := by
        -- Term by term: `p ↦ p.2` sends the tuples with element `α` injectively into the set of
        -- codewords that agree with the fold on at least `a` positions, which has at most `L`
        -- elements (`hL` for the word `fold u₁ u₂ α`).
        refine sum_le_sum fun α _ =>
          (card_le_card_of_injOn Prod.snd ?_ ?_).trans (hL (R.fold u₁ u₂ α))
        · -- It lands in that set: this is the definition of `closePts`, with `p.1 = α`.
          intro p hp
          rw [mem_coe, mem_filter, closePts, mem_filter] at hp
          rw [mem_coe, mem_filter]
          exact ⟨mem_univ _, hp.2 ▸ hp.1.2.2⟩
        · -- It is injective: `p.2 = p'.2` and `p.1 = α = p'.1` give `p = p'`.
          intro p hp p' hp' h
          rw [mem_coe, mem_filter] at hp hp'
          exact Prod.ext (hp.2.trans hp'.2.symm) h
    -- `∑_{α ∈ E} L = #E · L`.
    _ = E.card * L := by rw [sum_const, smul_eq_mul]

/-- Ordered triples of tuples of `Pts` with distinct elements `α_i` and `U ≠ 0`. -/
def triples (_R : Setup F A κ ι Z) (Pts : Finset (F × (κ → F))) :
    Finset ((F × (κ → F)) × (F × (κ → F)) × (F × (κ → F))) :=
  (Pts ×ˢ Pts ×ˢ Pts).filter fun t =>
    t.1.1 ≠ t.2.1.1 ∧ t.1.1 ≠ t.2.2.1 ∧ t.2.1.1 ≠ t.2.2.1 ∧
      defect t.1.1 t.1.2 t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2 ≠ 0

-- There are at most `|Pts|³` such triples.
theorem card_triples_le (Pts : Finset (F × (κ → F))) :
    (R.triples Pts).card ≤ Pts.card ^ 3 := by
  -- A filter has at most as many elements as the set it filters (`card_filter_le`), ...
  calc (R.triples Pts).card ≤ (Pts ×ˢ Pts ×ˢ Pts).card := card_filter_le _ _
    -- ... and `#(P × P × P) = #P ^ 3` (`card_product` twice, then `ring`).
    _ = Pts.card ^ 3 := by rw [card_product, card_product]; ring

/-- The set `T_z` of the paper, for the tuples of `Pts`: the triples of `Pts` such that
1) `φ_z(U) = 0`; 2) `U ≠ 0`; and 3) the `α_i` are distinct. With `Pts = P` this is `T_z`, and
with `Pts = P^MCA` it is `T_z^MCA`. It depends on `z` and on `Pts`, and not on the other entries
of a constraint. -/
-- (Conditions 2 and 3 are in `triples`.)
def vanishTriples (Pts : Finset (F × (κ → F))) (z : Z) :
    Finset ((F × (κ → F)) × (F × (κ → F)) × (F × (κ → F))) :=
  (R.triples Pts).filter fun t =>
    R.φ z (defect t.1.1 t.1.2 t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2) = 0

/-- **The double count of the proof of Theorem 3.4.** Let every nonzero `v ∈ F^ℓ` have
`φ_z(v) = 0` for at most `M` of the `z ∈ Z`. A triple with `U ≠ 0` belongs to `T_z` for at most
`M` of the `z`, since `φ_z(U) = 0` for each of them. Hence `∑_z |T_z| ≤ #triples · M`. -/
theorem sum_card_vanishTriples (Pts : Finset (F × (κ → F))) (M : ℕ)
    (hM : ∀ v : κ → F, v ≠ 0 → (univ.filter fun z : Z => R.φ z v = 0).card ≤ M) :
    ∑ z : Z, (R.vanishTriples Pts z).card ≤ (R.triples Pts).card * M := by
  -- Write `#T_z` as `∑_{t ∈ triples} [φ_z(U(t)) = 0]` (`card_filter`), and exchange the two sums
  -- (`sum_comm`).
  simp only [vanishTriples, card_filter]
  rw [sum_comm]
  calc ∑ t ∈ R.triples Pts, ∑ z : Z,
        (if R.φ z (defect t.1.1 t.1.2 t.2.1.1 t.2.1.2 t.2.2.1 t.2.2.2) = 0 then 1 else 0)
      ≤ ∑ t ∈ R.triples Pts, M := by
        -- Term by term: fix a triple `t ∈ triples` (`ht`).
        refine sum_le_sum fun t ht => ?_
        -- Back from indicators to a size: the goal is `#{z | φ_z(U(t)) = 0} ≤ M`.
        rw [← card_filter]
        -- Unfold `t ∈ triples`: its last part is `U(t) ≠ 0`, and `hM` applies.
        simp only [triples, mem_filter] at ht
        exact hM _ ht.2.2.2.2
    -- `∑_{t ∈ triples} M = #triples · M`.
    _ = (R.triples Pts).card * M := by rw [sum_const, smul_eq_mul]

/-- The good triples of a set `A` inject into `T_z`: `(x, y, β) ↦ ((x, p x), (y, p y), (β, p β))`,
if the tuples `(α, p α)` with `α ∈ A` belong to `Pts` and have `φ_z(p α) = b_α`. -/
theorem card_goodTriples_le (Pts : Finset (F × (κ → F))) (z : Z) (b₁ b₂ : Fin R.m → F)
    (A : Finset F) (p : F → κ → F) (hsub : ∀ α ∈ A, (α, p α) ∈ Pts)
    (hφ : ∀ α ∈ A, R.φ z (p α) = R.fold b₁ b₂ α) :
    (R.goodTriples A p).card ≤ (R.vanishTriples Pts z).card := by
  -- The map is injective and lands in `T_z` (`card_le_card_of_injOn`, two goals `?_`).
  refine card_le_card_of_injOn (fun t => ((t.1, p t.1), (t.2.1, p t.2.1), (t.2.2, p t.2.2)))
    ?_ ?_
  · -- It lands in `T_z`. Let `t = (x, y, β)` be good: `x, y, β ∈ A` (`h₁ h₂ h₃`), they are
    -- distinct (`hne₁ hne₂ hne₃`), and `U ≠ 0` (`hdef`).
    intro t ht
    simp only [goodTriples, mem_coe, mem_filter, mem_product] at ht
    obtain ⟨⟨h₁, h₂, h₃⟩, hne₁, hne₂, hne₃, hdef⟩ := ht
    -- Unfold what membership in `T_z` requires ...
    simp only [vanishTriples, triples, mem_coe, mem_filter, mem_product]
    -- ... and supply it: the tuples are in `Pts`, the elements are distinct, `U ≠ 0`, and
    -- `φ_z(U) = 0` by Lemma 3.10 (`evader_defect_eq_zero`).
    exact ⟨⟨⟨hsub _ h₁, hsub _ h₂, hsub _ h₃⟩, hne₁, hne₂, hne₃, hdef⟩,
      R.evader_defect_eq_zero (hφ _ h₁) (hφ _ h₂) (hφ _ h₃)⟩
  · -- It is injective: equal images have equal elements (`Prod.mk.injEq`).
    intro t _ t' _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1.1 (Prod.ext h.2.1.1 h.2.2.1)

/-! #### A consistent pretender for each DEEP-MCA-bad challenge -/

/-- A consistent `α`-pretender chosen at a DEEP-MCA-bad challenge `α` (junk if `α` is not one):
the paper's `c_α` in the proof of Lemma 3.11. -/
def wit (z : Z) (v₁ v₂ : κ → F) (r : R.Reply) (α : F) : κ → F :=
  -- `if h : P then x else y` is `x` if `P` holds and `y` otherwise; in the first branch `h` is a
  -- proof of `P`. From `h : ∃ c, ...` the axiom of choice gives a witness, `h.choose`.
  if h : R.BadChallenge u₁ u₂ a s z v₁ v₂ r α then h.choose else 0

/-- At a DEEP-MCA-bad challenge `α`, the chosen codeword `c_α` is a consistent `α`-pretender: it
has a set `S` with `|S| ≥ a` such that `c_α` agrees with `u_α` on `S`, `(α, c_α)` is consistent,
and no pair of codewords matches the reply and agrees with `(u₁, u₂)` on a subset of `S` with at
least `|S| - s` elements. -/
theorem wit_spec {z : Z} {v₁ v₂ : κ → F} {r : R.Reply} {α : F}
    (hα : α ∈ R.badChallenges u₁ u₂ a s z v₁ v₂ r) :
    ∃ S : Finset ι, a ≤ S.card ∧
      (∀ i ∈ S, R.enc (R.wit u₁ u₂ a s z v₁ v₂ r α) i = R.fold u₁ u₂ α i) ∧
      R.Consistent' z v₁ v₂ r α (R.wit u₁ u₂ a s z v₁ v₂ r α) ∧
      ¬ ∃ c₁ c₂ : κ → F, R.Matches z v₁ v₂ r c₁ c₂ ∧
          ∃ S' : Finset ι, S' ⊆ S ∧ S.card ≤ S'.card + s ∧ R.Agrees u₁ u₂ c₁ c₂ S' := by
  -- `α ∈ badChallenges` unfolds to `BadChallenge`.
  have h : R.BadChallenge u₁ u₂ a s z v₁ v₂ r α := (mem_filter.mp hα).2
  -- Unfold `wit` and take the first branch of the `if` (`dite_eq_left h`): the codeword is
  -- `h.choose`.
  rw [wit, dite_eq_left h]
  -- `h.choose_spec` says that `h.choose` has the property required in `h`.
  exact h.choose_spec

/-- **Lemma 3.8, in the form that the proof of Lemma 3.11 uses:** a parameterized line that
contains two of the tuples `(α, c_α)` contains at most `N` of them. Here `A` is a set of
DEEP-MCA-bad challenges of one constraint, and `x ≠ y` are two of its elements: at most `N - 2`
further elements of `A` have their tuple on the parameterized line through `(x, c_x)` and
`(y, c_y)` (that is, `U = 0`). -/
-- (`card_consistentPretenders_on_line_le_proof` is the lemma as the paper states it. The cases of
-- the proof below are those of the paper's proof.)
theorem card_collinear_le {z : Z} {v₁ v₂ : κ → F} {r : R.Reply} {A : Finset F}
    (hA : A ⊆ R.badChallenges u₁ u₂ a s z v₁ v₂ r) {x y : F} (hx : x ∈ A) (hy : y ∈ A)
    (hxy : x ≠ y) :
    (((A.erase x).erase y).filter fun β =>
        defect x (R.wit u₁ u₂ a s z v₁ v₂ r x) y (R.wit u₁ u₂ a s z v₁ v₂ r y) β
          (R.wit u₁ u₂ a s z v₁ v₂ r β) = 0).card + 2 ≤ boundNat (Fintype.card ι) a s := by
  -- Abbreviations: `p` for the choice of codewords, `Col` for the set counted, and `E` for
  -- `{x} ∪ {y} ∪ Col`, the elements of `A` whose tuple is on the line.
  set p := R.wit u₁ u₂ a s z v₁ v₂ r with hp
  set Col := ((A.erase x).erase y).filter fun β => defect x (p x) y (p y) β (p β) = 0 with hCol
  set E := insert x (insert y Col) with hE
  -- The elements of `E` belong to `A`.
  have hEA : ∀ β ∈ E, β ∈ A := by
    intro β hβ
    rcases mem_insert.mp hβ with h | hβ
    · rw [h]; exact hx
    rcases mem_insert.mp hβ with h | hβ
    · rw [h]; exact hy
    · rw [hCol, mem_filter] at hβ
      exact mem_of_mem_erase (mem_of_mem_erase hβ.1)
  -- The line `θ` through `(x, p x)` and `(y, p y)` is `θ(α) = c₁ + α c₂` with
  -- `c₂ = (y - x)⁻¹ (p y - p x)` and `c₁ = p x - x c₂`. Write it with the weights:
  -- `θ(α) = θ₁(α) g₁ + θ₂(α) g₂` (`exists_weights_form`).
  obtain ⟨g₁, g₂, hg⟩ := R.exists_weights_form
    (p x - x • ((y - x)⁻¹ • (p y - p x))) ((y - x)⁻¹ • (p y - p x))
  -- For every `β ∈ E`, the codeword `p β` is `θ(β)`.
  have hline : ∀ β ∈ E, p β = R.fold g₁ g₂ β := by
    intro β hβ
    rw [← hg β]
    rcases mem_insert.mp hβ with h | hβ
    · -- `β = x`: `θ(x) = p x` (`line_fst`).
      rw [h]; exact line_fst x y (p x) (p y)
    rcases mem_insert.mp hβ with h | hβ
    · -- `β = y`: `θ(y) = p y` (`line_snd`).
      rw [h]; exact line_snd hxy (p x) (p y)
    · -- `β ∈ Col`: `U = 0` gives `θ(β) = p β` (`onLine_of_defect_eq_zero`).
      rw [hCol, mem_filter] at hβ
      exact onLine_of_defect_eq_zero hxy hβ.2
  -- For every `β ∈ E`, the properties of the chosen codeword `p β` and of its set `S` (`wit_spec`).
  have hspec : ∀ β ∈ E, ∃ S : Finset ι, a ≤ S.card ∧
      (∀ i ∈ S, R.enc (p β) i = R.fold u₁ u₂ β i) ∧ R.Consistent' z v₁ v₂ r β (p β) ∧
      ¬ ∃ c₁ c₂ : κ → F, R.Matches z v₁ v₂ r c₁ c₂ ∧
          ∃ S' : Finset ι, S' ⊆ S ∧ S.card ≤ S'.card + s ∧ R.Agrees u₁ u₂ c₁ c₂ S' :=
    fun β hβ => R.wit_spec u₁ u₂ a s (hA (hEA β hβ))
  -- `φ_z(g₁) = b₁` and `φ_z(g₂) = b₂`: the tuples at `x` and at `y` are consistent, they are on
  -- the line, and `x ≠ y` (`evader_pair_eq`).
  have hgb : R.φ z g₁ = r.b₁ ∧ R.φ z g₂ = r.b₂ := by
    have hxE : x ∈ E := mem_insert_self _ _
    have hyE : y ∈ E := mem_insert_of_mem (mem_insert_self _ _)
    obtain ⟨-, -, -, hcx, -⟩ := hspec x hxE
    obtain ⟨-, -, -, hcy, -⟩ := hspec y hyE
    rw [hline x hxE] at hcx
    rw [hline y hyE] at hcy
    exact R.evader_pair_eq hxy hcx.1 hcy.1
  -- `#E = #Col + 2`: `y ∉ Col` and `x ∉ {y} ∪ Col`, since `Col ⊆ (A \ {x}) \ {y}`
  -- (`notMem_erase`), and inserting a new element adds one (`card_insert_of_notMem`).
  have hcardE : E.card = Col.card + 2 := by
    have hyC : y ∉ Col := fun h => by
      rw [hCol, mem_filter] at h
      exact (notMem_erase y _) h.1
    have hxC : x ∉ insert y Col := by
      rw [mem_insert, not_or]
      refine ⟨hxy, fun h => ?_⟩
      rw [hCol, mem_filter] at h
      exact (notMem_erase x _) (mem_of_mem_erase h.1)
    rw [hE, card_insert_of_notMem hxC, card_insert_of_notMem hyC]
  -- `#E ≤ N`. We distinguish the two cases of the paper: `⟨c_X, v_X⟩ = h` for the pair
  -- `(g₁, g₂)` of the line, or not.
  have hEN : E.card ≤ boundNat (Fintype.card ι) a s := by
    rcases eq_or_ne (R.pairPoly g₁ g₂ v₁ v₂) r.h with hh | hh
    · -- First case: the pair `(g₁, g₂)` matches the reply.
      have hmatch : R.Matches z v₁ v₂ r g₁ g₂ := ⟨hgb.1, hgb.2, hh⟩
      -- Then `E ⊆ A_θ^pret` (`lineSet`). Let `β ∈ E`, with its set `S`.
      have hsub : E ⊆ R.lineSet u₁ u₂ a s g₁ g₂ := by
        intro β hβ
        obtain ⟨S, hS, hagree, -, hno⟩ := hspec β hβ
        rw [lineSet, mem_filter]
        refine ⟨mem_univ _, S, hS, ?_, fun hex => ?_⟩
        · -- `θ(β) = p β` agrees with `u_β` on `S`.
          rw [← hline β hβ]
          exact hagree
        · -- `(u₁, u₂)` does not agree with `(g₁, g₂)` on a large subset `S'` of `S`: this pair
          -- matches the reply, and `β` is a DEEP-MCA-bad challenge (`hno`).
          obtain ⟨S', hS'⟩ := hex
          exact hno ⟨g₁, g₂, hmatch, S', hS'⟩
      -- By Lemma 3.7, `#E ≤ 1 + (n - a)/(s + 1) ≤ N`.
      exact ((card_le_card hsub).trans (R.few_pretenders_on_line u₁ u₂ a s g₁ g₂)).trans
        (succ_div_le_boundNat _ _ _)
    · -- Second case: `⟨c_X, v_X⟩ ≠ h`. Every `β ∈ E` is a root of `⟨c_X, v_X⟩ - h`: its value at
      -- `β` is `⟨θ(β), v_β⟩ - h(β)` (`eval_sub`, `eval_pairPoly_proof`), which is `0` since
      -- `θ(β) = p β` and `(β, p β)` is consistent (`hc.2`).
      have hroot : ∀ β ∈ E, (R.pairPoly g₁ g₂ v₁ v₂ - r.h).eval β = 0 := by
        intro β hβ
        obtain ⟨-, -, -, hc, -⟩ := hspec β hβ
        rw [eval_sub, R.eval_pairPoly_proof, ← hline β hβ, hc.2, sub_self]
      -- This polynomial is nonzero and has degree at most `2`, so `#E ≤ 2 ≤ N`.
      exact (card_le_two_of_roots (sub_ne_zero.mpr hh)
        (R.natDegree_pairPoly_sub_le g₁ g₂ v₁ v₂ r) E hroot).trans (two_le_boundNat _ _ _)
  -- So `#Col + 2 = #E ≤ N`.
  omega

/-- **Lemma 3.11.** Let `A` be a set of DEEP-MCA-bad challenges of one constraint, all of whose
elements belong to a set `E`. Then `|A| (|A| - 1) (|A| - N) ≤ |T_z|`, where `T_z` is taken over
the tuples whose element belongs to `E`. -/
-- (The first inequality of the lemma is the case `E = F`, with `A = A_z`, the set of all the
-- DEEP-MCA-bad challenges of a constraint that attains `|A_z|`. The second one is the case of `E`
-- the set of the elements that are MCA-bad with respect to `C^{≡2}`, with `A = A_z^MCA`. The
-- subtractions are those of `ℕ`: for `|A| ≤ N` the left-hand side is `0`.)
theorem third_moment_bound (E : Finset F) (z : Z) (v₁ v₂ : κ → F) (r : R.Reply)
    (A : Finset F) (hA : A ⊆ R.badChallenges u₁ u₂ a s z v₁ v₂ r) (hAE : A ⊆ E) :
    A.card * (A.card - 1) * (A.card - boundNat (Fintype.card ι) a s) ≤
      (R.vanishTriples (R.closePts u₁ u₂ a E) z).card := by
  -- The count of the triples with `U ≠ 0` (`card_goodTriples`), with Lemma 3.8
  -- (`card_collinear_le`) as its hypothesis.
  have hcount := R.card_goodTriples A (R.wit u₁ u₂ a s z v₁ v₂ r) (boundNat (Fintype.card ι) a s)
    (fun x hx y hy hxy => R.card_collinear_le u₁ u₂ a s hA hx hy hxy)
  -- These triples inject into `T_z` (`card_goodTriples_le`). Two things are to be checked.
  refine hcount.trans (R.card_goodTriples_le _ z r.b₁ r.b₂ A _ ?_ ?_)
  · -- The tuple `(α, c_α)` is in `closePts E`: `α ∈ E`, and `c_α` agrees with `u_α` on its set
    -- `S`, of size at least `a`, so on at least `a` positions.
    intro α hα
    obtain ⟨S, hS, hagree, -, -⟩ := R.wit_spec u₁ u₂ a s (hA hα)
    rw [closePts, mem_filter]
    refine ⟨mem_univ _, hAE hα, hS.trans (card_le_card fun i hi => ?_)⟩
    rw [mem_filter]
    exact ⟨mem_univ _, hagree i hi⟩
  · -- `φ_z(c_α) = b_α`: the first condition of consistency.
    intro α hα
    obtain ⟨S, -, -, hc, -⟩ := R.wit_spec u₁ u₂ a s (hA hα)
    exact hc.1

/-- **The count of the proof of Theorem 3.4**, for a set `E` of elements. Let `C` be list
decodable with list size `L` at agreement `a`, and let every nonzero `v ∈ F^ℓ` have `φ_z(v) = 0`
for at most `M` of the `z ∈ Z`. Let `K` be the number of `z ∈ Z` for which some constraint with
first entry `z` has at least `t` DEEP-MCA-bad challenges in `E`. Then
`t (t - 1) (t - N) K ≤ (|E| L)³ M`. -/
theorem count_gen (E : Finset F) (L M t : ℕ) (hL : R.ListDecodable' a L)
    (hM : ∀ v : κ → F, v ≠ 0 → (univ.filter fun z : Z => R.φ z v = 0).card ≤ M) :
    t * (t - 1) * (t - boundNat (Fintype.card ι) a s) *
        (univ.filter fun z : Z => ∃ (v₁ v₂ : κ → F) (r : R.Reply),
          t ≤ ((R.badChallenges u₁ u₂ a s z v₁ v₂ r).filter fun α => α ∈ E).card).card ≤
      (E.card * L) ^ 3 * M := by
  -- Abbreviations: `N`, the set of tuples `Pts` (the paper's `P`, or `P^MCA`), and `Zt` (the
  -- `z` counted in the statement; the paper's `Z_t`).
  set N := boundNat (Fintype.card ι) a s with hN
  set Pts := R.closePts u₁ u₂ a E with hPts
  set Zt := (univ : Finset Z).filter fun z => ∃ (v₁ v₂ : κ → F) (r : R.Reply),
    t ≤ ((R.badChallenges u₁ u₂ a s z v₁ v₂ r).filter fun α => α ∈ E).card with hZt
  -- For `z ∈ Zt`: `f(t) ≤ |T_z|`, where `f(h) = h (h - 1) (h - N)`.
  have hz : ∀ z ∈ Zt, t * (t - 1) * (t - N) ≤ (R.vanishTriples Pts z).card := by
    intro z hz
    -- The entries `v₁, v₂, r` of a constraint with at least `t` DEEP-MCA-bad challenges in `E`
    -- (`hcard`).
    rw [hZt, mem_filter] at hz
    obtain ⟨-, v₁, v₂, r, hcard⟩ := hz
    -- `f(t) ≤ f(|A|)` (`cubic_mono`) `≤ |T_z|` (Lemma 3.11), for the set `A` of these challenges:
    -- it consists of DEEP-MCA-bad challenges (`filter_subset`) that belong to `E`.
    calc t * (t - 1) * (t - N) ≤ _ := cubic_mono hcard
      _ ≤ (R.vanishTriples Pts z).card :=
          R.third_moment_bound u₁ u₂ a s E z v₁ v₂ r _ (filter_subset _ _)
            (fun α hα => (mem_filter.mp hα).2)
  -- Sum over `Zt` and bound the total by the double count.
  calc t * (t - 1) * (t - N) * Zt.card = ∑ z ∈ Zt, t * (t - 1) * (t - N) := by
        rw [sum_const, smul_eq_mul]; ring
    _ ≤ ∑ z ∈ Zt, (R.vanishTriples Pts z).card := sum_le_sum hz
    -- sum over all `z ∈ Z` instead of `Zt`
    _ ≤ ∑ z : Z, (R.vanishTriples Pts z).card := sum_le_sum_of_subset (filter_subset _ _)
    -- the double count (`sum_card_vanishTriples`)
    _ ≤ (R.triples Pts).card * M := R.sum_card_vanishTriples Pts M hM
    -- `#triples ≤ |Pts|³ ≤ (|E| L)³` (`card_triples_le`, `card_closePts`)
    _ ≤ (E.card * L) ^ 3 * M :=
        Nat.mul_le_mul_right _ ((R.card_triples_le Pts).trans
          (Nat.pow_le_pow_left (R.card_closePts u₁ u₂ a E L hL) 3))

end Counting

/-! ### Lemma 3.12: the DEEP-MCA-bad challenges that are not MCA-bad with respect to `C^{≡2}` -/

section Lemma312

-- The two words, the agreement threshold and the agreement loss.
variable (u₁ u₂ : ι → A) (a s : ℕ)

/-- **The second paragraph of the proof of Lemma 3.12** (the second and the third cases of the
proof of Lemma 3.8): for a pair of codewords `(c₁, c₂)` that does not match the reply, that is,
that does not belong to the constrained code, `(α, c_α)` is consistent for at most two `α ∈ F`. -/
theorem card_consistent_fold_le (z : Z) (v₁ v₂ : κ → F) (r : R.Reply)
    (c₁ c₂ : κ → F) (hno : ¬ R.Matches z v₁ v₂ r c₁ c₂) :
    (univ.filter fun α : F => R.Consistent' z v₁ v₂ r α (R.fold c₁ c₂ α)).card ≤ 2 := by
  -- The two cases of the paper: `⟨c_X, v_X⟩ = h` or not.
  rcases eq_or_ne (R.pairPoly c₁ c₂ v₁ v₂) r.h with hh | hh
  · -- If `⟨c_X, v_X⟩ = h`, then `φ_z(c₁) ≠ b₁` or `φ_z(c₂) ≠ b₂`, as the pair does not match. We
    -- show that at most one `α` is counted (`card_le_one : #U ≤ 1 ↔ ∀ x y ∈ U, x = y`).
    refine le_trans (card_le_one.mpr fun x hx y hy => ?_) one_le_two
    -- Two distinct counted elements `x ≠ y` would give `φ_z(c₁) = b₁` and `φ_z(c₂) = b₂`
    -- (`evader_pair_eq`), and the pair would match the reply.
    by_contra hxy
    rw [mem_filter] at hx hy
    obtain ⟨h₁, h₂⟩ := R.evader_pair_eq hxy hx.2.1 hy.2.1
    exact hno ⟨h₁, h₂, hh⟩
  · -- If `⟨c_X, v_X⟩ ≠ h`, every counted `α` is a root of the polynomial `⟨c_X, v_X⟩ - h`, which
    -- is nonzero and has degree at most `2` (`card_le_two_of_roots`): its value at `α` is
    -- `⟨c_α, v_α⟩ - h(α)`, which is `0` by the second condition of consistency (`hα.2.2`).
    refine card_le_two_of_roots (sub_ne_zero.mpr hh)
      (R.natDegree_pairPoly_sub_le c₁ c₂ v₁ v₂ r) _ fun α hα => ?_
    rw [mem_filter] at hα
    rw [eval_sub, R.eval_pairPoly_proof, hα.2.2, sub_self]

/-- **Lemma 3.12, for the forms.** If two codewords that agree on at least `a - s` positions are
equal (`hΔ`), and `C^{≡2}` is list decodable with list size `L₂` at agreement `a - s` (`hL₂`),
then at most `2 L₂` DEEP-MCA-bad challenges of a constraint are not MCA-bad with respect to
`C^{≡2}`. `card_deepBad_not_mcaBad_le_proof` is the lemma as the paper states it. -/
theorem card_bad_not_mcaBad_le (L₂ : ℕ) (hΔ : R.AgreementDetermines (a - s))
    (hL₂ : R.ListDecodable₂' (a - s) L₂) (z : Z) (v₁ v₂ : κ → F) (r : R.Reply) :
    ((R.badChallenges u₁ u₂ a s z v₁ v₂ r).filter fun α =>
        ¬ R.MCABad' u₁ u₂ a s α).card ≤ 2 * L₂ := by
  -- `W`: the pairs of codewords with which `(u₁, u₂)` agrees on at least `a - s` positions.
  -- There are at most `L₂` of them (`hL₂` for the words `u₁, u₂`).
  set W : Finset ((κ → F) × (κ → F)) := univ.filter fun c =>
    a - s ≤ (univ.filter fun i => R.enc c.1 i = u₁ i ∧ R.enc c.2 i = u₂ i).card with hW
  have hWcard : W.card ≤ L₂ := hL₂ u₁ u₂
  -- `W'`: the pairs of `W` that do not match the reply. Also at most `L₂` (`card_filter_le`).
  set W' := W.filter fun w => ¬ R.Matches z v₁ v₂ r w.1 w.2 with hW'
  have hW'card : W'.card ≤ L₂ := (card_filter_le _ _).trans hWcard
  -- Every DEEP-MCA-bad challenge `α` that is not MCA-bad has `(α, c_α)` consistent for some pair
  -- `(c₁, c₂) ∈ W'`. That is, the set to bound lies in the union, over the pairs `w ∈ W'`, of
  -- the sets `{α | (α, w_α) is consistent}`.
  have hcover : ((R.badChallenges u₁ u₂ a s z v₁ v₂ r).filter fun α =>
      ¬ R.MCABad' u₁ u₂ a s α) ⊆ W'.biUnion fun w =>
        univ.filter fun α : F => R.Consistent' z v₁ v₂ r α (R.fold w.1 w.2 α) := by
    -- Let `α` be a DEEP-MCA-bad challenge (`hbad`) that is not MCA-bad (`hmca`), and let `c` be a
    -- consistent `α`-pretender, with its set `S`.
    intro α hα
    rw [mem_filter] at hα
    obtain ⟨hbad, hmca⟩ := hα
    obtain ⟨c, S, hS, hagree, hcons, hno⟩ := (mem_filter.mp hbad).2
    -- `α` satisfies the MCA property (`not_not : ¬¬P ↔ P`), and `c` agrees with `u_α` on `S`.
    -- So `(u₁, u₂)` agrees with a pair of codewords `(c₁, c₂)` on a set `S' ⊆ S` with
    -- `|S| ≤ |S'| + s`.
    have hsat : R.SatisfiesMCA u₁ u₂ a s α := not_not.mp hmca
    obtain ⟨S', hS'S, hcard, c₁, c₂, hag⟩ := hsat S hS ⟨c, hagree⟩
    -- `(c₁, c₂) ∈ W`: `(u₁, u₂)` agrees with it on `S'`, and `|S'| ≥ |S| - s ≥ a - s`.
    have hw : (c₁, c₂) ∈ W := by
      rw [hW, mem_filter]
      refine ⟨mem_univ _, le_trans (by omega) (card_le_card (s := S') fun i hi => ?_)⟩
      rw [mem_filter]
      exact ⟨mem_univ _, (hag i hi).1.symm, (hag i hi).2.symm⟩
    -- `(c₁, c₂)` does not match the reply, since `α` is a DEEP-MCA-bad challenge (`hno`).
    have hnm : ¬ R.Matches z v₁ v₂ r c₁ c₂ := fun hm => hno ⟨c₁, c₂, hm, S', hS'S, hcard, hag⟩
    -- `c = c_α`: the two codewords agree on `S'`, which has at least `a - s` elements, and such
    -- codewords are equal (`hΔ`). Indeed, at `i ∈ S'` both are equal to `u_α(i)`: `c` because
    -- `S' ⊆ S` (`hagree`), and `c_α` because the encoding map is linear and `u₁, u₂` agree with
    -- `c₁, c₂` at `i` (`hag`).
    have hc : c = R.fold c₁ c₂ α := by
      apply hΔ
      refine le_trans (by omega) (card_le_card (s := S') fun i hi => ?_)
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rw [hagree i (hS'S hi)]
      simp only [fold, map_add, map_smul, Pi.add_apply, Pi.smul_apply]
      rw [(hag i hi).1, (hag i hi).2]
    -- Hence `(α, c_α)` is consistent, and `α` is in the set of the pair `(c₁, c₂) ∈ W'`.
    rw [hc] at hcons
    rw [mem_biUnion]
    refine ⟨(c₁, c₂), ?_, ?_⟩
    · rw [hW', mem_filter]
      exact ⟨hw, hnm⟩
    · rw [mem_filter]
      exact ⟨mem_univ _, hcons⟩
  -- Each of these sets has at most two elements (`card_consistent_fold_le`), and there are at
  -- most `L₂` of them. (`card_biUnion_le`: a union has at most as many elements as the sum of
  -- the sizes of its sets.)
  calc ((R.badChallenges u₁ u₂ a s z v₁ v₂ r).filter fun α => ¬ R.MCABad' u₁ u₂ a s α).card
      ≤ (W'.biUnion fun w =>
          univ.filter fun α : F => R.Consistent' z v₁ v₂ r α (R.fold w.1 w.2 α)).card :=
        card_le_card hcover
    _ ≤ ∑ w ∈ W', (univ.filter fun α : F =>
          R.Consistent' z v₁ v₂ r α (R.fold w.1 w.2 α)).card := card_biUnion_le
    _ ≤ ∑ w ∈ W', 2 := by
        refine sum_le_sum fun w hw => ?_
        rw [hW', mem_filter] at hw
        exact R.card_consistent_fold_le z v₁ v₂ r w.1 w.2 hw.2
    _ = W'.card * 2 := by rw [sum_const, smul_eq_mul]
    _ ≤ 2 * L₂ := by omega

end Lemma312

/-! ### The numbers `|A_z|` and `|A_z^MCA|` -/

section Maxima

-- The two words, the agreement threshold and the agreement loss.
variable (u₁ u₂ : ι → A) (a s : ℕ)

-- There is at least one pair of linear constraint weights and a reply: the weights `(0, 0)` with
-- the reply `(0, 0, 0)`. (The suprema `maxBad` and `maxBadMCA` are taken over these pairs: with
-- `z`, they are the constraints whose first entry is `z`.)
theorem nonempty_claims : Nonempty (((κ → F) × (κ → F)) × R.Reply) :=
  ⟨((0, 0), R.replyZero 0 0)⟩

/-- `t ≤ |A_z|` exactly when some constraint with first entry `z`, given by its other entries
`v₁, v₂` and `r`, has at least `t` DEEP-MCA-bad challenges. -/
theorem le_maxBad_iff (z : Z) (t : ℕ) :
    t ≤ R.maxBad u₁ u₂ a s z ↔
      ∃ (v₁ v₂ : κ → F) (r : R.Reply),
        t ≤ (R.badChallenges u₁ u₂ a s z v₁ v₂ r).card := by
  -- `maxBad` is a supremum of sizes of subsets of `F` over the pairs `p = ((v₁, v₂), r)`, so
  -- `t ≤ maxBad z` exactly when `t ≤ |f p|` for some `p` (`le_iSup_card_iff`).
  have hne := R.nonempty_claims
  refine (le_iSup_card_iff (fun p : ((κ → F) × (κ → F)) × R.Reply =>
    R.badChallenges u₁ u₂ a s z p.1.1 p.1.2 p.2) t).trans ?_
  -- It remains to pass from a pair `p` to its three components `v₁, v₂, r` and back.
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.1.1, p.1.2, p.2, hp⟩
  · rintro ⟨v₁, v₂, r, h⟩
    exact ⟨((v₁, v₂), r), h⟩

/-- `t ≤ |A_z^MCA|` exactly when some constraint with first entry `z` has at least `t`
DEEP-MCA-bad challenges that are MCA-bad with respect to `C^{≡2}`. -/
theorem le_maxBadMCA_iff (z : Z) (t : ℕ) :
    t ≤ R.maxBadMCA u₁ u₂ a s z ↔
      ∃ (v₁ v₂ : κ → F) (r : R.Reply),
        t ≤ (R.badMCAChallenges u₁ u₂ a s z v₁ v₂ r).card := by
  -- As in `le_maxBad_iff`.
  have hne := R.nonempty_claims
  refine (le_iSup_card_iff (fun p : ((κ → F) × (κ → F)) × R.Reply =>
    R.badMCAChallenges u₁ u₂ a s z p.1.1 p.1.2 p.2) t).trans ?_
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p.1.1, p.1.2, p.2, hp⟩
  · rintro ⟨v₁, v₂, r, h⟩
    exact ⟨((v₁, v₂), r), h⟩

-- Every constraint with first entry `z` has at most `|A_z|` DEEP-MCA-bad challenges.
theorem card_badChallenges_le_maxBad (z : Z) (v₁ v₂ : κ → F) (r : R.Reply) :
    (R.badChallenges u₁ u₂ a s z v₁ v₂ r).card ≤ R.maxBad u₁ u₂ a s z :=
  (R.le_maxBad_iff u₁ u₂ a s z _).mpr ⟨v₁, v₂, r, le_rfl⟩

-- Every constraint with first entry `z` has at most `|A_z^MCA|` DEEP-MCA-bad challenges that are
-- MCA-bad with respect to `C^{≡2}`.
theorem card_badMCAChallenges_le_maxBadMCA (z : Z) (v₁ v₂ : κ → F) (r : R.Reply) :
    (R.badMCAChallenges u₁ u₂ a s z v₁ v₂ r).card ≤ R.maxBadMCA u₁ u₂ a s z :=
  (R.le_maxBadMCA_iff u₁ u₂ a s z _).mpr ⟨v₁, v₂, r, le_rfl⟩

-- `|A_z^MCA| ≤ |A_z|`: the first number counts some of the DEEP-MCA-bad challenges of a
-- constraint.
theorem maxBadMCA_le_maxBad (z : Z) : R.maxBadMCA u₁ u₂ a s z ≤ R.maxBad u₁ u₂ a s z := by
  -- The entries of a constraint that attains `|A_z^MCA|` (`le_maxBadMCA_iff` with
  -- `t = |A_z^MCA|`).
  obtain ⟨v₁, v₂, r, h⟩ := (R.le_maxBadMCA_iff u₁ u₂ a s z _).mp le_rfl
  -- `|A_z^MCA| ≤ #(bad and MCA-bad) ≤ #(bad) ≤ |A_z|` (`filter_subset`: a filter is a subset).
  exact h.trans ((card_le_card (filter_subset _ _)).trans
    (R.card_badChallenges_le_maxBad u₁ u₂ a s z v₁ v₂ r))

/-- **The last step of the proof of Theorem 3.4:** `|A_z| ≤ |A_z^MCA| + 2 L₂`, under the two
hypotheses of Lemma 3.12. -/
theorem maxBad_le (L₂ : ℕ) (hΔ : R.AgreementDetermines (a - s))
    (hL₂ : R.ListDecodable₂' (a - s) L₂) (z : Z) :
    R.maxBad u₁ u₂ a s z ≤ R.maxBadMCA u₁ u₂ a s z + 2 * L₂ := by
  -- The entries of a constraint whose set of DEEP-MCA-bad challenges has `|A_z|` elements, or
  -- more (`le_maxBad_iff` with `t = |A_z|`).
  obtain ⟨v₁, v₂, r, h⟩ := (R.le_maxBad_iff u₁ u₂ a s z _).mp le_rfl
  -- This set splits into the challenges that are MCA-bad and the others
  -- (`card_filter_add_card_filter_not`).
  have hsplit := card_filter_add_card_filter_not (s := R.badChallenges u₁ u₂ a s z v₁ v₂ r)
    (fun α => R.MCABad' u₁ u₂ a s α)
  -- At most `|A_z^MCA|` of them are MCA-bad, by the definition of `|A_z^MCA|`, ...
  have h1 := R.card_badMCAChallenges_le_maxBadMCA u₁ u₂ a s z v₁ v₂ r
  rw [badMCAChallenges] at h1
  -- ... and at most `2 L₂` of them are not MCA-bad, by Lemma 3.12.
  have h2 := R.card_bad_not_mcaBad_le u₁ u₂ a s L₂ hΔ hL₂ z v₁ v₂ r
  omega

-- Hence, if `|A_z| ≥ t + 2 L₂` then `|A_z^MCA| ≥ t`: the first event is contained in the second.
theorem filter_maxBad_subset (L₂ t : ℕ) (hΔ : R.AgreementDetermines (a - s))
    (hL₂ : R.ListDecodable₂' (a - s) L₂) :
    (univ.filter fun z : Z => t + 2 * L₂ ≤ R.maxBad u₁ u₂ a s z) ⊆
      univ.filter fun z : Z => t ≤ R.maxBadMCA u₁ u₂ a s z := by
  intro z hz
  rw [mem_filter] at hz ⊢
  have := R.maxBad_le u₁ u₂ a s L₂ hΔ hL₂ z
  exact ⟨hz.1, by omega⟩

-- The folding challenges of Theorem 1.2 are at most `|A_z^MCA|`, for all `b₁, b₂`: if some
-- `b₁, b₂` have `|A_{z, b₁, b₂}| > t + 1`, then `|A_z^MCA| ≥ t + 2`.
theorem filter_pret_subset (t : ℕ) :
    (univ.filter fun z : Z => ∃ b₁ b₂ : Fin R.m → F,
        t + 1 < (R.pretChallenges' u₁ u₂ a s z b₁ b₂).card) ⊆
      univ.filter fun z : Z => t + 2 ≤ R.maxBadMCA u₁ u₂ a s z := by
  intro z hz
  rw [mem_filter] at hz ⊢
  obtain ⟨-, b₁, b₂, hcard⟩ := hz
  -- `|A_{z, b₁, b₂}| ≤ #(DEEP-MCA-bad and MCA-bad, for the constraint (z, 0, 0, b₁, b₂, 0))`
  -- (`pretChallenges'_subset`) `≤ |A_z^MCA|`.
  have h1 := card_le_card (R.pretChallenges'_subset u₁ u₂ a s z b₁ b₂)
  have h2 := R.card_badMCAChallenges_le_maxBadMCA u₁ u₂ a s z 0 0 (R.replyZero b₁ b₂)
  exact ⟨mem_univ _, by omega⟩

end Maxima

/-! ### Theorem 3.4 for the forms, with the integer agreement threshold `a` -/

section Main

-- The two words, the agreement threshold and the agreement loss.
variable (u₁ u₂ : ι → A) (a s : ℕ)

/-! #### The counting forms -/

/-- **Theorem 3.4, first part, counting form:**
`t (t - 1) (t - N) · #{z ∈ Z | |A_z| ≥ t} ≤ (|F| L)³ M`, where `M` bounds, for every nonzero `v`,
the number of the `z` with `φ_z(v) = 0`. The subtractions are those of `ℕ`, so for `t ≤ N` the
left-hand side is `0`. -/
theorem main_thm_count (L M t : ℕ) (hL : R.ListDecodable' a L)
    (hM : ∀ v : κ → F, v ≠ 0 → (univ.filter fun z : Z => R.φ z v = 0).card ≤ M) :
    t * (t - 1) * (t - boundNat (Fintype.card ι) a s) *
        (univ.filter fun z : Z => t ≤ R.maxBad u₁ u₂ a s z).card ≤
      (Fintype.card F * L) ^ 3 * M := by
  -- The count of `count_gen` for `E = F`, the whole field, which has `|F|` elements
  -- (`card_univ`).
  have h := R.count_gen u₁ u₂ a s univ L M t hL hM
  rw [card_univ] at h
  -- A subset of `F` is not changed by keeping its elements that belong to `F`.
  have hE : ∀ S : Finset F, (S.filter fun α => α ∈ (univ : Finset F)) = S :=
    fun S => filter_true_of_mem fun α _ => mem_univ α
  -- So the `z` counted here are those counted in `count_gen`: `t ≤ |A_z|` exactly when some
  -- constraint with first entry `z` has at least `t` DEEP-MCA-bad challenges (`le_maxBad_iff`).
  have hset : (univ.filter fun z : Z => t ≤ R.maxBad u₁ u₂ a s z) =
      univ.filter fun z : Z => ∃ (v₁ v₂ : κ → F) (r : R.Reply),
        t ≤ ((R.badChallenges u₁ u₂ a s z v₁ v₂ r).filter fun α =>
          α ∈ (univ : Finset F)).card := by
    refine filter_congr fun z _ => ?_
    rw [R.le_maxBad_iff]
    simp only [hE]
  rw [hset]
  exact h

/-- **The count of the proof of the second part of Theorem 3.4:**
`t (t - 1) (t - N) · #{z ∈ Z | |A_z^MCA| ≥ t} ≤ (B L)³ M`, where `B` bounds the number of the
elements that are MCA-bad with respect to `C^{≡2}`, and `M` is as in `main_thm_count`. -/
theorem main_thm_mcaBad_count (B L M t : ℕ) (hL : R.ListDecodable' a L)
    (hB : (univ.filter fun α : F => R.MCABad' u₁ u₂ a s α).card ≤ B)
    (hM : ∀ v : κ → F, v ≠ 0 → (univ.filter fun z : Z => R.φ z v = 0).card ≤ M) :
    t * (t - 1) * (t - boundNat (Fintype.card ι) a s) *
        (univ.filter fun z : Z => t ≤ R.maxBadMCA u₁ u₂ a s z).card ≤
      (B * L) ^ 3 * M := by
  -- The count of `count_gen` for `E` the set of MCA-bad elements.
  have h := R.count_gen u₁ u₂ a s (univ.filter fun α : F => R.MCABad' u₁ u₂ a s α) L M t hL hM
  -- Keeping the elements of a set that belong to `E` is keeping those that are MCA-bad.
  have hE : ∀ S : Finset F, (S.filter fun α =>
      α ∈ univ.filter fun α : F => R.MCABad' u₁ u₂ a s α) =
      S.filter fun α => R.MCABad' u₁ u₂ a s α := by
    intro S
    refine filter_congr fun α _ => ?_
    rw [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
  -- So the `z` counted here are those counted in `count_gen` (`le_maxBadMCA_iff`).
  have hset : (univ.filter fun z : Z => t ≤ R.maxBadMCA u₁ u₂ a s z) =
      univ.filter fun z : Z => ∃ (v₁ v₂ : κ → F) (r : R.Reply),
        t ≤ ((R.badChallenges u₁ u₂ a s z v₁ v₂ r).filter fun α =>
          α ∈ univ.filter fun α : F => R.MCABad' u₁ u₂ a s α).card := by
    refine filter_congr fun z _ => ?_
    rw [R.le_maxBadMCA_iff]
    simp only [hE, badMCAChallenges]
  rw [hset]
  -- `(|E| L)³ M ≤ (B L)³ M`, since `|E| ≤ B`.
  exact h.trans (Nat.mul_le_mul_right M
    (Nat.pow_le_pow_left (Nat.mul_le_mul_right L hB) 3))

/-! #### From a count to a probability -/

/-- Let `ε` be an error bound of the zero evader, and let `1 ≤ N < t`. Assume that a number `K` of
elements `z ∈ Z` satisfies `t (t - 1) (t - N) K ≤ G M` whenever every nonzero `v ∈ F^ℓ` has
`φ_z(v) = 0` for at most `M` of the `z`. Then `K / |Z| ≤ G ε / (t (t - 1) (t - N))`. -/
-- (The last step of the proof of Theorem 3.4. `K / |Z|` is the probability of the event that has
-- `K` elements, and the denominator `t (t - 1) (t - N)` is computed in `ℝ`.)
theorem prob_of_count [Nonempty Z] {ε : ℝ} (hε : R.IsErrorBound ε) (G K N t : ℕ)
    (hN : 1 ≤ N) (ht : N + 1 ≤ t)
    (h : ∀ M : ℕ,
      (∀ v : κ → F, v ≠ 0 → (univ.filter fun z : Z => R.φ z v = 0).card ≤ M) →
        t * (t - 1) * (t - N) * K ≤ G * M) :
    (K : ℝ) / Fintype.card Z ≤
      (G : ℝ) * ε / ((t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - N)) := by
  -- `|Z| > 0`, since `Z` is nonempty.
  have hZ : (0 : ℝ) < Fintype.card Z := Nat.cast_pos.mpr Fintype.card_pos
  -- `M = ⌊ε |Z|⌋`: the natural number that the error bound gives. `M ≤ ε |Z|`, since
  -- `ε |Z| ≥ 0` (`Nat.floor_le`).
  set M := ⌊ε * Fintype.card Z⌋₊ with hM
  have hMle : (M : ℝ) ≤ ε * Fintype.card Z := Nat.floor_le (mul_nonneg hε.1 hZ.le)
  -- Every nonzero `v` has `φ_z(v) = 0` for at most `M` of the `z`: their number is at most
  -- `ε |Z|` by the error bound (`div_le_iff₀ : x / c ≤ y ↔ x ≤ y c` for `c > 0`), and a natural
  -- number that is at most `y` is at most `⌊y⌋` (`Nat.le_floor`).
  have hMb : ∀ v : κ → F, v ≠ 0 → (univ.filter fun z : Z => R.φ z v = 0).card ≤ M := by
    intro v hv
    have hv' := hε.2 v hv
    rw [div_le_iff₀ hZ] at hv'
    exact Nat.le_floor hv'
  -- The count for this `M`: `h0 : t (t - 1) (t - N) K ≤ G M` in `ℕ`.
  have h0 := h M hMb
  -- `t ≥ N + 1 ≥ 2`, so no subtraction in `t (t - 1) (t - N)` is truncated, and this number is
  -- positive in `ℝ` (`cubic_pos`), so that we can divide by it.
  have h1t : 1 ≤ t := by omega
  have hNt : N ≤ t := by omega
  have hD : (0 : ℝ) < (t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - N) := cubic_pos hN ht
  -- `h0` in `ℝ` (`Nat.cast_le`), with the casts moved inwards and the subtractions of `ℕ` replaced
  -- by subtractions in `ℝ` (`Nat.cast_sub`, valid as `1 ≤ t` and `N ≤ t`).
  have h' : (t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - N) * K ≤ (G : ℝ) * M := by
    have := (Nat.cast_le (α := ℝ)).mpr h0
    push_cast [Nat.cast_sub h1t, Nat.cast_sub hNt] at this
    exact this
  -- `div_le_div_iff₀ : x / y ≤ x' / y' ↔ x y' ≤ x' y` for `y, y' > 0`.
  rw [div_le_div_iff₀ hZ hD]
  -- Reorder (`ring`), apply `h'`, and use `M ≤ ε |Z|` (`gcongr`).
  calc (K : ℝ) * ((t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - N))
      = (t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - N) * K := by ring
    _ ≤ (G : ℝ) * M := h'
    _ ≤ (G : ℝ) * (ε * Fintype.card Z) := by gcongr
    _ = (G : ℝ) * ε * Fintype.card Z := by ring

/-! #### The forms with a probability -/

/-- **Theorem 3.4, first part, for the forms:** with the integer agreement threshold `a` and the
integer `N = boundNat n a s`, for every natural number `t ≥ N + 1` and `z` uniform in `Z`,
`Pr[|A_z| ≥ t] ≤ (|F| L)³ ε / (t (t - 1) (t - N))`. `main_thm_proof` is the theorem as the paper
states it. -/
theorem main_thm_int [Nonempty Z] (L t : ℕ) (ε : ℝ) (hL : R.ListDecodable' a L)
    (hε : R.IsErrorBound ε) (ht : boundNat (Fintype.card ι) a s + 1 ≤ t) :
    ((univ.filter fun z : Z => t ≤ R.maxBad u₁ u₂ a s z).card : ℝ) / Fintype.card Z ≤
      ((Fintype.card F : ℝ) * L) ^ 3 * ε /
        ((t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - ((boundNat (Fintype.card ι) a s : ℕ) : ℝ))) := by
  -- `prob_of_count` for the count of `main_thm_count`, with `G = (|F| L)³` and `N ≥ 2`.
  have h := R.prob_of_count hε ((Fintype.card F * L) ^ 3)
    (univ.filter fun z : Z => t ≤ R.maxBad u₁ u₂ a s z).card (boundNat (Fintype.card ι) a s) t
    (le_trans one_le_two (two_le_boundNat _ _ _)) ht
    (fun M hM => R.main_thm_count u₁ u₂ a s L M t hL hM)
  -- Write `↑((|F| L)³)` as `(↑|F| ↑L)³` (`push_cast`).
  push_cast at h
  exact h

/-- **The bound of the proof of the second part of Theorem 3.4, for the forms:** if `C` has MCA
error `ε_MCA` (`hMCA`), then for every natural number `t ≥ N + 1` and `z` uniform in `Z`,
`Pr[|A_z^MCA| ≥ t] ≤ (ε_MCA |F| L)³ ε / (t (t - 1) (t - N))`. -/
theorem main_thm_mcaBad_int [Nonempty Z] (L t : ℕ) (ε εM : ℝ) (hL : R.ListDecodable' a L)
    (hMCA : R.MCAError' a s εM) (hε : R.IsErrorBound ε)
    (ht : boundNat (Fintype.card ι) a s + 1 ≤ t) :
    ((univ.filter fun z : Z => t ≤ R.maxBadMCA u₁ u₂ a s z).card : ℝ) / Fintype.card Z ≤
      (εM * Fintype.card F * L) ^ 3 * ε /
        ((t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - ((boundNat (Fintype.card ι) a s : ℕ) : ℝ))) := by
  -- `B`: the number of MCA-bad elements of `u₁, u₂`. By the MCA error, `B ≤ ε_MCA |F|`.
  set B := (univ.filter fun α : F => R.MCABad' u₁ u₂ a s α).card with hB
  have hBle : (B : ℝ) ≤ εM * Fintype.card F := by
    rw [hB]
    exact hMCA u₁ u₂
  -- `N ≥ 1`.
  have hN1 : 1 ≤ boundNat (Fintype.card ι) a s := le_trans one_le_two (two_le_boundNat _ _ _)
  -- `prob_of_count` for the count of `main_thm_mcaBad_count`, with `G = (B L)³`.
  have h := R.prob_of_count hε ((B * L) ^ 3)
    (univ.filter fun z : Z => t ≤ R.maxBadMCA u₁ u₂ a s z).card (boundNat (Fintype.card ι) a s) t
    hN1 ht (fun M hM => R.main_thm_mcaBad_count u₁ u₂ a s B L M t hL le_rfl hM)
  push_cast at h
  refine h.trans ?_
  -- It remains to compare the numerators: `(B L)³ ε ≤ (ε_MCA |F| L)³ ε`, since
  -- `0 ≤ B L ≤ ε_MCA |F| L` (`pow_le_pow_left₀`: `x ↦ x³` is monotone on nonnegative numbers) and
  -- `ε ≥ 0`.
  have hnum : ((B : ℝ) * L) ^ 3 * ε ≤ (εM * Fintype.card F * L) ^ 3 * ε := by
    have hb : (B : ℝ) * L ≤ εM * Fintype.card F * L :=
      mul_le_mul_of_nonneg_right hBle (Nat.cast_nonneg L)
    have h0 : (0 : ℝ) ≤ (B : ℝ) * L := by positivity
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 hb 3) hε.1
  -- Both sides are divided by the same positive number (`cubic_pos`).
  exact div_le_div_of_nonneg_right hnum (cubic_pos hN1 ht).le

/-- **Theorem 3.4, second part, for the forms:** under the hypotheses of `main_thm_mcaBad_int` and
the two hypotheses of Lemma 3.12,
`Pr[|A_z| ≥ t + 2 L₂] ≤ (ε_MCA |F| L)³ ε / (t (t - 1) (t - N))`. `main_thm_mca_proof` is the
theorem as the paper states it. -/
theorem main_thm_mca_int [Nonempty Z] (L L₂ t : ℕ) (ε εM : ℝ) (hL : R.ListDecodable' a L)
    (hMCA : R.MCAError' a s εM) (hΔ : R.AgreementDetermines (a - s))
    (hL₂ : R.ListDecodable₂' (a - s) L₂) (hε : R.IsErrorBound ε)
    (ht : boundNat (Fintype.card ι) a s + 1 ≤ t) :
    ((univ.filter fun z : Z => t + 2 * L₂ ≤ R.maxBad u₁ u₂ a s z).card : ℝ) /
        Fintype.card Z ≤
      (εM * Fintype.card F * L) ^ 3 * ε /
        ((t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - ((boundNat (Fintype.card ι) a s : ℕ) : ℝ))) :=
  -- The event `|A_z| ≥ t + 2 L₂` is contained in the event `|A_z^MCA| ≥ t`
  -- (`filter_maxBad_subset`), whose probability `main_thm_mcaBad_int` bounds.
  (prob_mono (R.filter_maxBad_subset u₁ u₂ a s L₂ t hΔ hL₂)).trans
    (R.main_thm_mcaBad_int u₁ u₂ a s L t ε εM hL hMCA hε ht)

end Main

/-! ### The definitions of the paper and the forms of this file -/

section Bridge

-- In this section `u₁ u₂` are the two words.
variable (u₁ u₂ : ι → A)

/-! #### Correlated Agreement, pretenders and MCA with respect to `C^{≡2}` -/

/-- Correlated Agreement with `C^{≡2}`, the set of all the pairs of codewords, is the form `CA'`:
the condition `(c₁, c₂) ∈ C^{≡2}` holds for every pair. -/
theorem ca_allPairs_iff (S : Finset ι) : R.CA u₁ u₂ R.allPairs S ↔ R.CA' u₁ u₂ S := by
  constructor
  · -- Drop the condition (`-`).
    rintro ⟨c₁, c₂, -, h⟩
    exact ⟨c₁, c₂, h⟩
  · -- Add it: every pair belongs to the whole set (`Set.mem_univ`).
    rintro ⟨c₁, c₂, h⟩
    exact ⟨c₁, c₂, Set.mem_univ _, h⟩

/-- The same up to `s` positions. -/
theorem caUpTo_allPairs_iff (s : ℕ) (S : Finset ι) :
    R.CAUpTo u₁ u₂ R.allPairs s S ↔ R.CAUpTo' u₁ u₂ s S := by
  -- Unfold the two definitions, and rewrite with `ca_allPairs_iff` under the quantifier.
  simp only [CAUpTo, CAUpTo', R.ca_allPairs_iff u₁ u₂]

/-- The pretenders with respect to `C^{≡2}` of Definition 3.1 are those of the form
`IsPretender'` with `a = ⌈(1 - δ) n⌉`. -/
theorem isPretender_allPairs_iff (δ : ℝ) (s : ℕ) (α : F) (c : κ → F) :
    R.IsPretender u₁ u₂ R.allPairs δ s α c ↔
      R.IsPretender' u₁ u₂ ⌈(1 - δ) * Fintype.card ι⌉₊ s α c := by
  -- `Nat.ceil_le : ⌈y⌉₊ ≤ k ↔ y ≤ k`: for the integer `|S|`, `(1 - δ) n ≤ |S|` says the same as
  -- `⌈(1 - δ) n⌉ ≤ |S|`.
  simp only [IsPretender, IsPretender', Nat.ceil_le, R.caUpTo_allPairs_iff u₁ u₂]

/-- The elements that are MCA-bad with respect to `C^{≡2}` (Definition 3.1) are those of the form
`MCABad'` with `a = ⌈(1 - δ) n⌉`. -/
theorem mcaBad_allPairs_iff (δ : ℝ) (s : ℕ) (α : F) :
    R.MCABad u₁ u₂ R.allPairs δ s α ↔ R.MCABad' u₁ u₂ ⌈(1 - δ) * Fintype.card ι⌉₊ s α := by
  -- Both sides say that there is an `α`-pretender: the left one by definition, the right one by
  -- `mcaBad'_iff_exists_pretender`.
  rw [R.mcaBad'_iff_exists_pretender u₁ u₂]
  simp only [MCABad, R.isPretender_allPairs_iff u₁ u₂]

/-- A `δ`-MCA error of `C` (Definition 3.1, with `D = C^{≡2}`) is an MCA error of the form
`MCAError'` with `a = ⌈(1 - δ) n⌉`. -/
theorem mcaError'_of_mcaError {δ εM : ℝ} {s : ℕ} (hMCA : R.MCAError R.allPairs δ s εM) :
    R.MCAError' ⌈(1 - δ) * Fintype.card ι⌉₊ s εM := by
  intro w₁ w₂
  -- The two sets of MCA-bad elements of `w₁, w₂` are equal (`filter_congr`: two filters with
  -- equivalent properties are equal).
  have hset : (univ.filter fun α : F => R.MCABad' w₁ w₂ ⌈(1 - δ) * Fintype.card ι⌉₊ s α) =
      univ.filter fun α : F => R.MCABad w₁ w₂ R.allPairs δ s α :=
    filter_congr fun α _ => (R.mcaBad_allPairs_iff w₁ w₂ δ s α).symm
  rw [hset]
  exact hMCA w₁ w₂

/-! #### Constraints and their entries -/

/-- A pair of codewords belongs to the constrained code of `ctt` exactly when it matches the
reply of `ctt`. The two statements unfold to the same three equations (`Iff.rfl`). -/
theorem mem_constrainedCode_iff (ctt : R.Constraint) (c₁ c₂ : κ → F) :
    (c₁, c₂) ∈ R.constrainedCode ctt ↔ R.Matches ctt.z ctt.v₁ ctt.v₂ (R.reply ctt) c₁ c₂ :=
  Iff.rfl

/-- Consistency with a constraint is the form `Consistent'` for its entries. -/
theorem consistent_iff (ctt : R.Constraint) (α : F) (c : κ → F) :
    R.Consistent ctt α c ↔ R.Consistent' ctt.z ctt.v₁ ctt.v₂ (R.reply ctt) α c :=
  Iff.rfl

/-- The DEEP-MCA-bad challenges of Definition 3.3 are those of the form `BadChallenge`, for the
entries of the constraint and `a = ⌈(1 - δ) n⌉`. -/
theorem deepMCABad_iff_badChallenge (δ : ℝ) (s : ℕ) (ctt : R.Constraint) (α : F) :
    R.DeepMCABad u₁ u₂ δ s ctt α ↔
      R.BadChallenge u₁ u₂ ⌈(1 - δ) * Fintype.card ι⌉₊ s ctt.z ctt.v₁ ctt.v₂ (R.reply ctt) α := by
  constructor
  · -- `→`: a consistent `α`-pretender `c`, with its set `S` (of size at least `(1 - δ) n`, on which
    -- `c` agrees with `u_α`, and over which there is no CA with the constrained code up to `s`
    -- positions: `hS`, `hagree`, `hCA`), such that `(α, c)` is consistent (`hcons`).
    rintro ⟨-, c, ⟨S, hS, hagree, hCA⟩, hcons⟩
    -- The same `c` and `S` work. It remains to see that no pair of the constrained code agrees
    -- with `(u₁, u₂)` on a large subset `S'` of `S`: this would be CA over `S` up to `s`
    -- positions.
    refine ⟨c, S, Nat.ceil_le.mpr hS, hagree, (R.consistent_iff ctt α c).mp hcons, ?_⟩
    rintro ⟨c₁, c₂, hm, S', hS'S, hcard, hag⟩
    exact hCA ⟨S', hS'S, hcard, c₁, c₂, (R.mem_constrainedCode_iff ctt c₁ c₂).mpr hm, hag⟩
  · -- `←`: a codeword `c` and a set `S` as in `BadChallenge`.
    rintro ⟨c, S, hS, hagree, hcons, hno⟩
    -- `c` is an `α`-pretender with respect to the constrained code (the same argument, backwards).
    have hpret : R.IsPretender u₁ u₂ (R.constrainedCode ctt) δ s α c := by
      refine ⟨S, Nat.ceil_le.mp hS, hagree, ?_⟩
      rintro ⟨S', hS'S, hcard, c₁, c₂, hm, hag⟩
      exact hno ⟨c₁, c₂, (R.mem_constrainedCode_iff ctt c₁ c₂).mp hm, S', hS'S, hcard, hag⟩
    -- So `α` is MCA-bad with respect to the constrained code, and `c` is a consistent
    -- `α`-pretender.
    exact ⟨⟨c, hpret⟩, c, hpret, (R.consistent_iff ctt α c).mpr hcons⟩

/-- The set `A_ctt` of the paper is the set `badChallenges` of the entries of `ctt`, with
`a = ⌈(1 - δ) n⌉`. -/
theorem deepBadChallenges_eq (δ : ℝ) (s : ℕ) (ctt : R.Constraint) :
    R.deepBadChallenges u₁ u₂ δ s ctt =
      R.badChallenges u₁ u₂ ⌈(1 - δ) * Fintype.card ι⌉₊ s ctt.z ctt.v₁ ctt.v₂ (R.reply ctt) := by
  rw [deepBadChallenges, badChallenges]
  exact filter_congr fun α _ => R.deepMCABad_iff_badChallenge u₁ u₂ δ s ctt α

-- For every `z` there is a constraint whose first entry is `z`: the constraint
-- `(z, 0, 0, 0, 0, 0)`. (The supremum `maxDeepBad` is taken over these constraints.)
theorem nonempty_constraints (z : Z) : Nonempty {ctt : R.Constraint // ctt.z = z} :=
  ⟨⟨R.constraintZero z 0 0, rfl⟩⟩

/-- **Proof of `le_maxDeepBad_iff`:** `t ≤ |A_z|` exactly when some constraint whose first entry
is `z` has at least `t` DEEP-MCA-bad challenges. -/
theorem le_maxDeepBad_iff_proof (δ : ℝ) (s : ℕ) (z : Z) (t : ℕ) :
    t ≤ R.maxDeepBad u₁ u₂ δ s z ↔
      ∃ ctt : R.Constraint, ctt.z = z ∧ t ≤ (R.deepBadChallenges u₁ u₂ δ s ctt).card := by
  -- `maxDeepBad` is a supremum of sizes of subsets of `F` over the constraints with first entry
  -- `z`, so `t ≤ maxDeepBad z` exactly when `t ≤ |A_ctt|` for one of them (`le_iSup_card_iff`).
  have hne := R.nonempty_constraints z
  refine (le_iSup_card_iff (fun ctt : {ctt : R.Constraint // ctt.z = z} =>
    R.deepBadChallenges u₁ u₂ δ s ctt.1) t).trans ?_
  -- It remains to pass from an element of the subtype to a constraint with `ctt.z = z`, and back.
  constructor
  · rintro ⟨ctt, h⟩
    exact ⟨ctt.1, ctt.2, h⟩
  · rintro ⟨ctt, hz, h⟩
    exact ⟨⟨ctt, hz⟩, h⟩

/-- `|A_z|` of the paper is the number `maxBad` of this file, with `a = ⌈(1 - δ) n⌉`. -/
theorem maxDeepBad_eq (δ : ℝ) (s : ℕ) (z : Z) :
    R.maxDeepBad u₁ u₂ δ s z = R.maxBad u₁ u₂ ⌈(1 - δ) * Fintype.card ι⌉₊ s z := by
  apply le_antisymm
  · -- A constraint `ctt` with first entry `z` that attains `|A_z|` (`le_maxDeepBad_iff_proof`
    -- with `t = |A_z|`). Its set is the set `badChallenges` of its entries, of size at most
    -- `maxBad`.
    obtain ⟨ctt, hz, h⟩ := (R.le_maxDeepBad_iff_proof u₁ u₂ δ s z _).mp le_rfl
    rw [R.deepBadChallenges_eq u₁ u₂ δ s ctt, hz] at h
    exact h.trans (R.card_badChallenges_le_maxBad u₁ u₂ _ s z _ _ _)
  · -- Entries `v₁, v₂, r` that attain `maxBad` (`le_maxBad_iff` with `t = maxBad`). The constraint
    -- with these entries has first entry `z`, and its set `A_ctt` is their set `badChallenges`.
    obtain ⟨v₁, v₂, r, h⟩ := (R.le_maxBad_iff u₁ u₂ _ s z _).mp le_rfl
    have h' := (R.le_maxDeepBad_iff_proof u₁ u₂ δ s z _).mpr
      ⟨R.constraintOf z v₁ v₂ r, rfl, le_rfl⟩
    rw [R.deepBadChallenges_eq u₁ u₂ δ s (R.constraintOf z v₁ v₂ r)] at h'
    exact h.trans h'

/-- The set `A_{z, b₁, b₂}` of Theorem 1.2 is the set `pretChallenges'` with
`a = ⌈(1 - δ) n⌉`. -/
theorem pretChallenges_eq (δ : ℝ) (s : ℕ) (z : Z) (b₁ b₂ : Fin R.m → F) :
    R.pretChallenges u₁ u₂ δ s z b₁ b₂ =
      R.pretChallenges' u₁ u₂ ⌈(1 - δ) * Fintype.card ι⌉₊ s z b₁ b₂ := by
  rw [pretChallenges, pretChallenges']
  refine filter_congr fun α _ => ?_
  rw [R.mcaBad_allPairs_iff u₁ u₂ δ s α]
  simp only [R.isPretender_allPairs_iff u₁ u₂]

/-! #### The hypotheses on the code -/

-- If the positions where two words differ lie in a set `T` with `|T| ≤ δ n + k`, and `δ ≥ 0`,
-- then the relative Hamming distance of the two words is at most `δ + k/n`.
theorem relDist_le_of_card_le {A : Type*} {w w' : ι → A} {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ)
    (T : Finset ι) (hT : ∀ i, w i ≠ w' i → i ∈ T)
    (h : (T.card : ℝ) ≤ δ * Fintype.card ι + k) :
    relDist w w' ≤ δ + k / Fintype.card ι := by
  -- The number of positions where the words differ is at most `|T|`.
  have hcard : ((univ.filter fun i => w i ≠ w' i).card : ℝ) ≤ T.card :=
    Nat.cast_le.mpr (card_le_card fun i hi => hT i (mem_filter.mp hi).2)
  rw [relDist]
  -- Two cases: `n = 0` or `n > 0`.
  rcases Nat.eq_zero_or_pos (Fintype.card ι) with h0 | hpos
  · -- If `n = 0`, both quotients are `0` (Lean sets `x / 0 = 0`), and `0 ≤ δ`.
    simp only [h0, Nat.cast_zero, div_zero, add_zero]
    exact hδ
  · -- If `n > 0`, multiply by `n` (`div_le_iff₀ : 0 < c → (x / c ≤ y ↔ x ≤ y * c)`).
    have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr hpos
    have hmul : (δ + (k : ℝ) / Fintype.card ι) * Fintype.card ι = δ * Fintype.card ι + k := by
      field_simp
    rw [div_le_iff₀ hn, hmul]
    linarith

-- Conversely: if the relative Hamming distance of two words is larger than `δ + k/n`, with
-- `δ ≥ 0`, then every set `T` that contains the positions where they differ has more than
-- `δ n + k` elements.
theorem lt_card_of_lt_relDist {A : Type*} {w w' : ι → A} {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ)
    (T : Finset ι) (hT : ∀ i, w i ≠ w' i → i ∈ T)
    (h : δ + k / Fintype.card ι < relDist w w') :
    δ * Fintype.card ι + k < T.card := by
  -- Otherwise `|T| ≤ δ n + k`, and the distance would be at most `δ + k/n`.
  by_contra hle
  exact absurd h (not_lt.mpr (relDist_le_of_card_le hδ k T hT (not_lt.mp hle)))

/-- "`C` is `(δ, L)`-list decodable" gives the form `ListDecodable'` with `a = ⌈(1 - δ) n⌉`. -/
theorem listDecodable'_of_listDecodable {δ : ℝ} (hδ : 0 ≤ δ) {L : ℕ}
    (hL : R.ListDecodable δ L) : R.ListDecodable' ⌈(1 - δ) * Fintype.card ι⌉₊ L := by
  intro w
  -- A codeword that agrees with `w` on at least `⌈(1 - δ) n⌉` positions is at relative distance
  -- at most `δ` from `w`, so the set to bound lies in the set of `hL w`.
  refine le_trans (card_le_card fun c hc => ?_) (hL w)
  rw [mem_filter] at hc ⊢
  refine ⟨mem_univ _, ?_⟩
  -- The positions split into those where `c(i) = w(i)` and the others.
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset ι))
    (fun i => R.enc c i = w i)
  rw [card_univ] at hsplit
  -- `(1 - δ) n ≤ #agree` (`Nat.ceil_le`), and `#agree + #differ = n` in `ℝ`.
  have hagree : (1 - δ) * Fintype.card ι ≤
      ((univ.filter fun i => R.enc c i = w i).card : ℝ) := Nat.ceil_le.mp hc.2
  have hsplit' : ((univ.filter fun i => R.enc c i = w i).card : ℝ) +
      ((univ.filter fun i => ¬ R.enc c i = w i).card : ℝ) = Fintype.card ι := by
    exact_mod_cast hsplit
  -- So `#differ = n - #agree ≤ δ n`, and the distance is at most `δ + 0/n`
  -- (`relDist_le_of_card_le` with `k = 0`).
  have h := relDist_le_of_card_le (w := R.enc c) (w' := w) hδ 0
    (univ.filter fun i => ¬ R.enc c i = w i) (fun i hi => mem_filter.mpr ⟨mem_univ i, hi⟩)
    (by rw [Nat.cast_zero, add_zero]; linarith)
  rw [Nat.cast_zero, zero_div, add_zero] at h
  exact h

/-- "`δ + s/n < Δ(C)`" gives the form `AgreementDetermines`: two codewords that agree on at least
`⌈(1 - δ) n⌉ - s` positions are equal. -/
theorem agreementDetermines_of_ltMinDist {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ)
    (hΔ : R.LtMinDist (δ + s / Fintype.card ι)) :
    R.AgreementDetermines (⌈(1 - δ) * Fintype.card ι⌉₊ - s) := by
  -- Two messages `c, c'` whose codewords agree on at least `⌈(1 - δ) n⌉ - s` positions (`hagree`).
  intro c c' hagree
  -- Assume that they are distinct (`hne`). Then their codewords are at relative distance larger
  -- than `δ + s/n`, so they differ on more than `δ n + s` positions (`lt_card_of_lt_relDist`).
  by_contra hne
  have hfar := lt_card_of_lt_relDist (w := R.enc c) (w' := R.enc c') hδ s
    (univ.filter fun i => ¬ R.enc c i = R.enc c' i)
    (fun i hi => mem_filter.mpr ⟨mem_univ i, hi⟩) (hΔ c c' hne)
  -- The positions split into those where the two codewords agree and the others.
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset ι))
    (fun i => R.enc c i = R.enc c' i)
  rw [card_univ] at hsplit
  have hsplit' : ((univ.filter fun i => R.enc c i = R.enc c' i).card : ℝ) +
      ((univ.filter fun i => ¬ R.enc c i = R.enc c' i).card : ℝ) = Fintype.card ι := by
    exact_mod_cast hsplit
  -- `(1 - δ) n ≤ ⌈(1 - δ) n⌉ ≤ #agree + s` (`tsub_le_iff_right : x - y ≤ z ↔ x ≤ z + y`, then
  -- `Nat.ceil_le`).
  have h1 : (1 - δ) * Fintype.card ι ≤
      (((univ.filter fun i => R.enc c i = R.enc c' i).card + s : ℕ) : ℝ) :=
    Nat.ceil_le.mp (tsub_le_iff_right.mp hagree)
  rw [Nat.cast_add] at h1
  -- So `#differ = n - #agree ≤ δ n + s`, which contradicts `hfar`.
  linarith

/-- "`C^{≡2}` is `(δ + s/n, L₂)`-list decodable" gives the form `ListDecodable₂'` at agreement
`⌈(1 - δ) n⌉ - s`. -/
theorem listDecodable₂'_of_listDecodable₂ {δ : ℝ} (hδ : 0 ≤ δ) (s L₂ : ℕ)
    (hL₂ : R.ListDecodable₂ (δ + s / Fintype.card ι) L₂) :
    R.ListDecodable₂' (⌈(1 - δ) * Fintype.card ι⌉₊ - s) L₂ := by
  intro w₁ w₂
  -- A pair of codewords that agrees with `(w₁, w₂)` on at least `⌈(1 - δ) n⌉ - s` positions is at
  -- relative distance at most `δ + s/n` from it, so the set to bound lies in the set of
  -- `hL₂ w₁ w₂`.
  refine le_trans (card_le_card fun c hc => ?_) (hL₂ w₁ w₂)
  rw [mem_filter] at hc ⊢
  refine ⟨mem_univ _, ?_⟩
  -- The positions split into those where the two pairs agree and the others.
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset ι))
    (fun i => R.enc c.1 i = w₁ i ∧ R.enc c.2 i = w₂ i)
  rw [card_univ] at hsplit
  have hsplit' : ((univ.filter fun i => R.enc c.1 i = w₁ i ∧ R.enc c.2 i = w₂ i).card : ℝ) +
      ((univ.filter fun i => ¬ (R.enc c.1 i = w₁ i ∧ R.enc c.2 i = w₂ i)).card : ℝ) =
        Fintype.card ι := by
    exact_mod_cast hsplit
  -- `(1 - δ) n ≤ ⌈(1 - δ) n⌉ ≤ #agree + s` (`tsub_le_iff_right`, then `Nat.ceil_le`).
  have h1 : (1 - δ) * Fintype.card ι ≤
      (((univ.filter fun i => R.enc c.1 i = w₁ i ∧ R.enc c.2 i = w₂ i).card + s : ℕ) : ℝ) :=
    Nat.ceil_le.mp (tsub_le_iff_right.mp hc.2)
  rw [Nat.cast_add] at h1
  -- So `#differ = n - #agree ≤ δ n + s`, and the distance is at most `δ + s/n`
  -- (`relDist_le_of_card_le`). Two pairs that differ at `i` do not agree in both entries there
  -- (`Prod.ext`: two pairs with equal entries are equal).
  exact relDist_le_of_card_le hδ s
    (univ.filter fun i => ¬ (R.enc c.1 i = w₁ i ∧ R.enc c.2 i = w₂ i))
    (fun i hi => mem_filter.mpr ⟨mem_univ i, fun hboth => hi (Prod.ext hboth.1 hboth.2)⟩)
    (by linarith)

-- An error of `δ`-MCA has `ε_MCA |F| ≥ 0`: it bounds a number of elements (those of the words
-- `u₁ = u₂ = 0`, say).
theorem mcaError_nonneg {a s : ℕ} {εM : ℝ} (hMCA : R.MCAError' a s εM) :
    0 ≤ εM * Fintype.card F :=
  le_trans (Nat.cast_nonneg _) (hMCA 0 0)

/-! #### The number `N` -/

-- `2 ≤ N`, for the `N` of the paper.
theorem two_le_boundN (n : ℕ) (δ : ℝ) (s : ℕ) : (2 : ℝ) ≤ boundN n δ s := le_max_left _ _

-- `1 + δ n/(s + 1) ≤ N`, for the `N` of the paper.
theorem one_add_le_boundN (n : ℕ) (δ : ℝ) (s : ℕ) :
    1 + δ * n / ((s : ℝ) + 1) ≤ boundN n δ s := le_max_right _ _

/-- With `a = ⌈(1 - δ) n⌉` and `δ ≥ 0`, the integer `n - a` is at most `δ n`. -/
theorem card_sub_ceil_le {δ : ℝ} (hδ : 0 ≤ δ) :
    ((Fintype.card ι - ⌈(1 - δ) * Fintype.card ι⌉₊ : ℕ) : ℝ) ≤ δ * Fintype.card ι := by
  -- If `a ≤ n`, because `a ≥ (1 - δ) n` (`Nat.le_ceil`); otherwise `n - a = 0` and `δ n ≥ 0`.
  rcases le_or_gt ⌈(1 - δ) * Fintype.card ι⌉₊ (Fintype.card ι) with h | h
  · rw [Nat.cast_sub h]
    have : (1 - δ) * Fintype.card ι ≤ (⌈(1 - δ) * Fintype.card ι⌉₊ : ℝ) := Nat.le_ceil _
    linarith
  · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero]
    positivity

/-- With `a = ⌈(1 - δ) n⌉` and `δ ≥ 0`, the integer `1 + ⌊(n - a)/(s + 1)⌋` is at most
`1 + δ n/(s + 1)`. -/
theorem one_add_div_cast_le {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) :
    ((1 + (Fintype.card ι - ⌈(1 - δ) * Fintype.card ι⌉₊) / (s + 1) : ℕ) : ℝ) ≤
      1 + δ * Fintype.card ι / ((s : ℝ) + 1) := by
  -- The division of `ℕ` rounds down (`Nat.cast_div_le : ↑(x / y) ≤ ↑x / ↑y`), and `n - a ≤ δ n`
  -- (`card_sub_ceil_le`).
  calc ((1 + (Fintype.card ι - ⌈(1 - δ) * Fintype.card ι⌉₊) / (s + 1) : ℕ) : ℝ)
      = 1 + (((Fintype.card ι - ⌈(1 - δ) * Fintype.card ι⌉₊) / (s + 1) : ℕ) : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
    _ ≤ 1 + ((Fintype.card ι - ⌈(1 - δ) * Fintype.card ι⌉₊ : ℕ) : ℝ) / ((s + 1 : ℕ) : ℝ) := by
        gcongr
        exact Nat.cast_div_le
    _ ≤ 1 + δ * Fintype.card ι / ((s : ℝ) + 1) := by
        rw [Nat.cast_add, Nat.cast_one]
        gcongr
        exact card_sub_ceil_le hδ

/-- The integer `N` of this file is at most the `N` of the paper: with `a = ⌈(1 - δ) n⌉` and
`δ ≥ 0`, `max(2, 1 + ⌊(n - a)/(s + 1)⌋) ≤ max(2, 1 + δ n/(s + 1))`. -/
theorem boundNat_cast_le {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) :
    ((boundNat (Fintype.card ι) ⌈(1 - δ) * Fintype.card ι⌉₊ s : ℕ) : ℝ) ≤
      boundN (Fintype.card ι) δ s := by
  -- Unfold the two numbers; the cast of a maximum is the maximum of the casts (`Nat.cast_max`).
  -- We compare the two maxima entry by entry (`max_le_max`).
  rw [boundNat, boundN, Nat.cast_max]
  exact max_le_max (by norm_num) (one_add_div_cast_le hδ s)

-- Hence a natural number `t ≥ N + 1`, for the `N` of the paper, has `t ≥ N + 1` for the integer
-- `N` of this file.
theorem boundNat_succ_le {δ : ℝ} (hδ : 0 ≤ δ) (s t : ℕ)
    (ht : boundN (Fintype.card ι) δ s + 1 ≤ t) :
    boundNat (Fintype.card ι) ⌈(1 - δ) * Fintype.card ι⌉₊ s + 1 ≤ t := by
  have h := boundNat_cast_le (ι := ι) hδ s
  have h' : ((boundNat (Fintype.card ι) ⌈(1 - δ) * Fintype.card ι⌉₊ s : ℕ) : ℝ) + 1 ≤ t := by
    linarith
  exact_mod_cast h'

-- ... and the bound with the integer `N` is at most the bound with the `N` of the paper
-- (`div_cubic_le_div_cubic`, with `t ≥ N + 1 ≥ 3`).
theorem bound_boundNat_le {δ G : ℝ} (hδ : 0 ≤ δ) (s t : ℕ) (hG : 0 ≤ G)
    (ht : boundN (Fintype.card ι) δ s + 1 ≤ t) :
    G / ((t : ℝ) * ((t : ℝ) - 1) *
        ((t : ℝ) - ((boundNat (Fintype.card ι) ⌈(1 - δ) * Fintype.card ι⌉₊ s : ℕ) : ℝ))) ≤
      G / ((t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - boundN (Fintype.card ι) δ s)) := by
  have h2 := two_le_boundN (Fintype.card ι) δ s
  exact div_cubic_le_div_cubic hG (by linarith) le_rfl (boundNat_cast_le hδ s) (by linarith)

end Bridge

/-! ### The statements of `BEEP/Scalar/Theorem.lean` -/

section Paper

-- In this section `u₁ u₂` are the two words.
variable (u₁ u₂ : ι → A)

/-! #### Theorem 3.4 -/

-- The event `|A_z| ≥ t` of the paper is the event `maxBad z ≥ t` of this file, with
-- `a = ⌈(1 - δ) n⌉` (`maxDeepBad_eq`).
theorem filter_maxDeepBad_eq (δ : ℝ) (s t : ℕ) :
    (univ.filter fun z : Z => t ≤ R.maxDeepBad u₁ u₂ δ s z) =
      univ.filter fun z : Z => t ≤ R.maxBad u₁ u₂ ⌈(1 - δ) * Fintype.card ι⌉₊ s z :=
  filter_congr fun z _ => by rw [R.maxDeepBad_eq u₁ u₂ δ s z]

/-- Theorem 3.4, first part, with the definitions of the paper, for a natural number `t`.
`main_thm_proof` extends it to a real number `t`. -/
theorem main_thm_nat [Nonempty Z] {δ ε : ℝ} (hδ : 0 ≤ δ) (s L t : ℕ)
    (hL : R.ListDecodable δ L) (hε : R.IsErrorBound ε)
    (ht : boundN (Fintype.card ι) δ s + 1 ≤ t) :
    ((univ.filter fun z : Z => t ≤ R.maxDeepBad u₁ u₂ δ s z).card : ℝ) / Fintype.card Z ≤
      ((Fintype.card F : ℝ) * L) ^ 3 * ε /
        ((t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - boundN (Fintype.card ι) δ s)) := by
  -- Pass to the forms of this file (`filter_maxDeepBad_eq`). Then `main_thm_int` with
  -- `a = ⌈(1 - δ) n⌉` (list decodability by `listDecodable'_of_listDecodable`, the threshold by
  -- `boundNat_succ_le`), and then the bound with the `N` of the paper (`bound_boundNat_le`; its
  -- numerator `(|F| L)³ ε` is nonnegative).
  rw [R.filter_maxDeepBad_eq u₁ u₂ δ s t]
  exact (R.main_thm_int u₁ u₂ _ s L t ε (R.listDecodable'_of_listDecodable hδ hL) hε
      (boundNat_succ_le hδ s t ht)).trans
    (bound_boundNat_le hδ s t (mul_nonneg (by positivity) hε.1) ht)

/-- Theorem 3.4, second part, with the definitions of the paper, for a natural number `t`.
`main_thm_mca_proof` extends it to a real number `t`. -/
theorem main_thm_mca_nat [Nonempty Z] {δ ε εM : ℝ} (hδ : 0 ≤ δ) (s L L₂ t : ℕ)
    (hL : R.ListDecodable δ L) (hMCA : R.MCAError R.allPairs δ s εM)
    (hΔ : R.LtMinDist (δ + s / Fintype.card ι))
    (hL₂ : R.ListDecodable₂ (δ + s / Fintype.card ι) L₂)
    (hε : R.IsErrorBound ε) (ht : boundN (Fintype.card ι) δ s + 1 ≤ t) :
    ((univ.filter fun z : Z => t + 2 * L₂ ≤ R.maxDeepBad u₁ u₂ δ s z).card : ℝ) /
        Fintype.card Z ≤
      (εM * Fintype.card F * L) ^ 3 * ε /
        ((t : ℝ) * ((t : ℝ) - 1) * ((t : ℝ) - boundN (Fintype.card ι) δ s)) := by
  -- As in `main_thm_nat`, from `main_thm_mca_int`, whose hypotheses follow from those of
  -- the paper (`mcaError'_of_mcaError`, `agreementDetermines_of_ltMinDist`,
  -- `listDecodable₂'_of_listDecodable₂`). The numerator `(ε_MCA |F| L)³ ε` is nonnegative since
  -- `ε_MCA |F| ≥ 0` (`mcaError_nonneg`).
  rw [R.filter_maxDeepBad_eq u₁ u₂ δ s (t + 2 * L₂)]
  have hMCA' := R.mcaError'_of_mcaError hMCA
  exact (R.main_thm_mca_int u₁ u₂ _ s L L₂ t ε εM (R.listDecodable'_of_listDecodable hδ hL) hMCA'
      (R.agreementDetermines_of_ltMinDist hδ s hΔ)
      (R.listDecodable₂'_of_listDecodable₂ hδ s L₂ hL₂) hε (boundNat_succ_le hδ s t ht)).trans
    (bound_boundNat_le hδ s t
      (mul_nonneg (pow_nonneg (mul_nonneg (R.mcaError_nonneg hMCA') (Nat.cast_nonneg L)) 3) hε.1)
      ht)

/-- **Proof of `main_thm`** (Theorem 3.4, first part, as stated in the paper).
`BEEP/Scalar/Theorem.lean` states this theorem again, under the name `main_thm`, and explains
it. -/
theorem main_thm_proof [Nonempty Z] {δ ε : ℝ} (hδ : 0 ≤ δ) (s L : ℕ) (t : ℝ)
    (hL : R.ListDecodable δ L) (hε : R.IsErrorBound ε)
    (ht : boundN (Fintype.card ι) δ s + 1 ≤ t) :
    ((univ.filter fun z : Z => t ≤ (R.maxDeepBad u₁ u₂ δ s z : ℝ)).card : ℝ) /
        Fintype.card Z ≤
      ((Fintype.card F : ℝ) * L) ^ 3 * ε /
        (t * (t - 1) * (t - boundN (Fintype.card ι) δ s)) := by
  -- `k = ⌈t⌉`, a natural number with `t ≤ k` (`Nat.le_ceil`).
  set k := ⌈t⌉₊ with hk
  have htk : t ≤ (k : ℝ) := Nat.le_ceil t
  -- `main_thm_nat` for the integer `k ≥ t ≥ N + 1`.
  have hmain := R.main_thm_nat u₁ u₂ hδ s L k hL hε (ht.trans htk)
  -- For a natural number `x`, `t ≤ x ↔ ⌈t⌉ ≤ x` (`Nat.ceil_le`): the set of `z` is the same.
  simp only [← Nat.ceil_le]
  refine hmain.trans ?_
  -- It remains to compare the bounds for `k` and for `t` (`div_cubic_le_div_cubic`, with
  -- `1 < t ≤ k` and `N < t`).
  have h2 := two_le_boundN (Fintype.card ι) δ s
  exact div_cubic_le_div_cubic (mul_nonneg (by positivity) hε.1) (by linarith) htk le_rfl
    (by linarith)

/-- **Proof of `main_thm_mca`** (Theorem 3.4, second part, as stated in the paper).
`BEEP/Scalar/Theorem.lean` states this theorem again, under the name `main_thm_mca`, and explains
it. -/
theorem main_thm_mca_proof [Nonempty Z] {δ ε εM : ℝ} (hδ : 0 ≤ δ) (s L L₂ : ℕ) (t : ℝ)
    (hL : R.ListDecodable δ L) (hMCA : R.MCAError R.allPairs δ s εM)
    (hΔ : R.LtMinDist (δ + s / Fintype.card ι))
    (hL₂ : R.ListDecodable₂ (δ + s / Fintype.card ι) L₂)
    (hε : R.IsErrorBound ε) (ht : boundN (Fintype.card ι) δ s + 1 ≤ t) :
    ((univ.filter fun z : Z => t + 2 * L₂ ≤ (R.maxDeepBad u₁ u₂ δ s z : ℝ)).card : ℝ) /
        Fintype.card Z ≤
      (εM * Fintype.card F * L) ^ 3 * ε /
        (t * (t - 1) * (t - boundN (Fintype.card ι) δ s)) := by
  -- `k = ⌈t⌉`, a natural number with `t ≤ k` (`Nat.le_ceil`). Also `t ≥ N + 1 ≥ 3`.
  set k := ⌈t⌉₊ with hk
  have htk : t ≤ (k : ℝ) := Nat.le_ceil t
  have h2 := two_le_boundN (Fintype.card ι) δ s
  -- `main_thm_mca_nat` for the integer `k ≥ t ≥ N + 1`.
  have hmain := R.main_thm_mca_nat u₁ u₂ hδ s L L₂ k hL hMCA hΔ hL₂ hε (ht.trans htk)
  -- The event for `t` is contained in the event for `k`: for a natural number `x`,
  -- `t + 2 L₂ ≤ x` gives `⌈t + 2 L₂⌉ ≤ x` (`Nat.ceil_le`), and `⌈t + 2 L₂⌉ = ⌈t⌉ + 2 L₂` since
  -- `t ≥ 0` (`Nat.ceil_add_natCast`).
  have hsub : (univ.filter fun z : Z =>
      t + 2 * L₂ ≤ (R.maxDeepBad u₁ u₂ δ s z : ℝ)) ⊆
      univ.filter fun z : Z => k + 2 * L₂ ≤ R.maxDeepBad u₁ u₂ δ s z := by
    intro z hz
    rw [mem_filter] at hz ⊢
    have h1 : ⌈t + ((2 * L₂ : ℕ) : ℝ)⌉₊ ≤ R.maxDeepBad u₁ u₂ δ s z :=
      Nat.ceil_le.mpr (by push_cast; exact hz.2)
    rw [Nat.ceil_add_natCast (by linarith)] at h1
    exact ⟨hz.1, h1⟩
  refine (prob_mono hsub).trans (hmain.trans ?_)
  -- It remains to compare the bounds for `k` and for `t` (`div_cubic_le_div_cubic`).
  exact div_cubic_le_div_cubic
    (mul_nonneg (pow_nonneg (mul_nonneg (R.mcaError_nonneg (R.mcaError'_of_mcaError hMCA))
      (Nat.cast_nonneg L)) 3) hε.1)
    (by linarith) htk le_rfl (by linarith)

/-! #### Lemmas 3.7, 3.8 and 3.12, as the paper states them -/

/-- **Proof of `line_eq_fold`** (Lemma 3.7, the sentence that introduces `c₁, c₂`): a
parameterized line `θ(α) = c + α c'` is `θ(α) = θ₁(α) c₁ + θ₂(α) c₂` for exactly one pair of
codewords `(c₁, c₂)`. -/
theorem line_eq_fold_proof (c c' : κ → F) :
    ∃! p : (κ → F) × (κ → F), ∀ α : F, c + α • c' = R.fold p.1 p.2 α := by
  -- Existence: `exists_weights_form`.
  obtain ⟨c₁, c₂, h⟩ := R.exists_weights_form c c'
  refine ⟨(c₁, c₂), h, ?_⟩
  -- Uniqueness: let `(g₁, g₂)` be another such pair.
  rintro ⟨g₁, g₂⟩ hg
  have hg' : ∀ α : F, c + α • c' = R.fold g₁ g₂ α := hg
  -- The fold of the differences `g₁ - c₁, g₂ - c₂` is the difference of the folds (an identity
  -- of vectors, `module`), which is `θ(α) - θ(α) = 0`, for every `α`.
  have hzero : ∀ α : F, R.fold (g₁ - c₁) (g₂ - c₂) α = 0 := by
    intro α
    have hsub : R.fold (g₁ - c₁) (g₂ - c₂) α = R.fold g₁ g₂ α - R.fold c₁ c₂ α := by
      simp only [fold]
      module
    rw [hsub, ← hg' α, ← h α, sub_self]
  -- This holds at the two distinct elements `0` and `1` of `F`, so both differences are zero
  -- (`eq_zero_of_two_folds`), and the two pairs are equal (`Prod.ext`).
  obtain ⟨e₁, e₂⟩ := R.eq_zero_of_two_folds (zero_ne_one (α := F)) (hzero 0) (hzero 1)
  exact Prod.ext (sub_eq_zero.mp e₁) (sub_eq_zero.mp e₂)

/-- **Proof of `card_pretenders_on_line_le`** (Lemma 3.7, as stated in the paper).
`BEEP/Scalar/Theorem.lean` states this theorem again, under the name
`card_pretenders_on_line_le`, and explains it. -/
theorem card_pretenders_on_line_le_proof {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ)
    (D : Set ((κ → F) × (κ → F))) (c₁ c₂ : κ → F) (hD : (c₁, c₂) ∈ D) :
    ((univ.filter fun α : F => R.IsPretender u₁ u₂ D δ s α (R.fold c₁ c₂ α)).card : ℝ) ≤
      1 + δ * Fintype.card ι / (s + 1) := by
  -- The counted `α` belong to the set `lineSet` of the pair `(c₁, c₂)`, with `a = ⌈(1 - δ) n⌉`.
  have hsub : (univ.filter fun α : F => R.IsPretender u₁ u₂ D δ s α (R.fold c₁ c₂ α)) ⊆
      R.lineSet u₁ u₂ ⌈(1 - δ) * Fintype.card ι⌉₊ s c₁ c₂ := by
    -- Let `θ(α)` be an `α`-pretender with respect to `D`, with its set `S`: there is no CA with
    -- `D` over `S` up to `s` positions (`hCA`).
    intro α hα
    rw [mem_filter] at hα
    obtain ⟨-, S, hS, hagree, hCA⟩ := hα
    rw [lineSet, mem_filter]
    -- The same set works: an agreement with `(c₁, c₂)` on a large subset `S'` would be CA with
    -- `D` over `S` up to `s` positions, since `(c₁, c₂) ∈ D`.
    refine ⟨mem_univ _, S, Nat.ceil_le.mpr hS, hagree, ?_⟩
    rintro ⟨S', hS'S, hcard, hag⟩
    exact hCA ⟨S', hS'S, hcard, c₁, c₂, hD, hag⟩
  -- So their number is at most `1 + ⌊(n - a)/(s + 1)⌋` (`few_pretenders_on_line`), which is at
  -- most `1 + δ n/(s + 1)` (`one_add_div_cast_le`).
  have h1 := (card_le_card hsub).trans
    (R.few_pretenders_on_line u₁ u₂ ⌈(1 - δ) * Fintype.card ι⌉₊ s c₁ c₂)
  exact (Nat.cast_le.mpr h1).trans (one_add_div_cast_le hδ s)

/-- **Proof of `card_consistentPretenders_on_line_le`** (Lemma 3.8, as stated in the paper).
`BEEP/Scalar/Theorem.lean` states this theorem again, under the name
`card_consistentPretenders_on_line_le`, and explains it. -/
theorem card_consistentPretenders_on_line_le_proof {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ)
    (ctt : R.Constraint) (c₁ c₂ : κ → F) :
    ((univ.filter fun α : F =>
        R.ConsistentPretender u₁ u₂ δ s ctt α (R.fold c₁ c₂ α)).card : ℝ) ≤
      boundN (Fintype.card ι) δ s := by
  -- The cases of the paper's proof: the pair `(c₁, c₂)` belongs to the constrained code, or not.
  by_cases hm : (c₁, c₂) ∈ R.constrainedCode ctt
  · -- First case. A consistent `α`-pretender is an `α`-pretender with respect to the constrained
    -- code, so Lemma 3.7 with `D` the constrained code bounds the number of such `α` by
    -- `1 + δ n/(s + 1) ≤ N`.
    have hsub : (univ.filter fun α : F =>
        R.ConsistentPretender u₁ u₂ δ s ctt α (R.fold c₁ c₂ α)) ⊆
        univ.filter fun α : F =>
          R.IsPretender u₁ u₂ (R.constrainedCode ctt) δ s α (R.fold c₁ c₂ α) := by
      intro α hα
      rw [mem_filter] at hα ⊢
      exact ⟨hα.1, hα.2.1⟩
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans
      ((R.card_pretenders_on_line_le_proof u₁ u₂ hδ s (R.constrainedCode ctt) c₁ c₂ hm).trans
        (one_add_le_boundN (Fintype.card ι) δ s))
  · -- The other cases. If `θ(α)` is a consistent `α`-pretender then `(α, c_α)` is consistent,
    -- and this happens for at most two `α`, since the pair does not match the reply
    -- (`card_consistent_fold_le`). And `2 ≤ N`.
    have hsub : (univ.filter fun α : F =>
        R.ConsistentPretender u₁ u₂ δ s ctt α (R.fold c₁ c₂ α)) ⊆
        univ.filter fun α : F =>
          R.Consistent' ctt.z ctt.v₁ ctt.v₂ (R.reply ctt) α (R.fold c₁ c₂ α) := by
      intro α hα
      rw [mem_filter] at hα ⊢
      exact ⟨hα.1, (R.consistent_iff ctt α _).mp hα.2.2⟩
    have h2 := (card_le_card hsub).trans
      (R.card_consistent_fold_le ctt.z ctt.v₁ ctt.v₂ (R.reply ctt) c₁ c₂
        (fun h => hm ((R.mem_constrainedCode_iff ctt c₁ c₂).mpr h)))
    have h2' : ((univ.filter fun α : F =>
        R.ConsistentPretender u₁ u₂ δ s ctt α (R.fold c₁ c₂ α)).card : ℝ) ≤ 2 := by
      exact_mod_cast h2
    exact h2'.trans (two_le_boundN (Fintype.card ι) δ s)

/-- **Proof of `card_deepBad_not_mcaBad_le`** (Lemma 3.12, as stated in the paper).
`BEEP/Scalar/Theorem.lean` states this theorem again, under the name
`card_deepBad_not_mcaBad_le`, and explains it. -/
theorem card_deepBad_not_mcaBad_le_proof {δ : ℝ} (hδ : 0 ≤ δ) (s L₂ : ℕ)
    (hΔ : R.LtMinDist (δ + s / Fintype.card ι))
    (hL₂ : R.ListDecodable₂ (δ + s / Fintype.card ι) L₂) (ctt : R.Constraint) :
    ((R.deepBadChallenges u₁ u₂ δ s ctt).filter fun α =>
        ¬ R.MCABad u₁ u₂ R.allPairs δ s α).card ≤ 2 * L₂ := by
  -- The set to bound is the one of `card_bad_not_mcaBad_le` (the lemma for the forms of this
  -- file) for the entries of `ctt` and `a = ⌈(1 - δ) n⌉`.
  rw [R.deepBadChallenges_eq u₁ u₂ δ s ctt]
  have hset : ((R.badChallenges u₁ u₂ ⌈(1 - δ) * Fintype.card ι⌉₊ s ctt.z ctt.v₁ ctt.v₂
        (R.reply ctt)).filter fun α => ¬ R.MCABad u₁ u₂ R.allPairs δ s α) =
      (R.badChallenges u₁ u₂ ⌈(1 - δ) * Fintype.card ι⌉₊ s ctt.z ctt.v₁ ctt.v₂
        (R.reply ctt)).filter fun α => ¬ R.MCABad' u₁ u₂ ⌈(1 - δ) * Fintype.card ι⌉₊ s α :=
    filter_congr fun α _ => not_congr (R.mcaBad_allPairs_iff u₁ u₂ δ s α)
  rw [hset]
  -- Its two hypotheses follow from those of the paper.
  exact R.card_bad_not_mcaBad_le u₁ u₂ ⌈(1 - δ) * Fintype.card ι⌉₊ s L₂
    (R.agreementDetermines_of_ltMinDist hδ s hΔ)
    (R.listDecodable₂'_of_listDecodable₂ hδ s L₂ hL₂) ctt.z ctt.v₁ ctt.v₂ (R.reply ctt)

/-! #### Theorem 1.2 -/

-- For `δ ≥ 0` with `⌊δ n⌋ ≥ 1`, without agreement loss and with `a = ⌈(1 - δ) n⌉`, the integer
-- `N = max(2, 1 + (n - a))` is at most `⌊δ n⌋ + 1`.
theorem boundNat_zero_le {δ : ℝ} (hδ : 0 ≤ δ) (hδn : 1 ≤ ⌊δ * Fintype.card ι⌋₊) :
    boundNat (Fintype.card ι) ⌈(1 - δ) * Fintype.card ι⌉₊ 0 ≤ ⌊δ * Fintype.card ι⌋₊ + 1 := by
  -- `n - a ≤ ⌊δ n⌋`: the natural number `n - a` is at most `δ n` (`card_sub_ceil_le`), hence at
  -- most `⌊δ n⌋` (`Nat.le_floor`).
  have hle : Fintype.card ι - ⌈(1 - δ) * Fintype.card ι⌉₊ ≤ ⌊δ * Fintype.card ι⌋₊ :=
    Nat.le_floor (card_sub_ceil_le hδ)
  -- Unfold `boundNat`, with `(n - a)/(0 + 1) = n - a`; both entries of the maximum are at most
  -- `⌊δ n⌋ + 1` (`max_le`).
  rw [boundNat, Nat.zero_add, Nat.div_one]
  exact max_le (by omega) (by omega)

-- The case `⌊δ n⌋ = 0` of Theorem 1.2 does not follow from Theorem 3.4, whose `N` is at least `2`.
-- It holds for a simpler reason: the agreement threshold is then the block length, and at most
-- one element is MCA-bad. The next three lemmas prove this.

-- If `⌊δ n⌋ = 0`, the agreement threshold `a = ⌈(1 - δ) n⌉` is at least the block length `n`.
theorem card_le_ceil_of_floor_eq_zero {δ : ℝ} (h0 : ⌊δ * Fintype.card ι⌋₊ = 0) :
    Fintype.card ι ≤ ⌈(1 - δ) * Fintype.card ι⌉₊ := by
  -- `⌊δ n⌋ = 0` says that `δ n < 1` (`Nat.floor_eq_zero : ⌊x⌋₊ = 0 ↔ x < 1`).
  have h1 : δ * Fintype.card ι < 1 := Nat.floor_eq_zero.mp h0
  -- Suppose that `a < n`, that is, `a + 1 ≤ n`, in `ℕ` and so in `ℝ`.
  by_contra hlt
  have h2 : ⌈(1 - δ) * Fintype.card ι⌉₊ + 1 ≤ Fintype.card ι := by omega
  have h3 : ((⌈(1 - δ) * Fintype.card ι⌉₊ : ℕ) : ℝ) + 1 ≤ Fintype.card ι := by exact_mod_cast h2
  -- With `(1 - δ) n ≤ a` (`Nat.le_ceil`) this gives `(1 - δ) n + 1 ≤ n`, that is, `δ n ≥ 1`.
  have h4 := Nat.le_ceil ((1 - δ) * Fintype.card ι)
  linarith

/-- With an agreement threshold `a ≥ n` and without agreement loss, two MCA-bad elements are
equal. That is, at most one element of `F` is MCA-bad. -/
theorem mcaBad_eq_of_card_le {a : ℕ} {α β : F} (ha : Fintype.card ι ≤ a)
    (hα : R.MCABad' u₁ u₂ a 0 α) (hβ : R.MCABad' u₁ u₂ a 0 β) : α = β := by
  -- For an MCA-bad `γ`, the fold `u_γ` is a codeword: a `γ`-pretender `c` agrees with `u_γ` on a
  -- set `S` with `|S| ≥ a ≥ n`, which is the set of all the positions (`eq_univ_of_card`).
  have key : ∀ γ : F, R.MCABad' u₁ u₂ a 0 γ →
      ∃ c : κ → F, R.enc c = R.fold u₁ u₂ γ := by
    intro γ hγ
    obtain ⟨c, S, hS, hc, -⟩ := (R.mcaBad'_iff_exists_pretender u₁ u₂ a 0 γ).mp hγ
    have hSu : S = univ := eq_univ_of_card S (le_antisymm (card_le_univ S) (ha.trans hS))
    rw [hSu] at hc
    -- Two words with the same entries are equal (`funext`).
    exact ⟨c, funext fun i => hc i (mem_univ i)⟩
  obtain ⟨c, hc⟩ := key α hα
  obtain ⟨c', hc'⟩ := key β hβ
  -- Suppose that `α ≠ β`.
  by_contra hαβ
  -- Take the parameterized line through `(α, c)` and `(β, c')`, written with the weights
  -- (`exists_weights_form`): a pair of codewords `(g₁, g₂)` with `g_α = c` and `g_β = c'`
  -- (`line_fst`, `line_snd`).
  obtain ⟨g₁, g₂, hg⟩ := R.exists_weights_form
    (c - α • ((β - α)⁻¹ • (c' - c))) ((β - α)⁻¹ • (c' - c))
  have hgα : c = R.fold g₁ g₂ α := by
    rw [← hg α]
    exact line_fst α β c c'
  have hgβ : c' = R.fold g₁ g₂ β := by
    rw [← hg β]
    exact line_snd hαβ c c'
  -- The words `e₁ = u₁ - Enc(g₁)` and `e₂ = u₂ - Enc(g₂)` have the fold `u_γ - Enc(g_γ)`, since
  -- the encoding map is linear (`map_fold`); what remains is an identity of vectors (`module`).
  have hfold : ∀ γ : F, R.fold (u₁ - R.enc g₁) (u₂ - R.enc g₂) γ =
      R.fold u₁ u₂ γ - R.enc (R.fold g₁ g₂ γ) := by
    intro γ
    rw [R.map_fold]
    simp only [fold]
    module
  -- This fold is zero at `α` and at `β`, so `e₁ = e₂ = 0` (`eq_zero_of_two_folds`): `u₁` and
  -- `u₂` are the codewords of `g₁` and `g₂`.
  have h0 := R.eq_zero_of_two_folds (e₁ := u₁ - R.enc g₁) (e₂ := u₂ - R.enc g₂) hαβ
    (by rw [hfold, ← hgα, hc, sub_self]) (by rw [hfold, ← hgβ, hc', sub_self])
  -- Then `(u₁, u₂)` agrees with the pair `(g₁, g₂)` on every set `S`, so `α` satisfies the MCA
  -- property (take `S' = S`), which contradicts `hα`.
  exact hα fun S _ _ => ⟨S, Subset.refl S, Nat.le_add_right _ _, g₁, g₂, fun i _ =>
    ⟨congrFun (sub_eq_zero.mp h0.1) i, congrFun (sub_eq_zero.mp h0.2) i⟩⟩

-- So for `⌊δ n⌋ = 0` every set `A_{z, b₁, b₂}` has at most one element, and the event of
-- Theorem 1.2 is empty.
theorem filter_pret_eq_empty {δ : ℝ} (h0 : ⌊δ * Fintype.card ι⌋₊ = 0) :
    (univ.filter fun z : Z => ∃ b₁ b₂ : Fin R.m → F,
      ⌊δ * Fintype.card ι⌋₊ + 1 <
        (R.pretChallenges' u₁ u₂ ⌈(1 - δ) * Fintype.card ι⌉₊ 0 z b₁ b₂).card) = ∅ := by
  -- A filter is empty when no element has the property (`filter_eq_empty_iff`). Let `z`, `b₁` and
  -- `b₂` be such that `A_{z, b₁, b₂}` has more than `⌊δ n⌋ + 1` elements (`h`).
  rw [filter_eq_empty_iff]
  rintro z - ⟨b₁, b₂, h⟩
  -- Any two elements of `A_{z, b₁, b₂}` are MCA-bad, hence equal, so the set has at most one
  -- element (`card_le_one : #U ≤ 1 ↔ ∀ x y ∈ U, x = y`).
  have hle : (R.pretChallenges' u₁ u₂ ⌈(1 - δ) * Fintype.card ι⌉₊ 0 z b₁ b₂).card ≤ 1 := by
    rw [card_le_one]
    intro α hα β hβ
    rw [pretChallenges', mem_filter] at hα hβ
    exact R.mcaBad_eq_of_card_le u₁ u₂ (card_le_ceil_of_floor_eq_zero h0) hα.2.1 hβ.2.1
  -- This contradicts `h`.
  omega

/-- Theorem 1.2 with `M = |F|`, for the forms of this file: list decodability at agreement
`a = ⌈(1 - δ) n⌉`, and the sets `pretChallenges'`. `main_thm_informal_proof` restates it with
the definitions of the paper. -/
theorem main_thm_informal_int [Nonempty Z] {δ ε : ℝ} (hδ : 0 ≤ δ) (L : ℕ)
    (hL : R.ListDecodable' ⌈(1 - δ) * Fintype.card ι⌉₊ L) (hε : R.IsErrorBound ε) :
    ((univ.filter fun z : Z => ∃ b₁ b₂ : Fin R.m → F,
        ⌊δ * Fintype.card ι⌋₊ + 1 <
          (R.pretChallenges' u₁ u₂ ⌈(1 - δ) * Fintype.card ι⌉₊ 0 z b₁ b₂).card).card : ℝ) /
        Fintype.card Z ≤
      ((Fintype.card F : ℝ) * L) ^ 3 / ((⌊δ * Fintype.card ι⌋₊ : ℝ) + 1) ^ 2 * ε := by
  -- Two cases: `⌊δ n⌋ = 0` or `⌊δ n⌋ ≥ 1`.
  rcases Nat.eq_zero_or_pos ⌊δ * Fintype.card ι⌋₊ with h0 | hδn
  · -- If `⌊δ n⌋ = 0`, the event is empty (`filter_pret_eq_empty`), so its probability is `0`, and
    -- the right-hand side is nonnegative.
    rw [R.filter_pret_eq_empty u₁ u₂ h0, card_empty, Nat.cast_zero, zero_div]
    exact mul_nonneg (div_nonneg (by positivity) (by positivity)) hε.1
  -- From here on `⌊δ n⌋ ≥ 1`, and the bound follows from Theorem 3.4.
  -- Abbreviations: `a = ⌈(1 - δ) n⌉` and `f = ⌊δ n⌋`. The integer `N` is at most `f + 1`.
  set a := ⌈(1 - δ) * Fintype.card ι⌉₊ with ha
  set f := ⌊δ * Fintype.card ι⌋₊ with hf
  have hN : boundNat (Fintype.card ι) a 0 ≤ f + 1 := boundNat_zero_le hδ hδn
  -- The event is contained in the event `|A_z| ≥ f + 2`: the folding challenges of Theorem 1.2
  -- are at most `|A_z^MCA|` (`filter_pret_subset`), which is at most `|A_z|`.
  have hsub : (univ.filter fun z : Z => ∃ b₁ b₂ : Fin R.m → F,
      f + 1 < (R.pretChallenges' u₁ u₂ a 0 z b₁ b₂).card) ⊆
      univ.filter fun z : Z => f + 2 ≤ R.maxBad u₁ u₂ a 0 z := by
    intro z hz
    have hz' := R.filter_pret_subset u₁ u₂ a 0 f hz
    rw [mem_filter] at hz' ⊢
    exact ⟨hz'.1, hz'.2.trans (R.maxBadMCA_le_maxBad u₁ u₂ a 0 z)⟩
  -- `main_thm_int` for `t = f + 2 ≥ N + 1`.
  have hmain := R.main_thm_int u₁ u₂ a 0 L (f + 2) ε hL hε (by omega)
  refine (prob_mono hsub).trans (hmain.trans ?_)
  -- Its bound is at most `(|F| L)³ ε / (f + 1)²` (`div_cubic_le_div_sq`), which is the
  -- right-hand side (`div_mul_eq_mul_div : x / y * w = x * w / y`).
  rw [div_mul_eq_mul_div]
  exact div_cubic_le_div_sq (mul_nonneg (by positivity) hε.1) hN

/-- Theorem 1.2 with `M = ε_MCA |F|`, for the forms of this file.
`main_thm_informal_mca_proof` restates it with the definitions of the paper. -/
theorem main_thm_informal_mca_int [Nonempty Z] {δ ε εM : ℝ} (hδ : 0 ≤ δ) (L : ℕ)
    (hL : R.ListDecodable' ⌈(1 - δ) * Fintype.card ι⌉₊ L)
    (hMCA : R.MCAError' ⌈(1 - δ) * Fintype.card ι⌉₊ 0 εM) (hε : R.IsErrorBound ε) :
    ((univ.filter fun z : Z => ∃ b₁ b₂ : Fin R.m → F,
        ⌊δ * Fintype.card ι⌋₊ + 1 <
          (R.pretChallenges' u₁ u₂ ⌈(1 - δ) * Fintype.card ι⌉₊ 0 z b₁ b₂).card).card : ℝ) /
        Fintype.card Z ≤
      (εM * Fintype.card F * L) ^ 3 / ((⌊δ * Fintype.card ι⌋₊ : ℝ) + 1) ^ 2 * ε := by
  -- As in `main_thm_informal_int`, with `|A_z^MCA|` and `main_thm_mcaBad_int`. First the case
  -- `⌊δ n⌋ = 0`, in which the event is empty; the right-hand side is nonnegative since
  -- `ε_MCA |F| ≥ 0` (`mcaError_nonneg`).
  rcases Nat.eq_zero_or_pos ⌊δ * Fintype.card ι⌋₊ with h0 | hδn
  · rw [R.filter_pret_eq_empty u₁ u₂ h0, card_empty, Nat.cast_zero, zero_div]
    exact mul_nonneg (div_nonneg
      (pow_nonneg (mul_nonneg (R.mcaError_nonneg hMCA) (Nat.cast_nonneg L)) 3) (by positivity))
      hε.1
  -- From here on `⌊δ n⌋ ≥ 1`.
  set a := ⌈(1 - δ) * Fintype.card ι⌉₊ with ha
  set f := ⌊δ * Fintype.card ι⌋₊ with hf
  have hN : boundNat (Fintype.card ι) a 0 ≤ f + 1 := boundNat_zero_le hδ hδn
  -- `main_thm_mcaBad_int` for `t = f + 2 ≥ N + 1`.
  have hmain := R.main_thm_mcaBad_int u₁ u₂ a 0 L (f + 2) ε εM hL hMCA hε (by omega)
  -- The event is contained in the event `|A_z^MCA| ≥ f + 2` (`filter_pret_subset`).
  refine (prob_mono (R.filter_pret_subset u₁ u₂ a 0 f)).trans (hmain.trans ?_)
  rw [div_mul_eq_mul_div]
  exact div_cubic_le_div_sq
    (mul_nonneg (pow_nonneg (mul_nonneg (R.mcaError_nonneg hMCA) (Nat.cast_nonneg L)) 3) hε.1) hN

-- The event of Theorem 1.2, written with the definitions of the paper, is the event of
-- `main_thm_informal_int` (`pretChallenges_eq`).
theorem filter_pret_eq (δ : ℝ) :
    (univ.filter fun z : Z => ∃ b₁ b₂ : Fin R.m → F,
        ⌊δ * Fintype.card ι⌋₊ + 1 < (R.pretChallenges u₁ u₂ δ 0 z b₁ b₂).card) =
      univ.filter fun z : Z => ∃ b₁ b₂ : Fin R.m → F,
        ⌊δ * Fintype.card ι⌋₊ + 1 <
          (R.pretChallenges' u₁ u₂ ⌈(1 - δ) * Fintype.card ι⌉₊ 0 z b₁ b₂).card :=
  filter_congr fun z _ => by simp only [R.pretChallenges_eq u₁ u₂]

/-- **Proof of `main_thm_informal`** (Theorem 1.2 with `M = |F|`). `BEEP/Scalar/Theorem.lean`
states this theorem again, under the name `main_thm_informal`, and explains it. -/
theorem main_thm_informal_proof [Nonempty Z] {δ ε : ℝ} (hδ : 0 ≤ δ) (L : ℕ)
    (hL : R.ListDecodable δ L) (hε : R.IsErrorBound ε) :
    ((univ.filter fun z : Z => ∃ b₁ b₂ : Fin R.m → F,
        ⌊δ * Fintype.card ι⌋₊ + 1 < (R.pretChallenges u₁ u₂ δ 0 z b₁ b₂).card).card : ℝ) /
        Fintype.card Z ≤
      ((Fintype.card F : ℝ) * L) ^ 3 / ((⌊δ * Fintype.card ι⌋₊ : ℝ) + 1) ^ 2 * ε := by
  rw [R.filter_pret_eq u₁ u₂ δ]
  exact R.main_thm_informal_int u₁ u₂ hδ L (R.listDecodable'_of_listDecodable hδ hL) hε

/-- **Proof of `main_thm_informal_mca`** (Theorem 1.2 with `M = ε_MCA |F|`).
`BEEP/Scalar/Theorem.lean` states this theorem again, under the name `main_thm_informal_mca`, and
explains it. -/
theorem main_thm_informal_mca_proof [Nonempty Z] {δ ε εM : ℝ} (hδ : 0 ≤ δ) (L : ℕ)
    (hL : R.ListDecodable δ L) (hMCA : R.MCAError R.allPairs δ 0 εM)
    (hε : R.IsErrorBound ε) :
    ((univ.filter fun z : Z => ∃ b₁ b₂ : Fin R.m → F,
        ⌊δ * Fintype.card ι⌋₊ + 1 < (R.pretChallenges u₁ u₂ δ 0 z b₁ b₂).card).card : ℝ) /
        Fintype.card Z ≤
      (εM * Fintype.card F * L) ^ 3 / ((⌊δ * Fintype.card ι⌋₊ : ℝ) + 1) ^ 2 * ε := by
  rw [R.filter_pret_eq u₁ u₂ δ]
  exact R.main_thm_informal_mca_int u₁ u₂ hδ L (R.listDecodable'_of_listDecodable hδ hL)
    (R.mcaError'_of_mcaError hMCA) hε

/-! #### How the definitions read, and how Theorem 3.4 is used -/

/-- **Proof of `deepMCABad_iff`:** `α` is a DEEP-MCA-bad challenge exactly when there is a
consistent `α`-pretender. -/
theorem deepMCABad_iff_proof (δ : ℝ) (s : ℕ) (ctt : R.Constraint) (α : F) :
    R.DeepMCABad u₁ u₂ δ s ctt α ↔ ∃ c, R.ConsistentPretender u₁ u₂ δ s ctt α c := by
  constructor
  · -- `→`: the second condition of the definition.
    rintro ⟨-, h⟩
    exact h
  · -- `←`: a consistent `α`-pretender `c` is an `α`-pretender with respect to the constrained
    -- code (`hc.1`), so `α` is MCA-bad with respect to it.
    rintro ⟨c, hc⟩
    exact ⟨⟨c, hc.1⟩, c, hc⟩

/-- **Proof of `consistent_fold_of_mem`** (the note in Definition 3.3): if the pair `(c₁, c₂)`
belongs to the constrained code of `ctt`, then `(α, c_α)` is consistent with `ctt` for every
`α`. -/
theorem consistent_fold_of_mem_proof {ctt : R.Constraint} {c₁ c₂ : κ → F}
    (h : (c₁, c₂) ∈ R.constrainedCode ctt) (α : F) : R.Consistent ctt α (R.fold c₁ c₂ α) :=
  (R.consistent_iff ctt α _).mpr
    (R.consistent_fold_of_matches ((R.mem_constrainedCode_iff ctt c₁ c₂).mp h) α)

/-- **Proof of `isPretender_of_subset`:** for `D ⊆ D'`, an `α`-pretender with respect to `D'` is
an `α`-pretender with respect to `D`. -/
theorem isPretender_of_subset_proof {D D' : Set ((κ → F) × (κ → F))} (hD : D ⊆ D')
    (δ : ℝ) (s : ℕ) {α : F} {c : κ → F} (h : R.IsPretender u₁ u₂ D' δ s α c) :
    R.IsPretender u₁ u₂ D δ s α c := by
  -- The same set `S` works: CA with `D` over `S` up to `s` positions is also CA with `D'`.
  obtain ⟨S, hS, hagree, hCA⟩ := h
  refine ⟨S, hS, hagree, ?_⟩
  rintro ⟨S', hS'S, hcard, c₁, c₂, hmem, hag⟩
  exact hCA ⟨S', hS'S, hcard, c₁, c₂, hD hmem, hag⟩

/-- **Proof of `mcaBad_of_subset`:** for `D ⊆ D'`, an element that is MCA-bad with respect to `D'`
is MCA-bad with respect to `D`. -/
theorem mcaBad_of_subset_proof {D D' : Set ((κ → F) × (κ → F))} (hD : D ⊆ D')
    (δ : ℝ) (s : ℕ) {α : F} (h : R.MCABad u₁ u₂ D' δ s α) : R.MCABad u₁ u₂ D δ s α := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, R.isPretender_of_subset_proof u₁ u₂ hD δ s hc⟩

/-- **Proof of `mcaBad_zero_of_mcaBad`:** an element that is MCA-bad with agreement loss `s` is
MCA-bad without agreement loss. -/
theorem mcaBad_zero_of_mcaBad_proof (D : Set ((κ → F) × (κ → F))) (δ : ℝ) (s : ℕ)
    {α : F} (hα : R.MCABad u₁ u₂ D δ s α) : R.MCABad u₁ u₂ D δ 0 α := by
  -- The same pretender and the same set `S` work: CA over `S` (up to `0` positions) is CA over
  -- `S` up to `s` positions, with the same subset `S'`, since `|S| ≤ |S'| + 0 ≤ |S'| + s`.
  obtain ⟨c, S, hS, hagree, hCA⟩ := hα
  refine ⟨c, S, hS, hagree, ?_⟩
  rintro ⟨S', hS'S, hcard, hca⟩
  exact hCA ⟨S', hS'S, hcard.trans (Nat.add_le_add_left (Nat.zero_le s) _), hca⟩

/-- **Proof of `mcaError_of_zero`:** an error of `δ`-MCA without agreement loss is an error of
`δ`-MCA with agreement loss `s`. -/
theorem mcaError_of_zero_proof (D : Set ((κ → F) × (κ → F))) (δ : ℝ) (s : ℕ)
    {ε : ℝ} (hε : R.MCAError D δ 0 ε) : R.MCAError D δ s ε := by
  -- Let `w₁, w₂` be two words.
  intro w₁ w₂
  -- The elements that are MCA-bad with the loss `s` are MCA-bad without loss
  -- (`mcaBad_zero_of_mcaBad_proof`), so there are at most as many of them (`card_le_card`), ...
  have hsub : (univ.filter fun α : F => R.MCABad w₁ w₂ D δ s α) ⊆
      univ.filter fun α : F => R.MCABad w₁ w₂ D δ 0 α := by
    intro α hα
    rw [mem_filter] at hα ⊢
    exact ⟨hα.1, R.mcaBad_zero_of_mcaBad_proof w₁ w₂ D δ s hα.2⟩
  have hcard : ((univ.filter fun α : F => R.MCABad w₁ w₂ D δ s α).card : ℝ) ≤
      ((univ.filter fun α : F => R.MCABad w₁ w₂ D δ 0 α).card : ℝ) :=
    Nat.cast_le.mpr (card_le_card hsub)
  -- ... and the latter are at most `ε |F|` by hypothesis.
  exact hcard.trans (hε w₁ w₂)

/-- **Proof of `pretChallenges_subset`:** the folding challenges of Theorem 1.2 are DEEP-MCA-bad
challenges with respect to the constraint `(z, 0, 0, b₁, b₂, 0)`. -/
theorem pretChallenges_subset_proof (δ : ℝ) (s : ℕ) (z : Z) (b₁ b₂ : Fin R.m → F) :
    R.pretChallenges u₁ u₂ δ s z b₁ b₂ ⊆
      R.deepBadChallenges u₁ u₂ δ s (R.constraintZero z b₁ b₂) := by
  -- Pass to the forms of this file (`pretChallenges_eq`, `deepBadChallenges_eq`); the entries of
  -- the constraint `(z, 0, 0, b₁, b₂, 0)` are `z`, `0, 0` and the reply `(b₁, b₂, 0)`.
  rw [R.pretChallenges_eq u₁ u₂ δ s z b₁ b₂,
    R.deepBadChallenges_eq u₁ u₂ δ s (R.constraintZero z b₁ b₂)]
  -- `pretChallenges'_subset`, and a filter is a subset (`filter_subset`).
  have h1 := R.pretChallenges'_subset u₁ u₂ ⌈(1 - δ) * Fintype.card ι⌉₊ s z b₁ b₂
  have h2 : R.badMCAChallenges u₁ u₂ ⌈(1 - δ) * Fintype.card ι⌉₊ s z 0 0 (R.replyZero b₁ b₂) ⊆
      R.badChallenges u₁ u₂ ⌈(1 - δ) * Fintype.card ι⌉₊ s z 0 0 (R.replyZero b₁ b₂) :=
    filter_subset _ _
  exact h1.trans h2

/-- **Proof of `fold_challenge_le`** (how Theorem 3.4 is used: the fold challenge).
`BEEP/Scalar/Theorem.lean` states this theorem again, under the name `fold_challenge_le`, and
explains it. -/
theorem fold_challenge_le_proof (δ : ℝ) (s : ℕ) (ctt : R.Constraint) (t : ℕ)
    (hz : R.maxDeepBad u₁ u₂ δ s ctt.z < t) :
    ((R.deepBadChallenges u₁ u₂ δ s ctt).card : ℝ) / Fintype.card F ≤
      ((t : ℝ) - 1) / Fintype.card F := by
  -- In `ℕ`: the number of DEEP-MCA-bad challenges of `ctt` is at most `|A_z| < t`
  -- (`le_maxDeepBad_iff_proof`), so it is at most `t - 1`.
  have hle : (R.deepBadChallenges u₁ u₂ δ s ctt).card ≤ R.maxDeepBad u₁ u₂ δ s ctt.z :=
    (R.le_maxDeepBad_iff_proof u₁ u₂ δ s ctt.z _).mpr ⟨ctt, rfl, le_rfl⟩
  have h : (R.deepBadChallenges u₁ u₂ δ s ctt).card + 1 ≤ t := by omega
  -- The same in `ℝ`.
  have h' : ((R.deepBadChallenges u₁ u₂ δ s ctt).card : ℝ) + 1 ≤ t := by exact_mod_cast h
  -- Both sides are divided by `|F| ≥ 0` (`gcongr`), and the number is at most `t - 1`
  -- (`linarith`).
  gcongr
  linarith

end Paper

end Setup

end BEEP.Scalar
