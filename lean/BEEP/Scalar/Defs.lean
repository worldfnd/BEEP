-- [AI-drafted (claude-fable-5-2), 2026-11-16, at the author's request, as part of
-- `BEEP/MainTheorem.lean`, the formalization of Theorem 3.4 (`t:main_thm`) of `paper/main.typ`.
-- AI-revised (claude-fable-5-2), 2026-11-17, at the author's request: that file is now the three
-- files `BEEP/Scalar/Defs.lean` (this one: the definitions that the statement of the theorem
-- uses), `BEEP/Scalar/Theorem.lean` (the statements) and `BEEP/Scalar/Proof.lean` (the lemmas,
-- the other definitions and the proofs).]
-- [AI-revised (claude-fable-5-2), 2026-12-09, at the author's request ("update the Lean
-- formalization so it matches the new Section 3"): the definitions became those of Section 3 of
-- the paper as of December 8, 2026 (the agreement loss `s`, linear claims and replies, bad folding
-- challenges, the MCA error, the hypotheses of the second part of the theorem).]
-- [AI-revised (claude-fable-5-2), 2026-12-16, at the author's request (check that the Lean
-- statements formalize the statements of the paper, which had changed, and follow the definitions
-- of the paper): the definitions are now those of Section 3.1 of the paper as of December 16, 2026
-- (branch `samples-once-list-free`, commit `fa24506`).
-- New: Correlated Agreement, pretenders, MCA-bad elements and the MCA error with respect to a set
-- `D` of pairs of codewords (`CA`, `CAUpTo`, `IsPretender`, `MCABad`, `MCAError`, and `allPairs`
-- for `C^{≡2}`); constraints and constrained codes (`Constraint`, `constrainedCode`,
-- `constraintZero`); consistent pretenders and DEEP-MCA-bad challenges (`ConsistentPretender`,
-- `DeepMCABad`, `deepBadChallenges`, `maxDeepBad`); the relative Hamming distance and the
-- hypotheses on the code as Section 2.2 states them (`relDist`, `ListDecodable`, `LtMinDist`,
-- `ListDecodable₂`).
-- Changed: the definitions take the proximity parameter `δ` (they took an integer agreement
-- threshold `a`); `MCABad` is defined through the pretenders, as in Definition 3.1; `Consistent`
-- takes a constraint; `boundN` is the real number `N` of the theorem; the weights `lam₁`, `lam₂`,
-- `lamX₁`, `lamX₂` are called `θ₁`, `θ₂`, `θX₁`, `θX₂`, as in the paper.
-- Moved to `BEEP/Scalar/Proof.lean`, where the proofs use them: the definitions of December 9
-- (`Reply`, `Matches`, `BadChallenge`, `SatisfiesMCA`, the forms with the threshold `a`).
-- Removed: `codewords`.
-- Please review the definitions against the paper; the dictionary is in the module documentation.]
-- [AI-revised (claude-fable-5-2), 2026-12-16, at the author's request, which was to formalize
-- Theorem 4.6 (`BEEP/Fold`): the symbols of the code are now in any `F`-vector space `A` (they
-- were in `F`), and a message is indexed by any finite type `κ` (it was indexed by `Fin ℓ`), so
-- that Section 3 applies to the interleaved codes `C^{≡ k/2^j}` of Section 4.1, as the proof of
-- Theorem 4.6 needs. `Setup F ι Z` became `Setup F A κ ι Z`, and its field `ℓ` is gone. With
-- `A = F` and `κ = Fin ℓ` this is the setting of Section 3 as the paper states it. No definition
-- changed otherwise.]
-- [AI-revised (claude-fable-5-2), 2026-12-22, after the author renamed the folder `BEEP/Fold`
-- (Theorem 4.6) to `BEEP/IOR`: two sentences of the module documentation have the new name.
-- Nothing else changed.]

-- A line starting with `--` is a comment, which Lean ignores. In this file each comment explains
-- the line, or the few lines, directly below it. The reading guide after the module documentation
-- explains the notation.

-- Load Mathlib, Lean's library of formalized mathematics (fields, vector spaces, linear maps,
-- polynomials, finite sets, sums, real numbers, ...). Every name used below and not defined in
-- this file (`Finset`, `univ`, `Fintype.card`, ...) comes from Mathlib.
import Mathlib

/-!
# BEEP with scalar challenges: the definitions of Section 3

Section 3 of the BEEP paper (`paper/main.typ`, "BEEP: Better Elimination of Pretenders") is
formalized in three files. Its main result is Theorem 3.4 (label `t:main_thm`, "For most `z ∈ Z`,
there are few DEEP-MCA-bad challenges `α ∈ F`").

* `BEEP/Scalar/Defs.lean` (this file): the definitions that the statements use. They are those
  of Sections 2.2, 2.3 and 3.1 of the paper, the number `N` and the sets `A_ctt`, `A_z` and
  `A_{z, b₁, b₂}` that the statements of Theorems 3.4 and 1.2 introduce, and one constraint that
  the paper does not name (`constraintZero`). It has no lemma, and its only proof is the line
  inside `constraintZero` that says that the zero polynomial has degree at most `2`.
* `BEEP/Scalar/Theorem.lean`: the statements, as in the paper: Theorem 3.4, Theorem 1.2 and
  Lemmas 3.7, 3.8 and 3.12. Every proof in it is one line, which calls a theorem of
  `BEEP/Scalar/Proof.lean`.
* `BEEP/Scalar/Proof.lean`: the proofs, with the lemmas of the paper and the definitions that
  only the proofs use.

To know what is proved, read this file and then `BEEP/Scalar/Theorem.lean`. There is no need to
read `BEEP/Scalar/Proof.lean`: Lean checks the proof of every statement of
`BEEP/Scalar/Theorem.lean` when it compiles that file, and `check.sh` verifies that none of these
statements depends on a missing proof or on an axiom other than the three standard ones, and that
they mention only objects defined in this file or in Mathlib.

"Scalar" refers to the folding challenge `α`, which is an element of `F`. In `BEEP/Affine`, the
formalization of Theorem 5.3, the challenge is a polynomial `σ + τ X`. The two formalizations do
not depend on each other. `BEEP/IOR`, the formalization of Theorem 4.6, builds on this one.

The numbers of theorems, lemmas and definitions are those of the PDF compiled from
`paper/main.typ` on December 16, 2026 (branch `samples-once-list-free`, commit `fa24506`), which
numbers them within sections; the labels do not change when the numbers do.

## Setting (Sections 2.2, 2.3 and 3.1 of the paper)

* `F` is a finite field with `q = |F|` elements.
* The positions of a word form a finite type `ι` with `n = |ι|` elements. The symbols of a word
  are in an `F`-vector space `A`, the alphabet, and a word is a function `ι → A`. Section 3 of
  the paper has `A = F`. The proof of Theorem 4.6 applies Theorem 3.4 to the interleaved codes
  `C^{≡ k/2^j}`, whose symbols are the columns, in `A = F^(k/2^j)` (see `BEEP/IOR`). Nothing in
  the definitions or in the proofs of Section 3 depends on the alphabet.
* A message is a function `κ → F`, for a finite type `κ` with `ℓ = |κ|` elements: the messages
  form the space `F^ℓ`. Section 3 of the paper has `κ = {1, ..., ℓ}`.
* The linear code `C ⊂ A^n` of dimension `ℓ` is given by its injective linear encoding map
  `Enc_C : F^ℓ → A^n` (Section 2.2), here `R.enc` (`R` collects the data that the paper fixes,
  see `Setup`). A codeword is represented by its message: `c : κ → F` stands for the
  codeword `Enc_C(c)`, whose entries are `R.enc c i`. The paper does the same when it applies the
  zero evader to a codeword (`φ_z(Enc_C(w)) := φ_z(w)`) and when it pairs a codeword with a
  vector (`⟨Enc_C(w), v⟩ := ⟨w, v⟩`), both in Section 3.1.
* A set `D ⊂ C^{≡2}` of pairs of codewords is then a set of pairs of messages,
  `D : Set ((κ → F) × (κ → F))`, and `(c₁, c₂) ∈ D` is written as in the paper. The
  set `C^{≡2}` of all the pairs of codewords is `R.allPairs`.
* Words are folded with the weights `θ₁(α) = a₁ + α d₁` and `θ₂(α) = a₂ + α d₂`, where
  `a₁ d₂ ≠ a₂ d₁`. The fold of `y₁, y₂` with the challenge `α ∈ F` is
  `y_α = θ₁(α) y₁ + θ₂(α) y₂` (`R.fold y₁ y₂ α`). The paper writes `u_α`, `v_α`, `b_α` and `c_α`
  for the folds of the two words, of the linear constraint weights, of the vectors `b₁, b₂` of a
  reply and of a pair of codewords.
* The zero evader is a family of linear maps `φ_z : F^ℓ → F^m`, indexed by a finite nonempty type
  `Z` (Definition 2.2), here `R.φ z`. A number `ε ≥ 0` is an error bound of the evader if every
  nonzero `v ∈ F^ℓ` has `Pr_z[φ_z(v) = 0] ≤ ε` (`R.IsErrorBound ε`).
* The proximity parameter `δ` is a real number, as in the paper: "a set `S` with
  `|S| ≥ (1 - δ) n`" is `(1 - δ) * Fintype.card ι ≤ S.card`, an inequality of real numbers. The
  definitions make sense for every real `δ`. The paper takes `δ ∈ (0, 1)`, and the theorems of
  `BEEP/Scalar/Theorem.lean` that bound a probability or a number of challenges assume `δ ≥ 0`.
* The agreement loss is an integer `s ≥ 0`, as in the paper. "A subset of `S` with at least
  `|S| - s` elements" is a set `S' ⊆ S` with `|S| ≤ |S'| + s`.

## Dictionary paper ↔ Lean

| paper (Sections 2 and 3 of `paper/main.typ`) | Lean |
|---|---|
| the alphabet of the code (`F` in Section 3, `F^(k/2^j)` for the codes of Section 4.1); the index set `{1, ..., ℓ}` of a message | `A`; `κ` |
| a word; a message | `u : ι → A`; `c : κ → F` |
| `Enc_C : F^ℓ → C`, linear and injective | `R.enc`, `R.enc_inj` |
| a codeword `c ∈ C` | its message `c : κ → F`; the entries of the codeword are `R.enc c i` |
| a set `D ⊂ C^{≡2}` of pairs of codewords; the set `C^{≡2}` | `D : Set ((κ → F) × (κ → F))`; `R.allPairs` |
| the weights `θ₁(α)`, `θ₂(α)`, with `a₁ d₂ ≠ a₂ d₁` | `R.θ₁ α`, `R.θ₂ α`, `R.det_ne` |
| the folds `u_α`, `v_α`, `b_α`, `c_α` | `R.fold u₁ u₂ α`, `R.fold ctt.v₁ ctt.v₂ α`, `R.fold ctt.b₁ ctt.b₂ α`, `R.fold c₁ c₂ α` |
| `(u₁, u₂)` agrees with the pair `(c₁, c₂)` on `S` | `R.Agrees u₁ u₂ c₁ c₂ S` |
| `(u₁, u₂)` has CA with `D` over `S`; up to `s` positions | `R.CA u₁ u₂ D S`; `R.CAUpTo u₁ u₂ D s S` |
| CA with `C` | CA with `D = R.allPairs` |
| the proximity parameter `δ`; the agreement loss `s` | `δ : ℝ`; `s : ℕ` |
| Definition 3.1: `c` is an `α`-pretender with respect to `u₁, u₂` and `D` | `R.IsPretender u₁ u₂ D δ s α c` |
| Definition 3.1: `α` is MCA-bad with respect to `D` | `R.MCABad u₁ u₂ D δ s α` |
| Definition 3.1: `C` has `δ`-MCA with respect to `D` with error `ε` (with agreement loss `s`) | `R.MCAError D δ s ε` |
| `C` has `δ`-MCA error `ε` (the standard notion) | `R.MCAError R.allPairs δ s ε` |
| the zero evader `(φ_z)_{z ∈ Z}` (Definition 2.2); `ε` is an error bound | `R.φ`; `R.IsErrorBound ε` |
| `⟨c, v⟩`, for a codeword `c` and `v ∈ F^ℓ` | `c ⬝ᵥ v` (the dot product of the message of `c` with `v`) |
| `θ₁(X)`, `θ₂(X)`; the polynomial `⟨c_X, v_X⟩` | `R.θX₁`, `R.θX₂`; `R.pairPoly c₁ c₂ v₁ v₂` |
| Definition 3.2: a constraint `ctt = (z, v₁, v₂, b₁, b₂, h)` | `ctt : R.Constraint`, with `ctt.z`, `ctt.v₁`, `ctt.v₂`, `ctt.b₁`, `ctt.b₂`, `ctt.h` and `ctt.hdeg` |
| the linear constraint weights `(v₁, v₂)`; the reply `(b₁, b₂, h)` | `ctt.v₁`, `ctt.v₂`; `ctt.b₁`, `ctt.b₂`, `ctt.h` |
| Definition 3.2: the constrained code `C^{≡2}_ctt` | `R.constrainedCode ctt` |
| Definition 3.3: `(α, c)` is consistent with `ctt` | `R.Consistent ctt α c` |
| Definition 3.3: `c` is a consistent `α`-pretender | `R.ConsistentPretender u₁ u₂ δ s ctt α c` |
| Definition 3.3: `α` is a DEEP-MCA-bad challenge with respect to `ctt` and `u₁, u₂` | `R.DeepMCABad u₁ u₂ δ s ctt α` |
| `A_ctt`, the set of the DEEP-MCA-bad challenges with respect to `ctt` and `u₁, u₂` | `R.deepBadChallenges u₁ u₂ δ s ctt` |
| `|A_z|` (the largest `|A_ctt|` over the constraints `ctt` with this `z`) | `R.maxDeepBad u₁ u₂ δ s z` |
| `N = max(2, 1 + δ n/(s + 1))` | `boundN n δ s` |
| the relative Hamming distance `Δ(w, w')` | `relDist w w'` |
| `C` is `(δ, L)`-list decodable | `R.ListDecodable δ L` |
| `x < Δ(C)` | `R.LtMinDist x` |
| `C^{≡2}` is `(δ, L_{≡2})`-list decodable | `R.ListDecodable₂ δ L₂` |
| `A_{z, b₁, b₂}` of Theorem 1.2 | `R.pretChallenges u₁ u₂ δ 0 z b₁ b₂` (Theorem 1.2 has no agreement loss; the definition allows any `s`) |
| the constraint `(z, 0, 0, b₁, b₂, 0)` | `R.constraintZero z b₁ b₂` |

The objects that only the proofs use (parameterized lines, the vector `U`, the sets `P` and
`T_z`, and the forms of the definitions above with an integer agreement threshold) are in
`BEEP/Scalar/Proof.lean`.
-/

/-!
## Reading guide for newcomers to Lean: the notation

This guide explains the notation of this file and of `BEEP/Scalar/Theorem.lean`. It follows the
one of `BEEP/Affine/Defs.lean`, with what is new here (linear maps, vectors). The guide of
`BEEP/Scalar/Proof.lean` explains how to read a proof.

**What Lean checks.** A Lean file is a list of definitions (`def`) and theorems (`theorem`). A
theorem is a statement followed by a proof, and Lean checks every step of the proof: no step is
left to the reader. The only way to leave a proof out is the keyword `sorry`, which Lean reports
with a warning and records as an axiom. The three files compile with no errors and no `sorry`, so
all their theorems are proved. The only axioms involved are
the three standard ones of Lean's logic (propositional extensionality, the axiom of choice, and
soundness of quotients), as the command `#print axioms BEEP.Scalar.Setup.main_thm` shows.

**Types.** `x : X` means "`x` is an element of `X`". Types play the role of sets: `ℕ` (the
natural numbers, starting at `0`), `ℝ` (the reals), `F` (our field), `F × F` (pairs), `ι → A`
(functions from `ι` to `A`, that is, words of length `n` with symbols in `A`), `κ → F` (messages),
`Fin k → F` (vectors of `F^k`), `F[X]` (polynomials with coefficients in `F`). Function
application is written without brackets:
`u₁ i` is `u₁(i)`, and `f a b` is `f(a, b)`. `fun x => e` is the function `x ↦ e`.

**Statements are types as well.** `Prop` is the type of statements, and a proof of a statement
`P` is an element `h : P`. So the hypothesis `(hab : a ≠ b)` reads "`hab` is a proof that
`a ≠ b`". Logical symbols: `∧` (and), `∨` (or), `¬` (not), `→` (implies), `↔` (iff), `∀ x, P x`,
`∃ x, P x`, `∀ x ∈ S, P x`, `∃ x ∈ S, P x`, and `a ≠ b` for `¬ (a = b)`.

**Arguments.** In `def f {X : Type*} [Field X] (x : X) ...`:
* `(x : X)` is an explicit argument, written whenever `f` is used;
* `{X : Type*}` is an implicit argument, which Lean infers from the other arguments;
* `[Field X]` says that `X` carries a field structure; Lean finds it automatically.
`Type*` means "some type": read it as "some set". A `variable` line declares arguments once,
for all the definitions and theorems that follow it and use them. `(ε₁ := e)` passes an implicit
argument by name, when Lean cannot infer it.

**Structures.** A `structure` is a record with named fields. `Setup F A κ ι Z` below has the
fields `m`, `enc`, `enc_inj`, `a₁`, `d₁`, `a₂`, `d₂`, `det_ne` and `φ`, and for
`R : Setup F A κ ι Z` they are written `R.m`, `R.enc`, `R.φ`, ... Definitions in the namespace
`Setup` are also written
with a dot: `R.fold u₁ u₂ α` is `Setup.fold R u₁ u₂ α`. A field may be a proof: a constraint
`ctt : R.Constraint` has the fields `ctt.z`, `ctt.v₁`, `ctt.v₂`, `ctt.b₁`, `ctt.b₂`, `ctt.h` and
`ctt.hdeg`, the last one being a proof that `ctt.h` has degree at most `2`.

**Finite sets.** `Finset X` is the type of finite subsets of `X`.
* `univ` is the whole of a finite type `X`, and `Fintype.card X` is its number of elements;
* `U.filter P`, or `univ.filter fun x => P x`, is the set `{x ∈ U | P x}`;
* `U.card` is the number of elements of `U`; `∑ x ∈ U, f x` and `∑ x : X, f x` are sums;
* `U ∩ V`, `U ∪ V`, `U ⊆ V` as usual; `insert a U` is `{a} ∪ U`; `U.erase a` is `U` minus `{a}`;
  `U ×ˢ V` is the cartesian product; `Uᶜ` is the complement of `U` in `X`; `U.image f` is the
  set of the `f x` with `x ∈ U`; `U.biUnion T` is the union of the sets `T x` with `x ∈ U`;
* `F × F × F` means `F × (F × F)`, so the entries of a triple `t` are `t.1`, `t.2.1`, `t.2.2`.

**Sets and subtypes.** `Set X` is the type of all subsets of `X`, finite or not (a `Finset` can
be counted, a `Set` cannot). `x ∈ D`, `D ⊆ D'` are as usual, `{x | P x}` is the set of the `x`
with the property `P`, and `Set.univ` is the whole of `X`. The entries of a pair `c` are `c.1`
and `c.2`. `{x : X // P x}` is the type of the elements `x` of `X` with the property `P`; an
element `y` of it consists of an element `y.1` of `X` and a proof `y.2` of `P y.1`.

**Linear algebra.** `α • v` is the scalar multiple of the vector `v` by `α ∈ F` (for `v ∈ F` it
is the product `α * v`). `α⁻¹` is the inverse in `F` (Lean sets `0⁻¹ = 0`). `V →ₗ[F] W` is the
type of `F`-linear maps from `V` to `W`; such a map `f` satisfies `f (v + w) = f v + f w`
(`map_add`), `f (v - w) = f v - f w` (`map_sub`) and `f (a • v) = a • f v` (`map_smul`). Vectors
of `F^k` are functions `Fin k → F`, added and scaled entry by entry (`Pi.add_apply`,
`Pi.smul_apply`); so are the messages `κ → F` and the words `ι → A`. `c ⬝ᵥ v` is the dot product
`∑ j, c j * v j` of two vectors with the same index set (here, two functions `κ → F`).

**Polynomials.** `F[X]` is the ring of polynomials in one variable over `F` (Mathlib's
`Polynomial F`). `X` is the variable and `C a` is the constant polynomial `a`, so `C a + C d * X`
is the polynomial `a + d X`. `h.eval α` is the value `h(α)`, and `h.natDegree` is the degree of
`h` as a natural number (it is `0` for the zero polynomial).

**Numbers.** On `ℕ`, subtraction is truncated: `3 - 5 = 0`, and division is rounded down:
`7 / 2 = 3`. `(n : ℝ)`, displayed `↑n`, is the natural number `n` viewed as a real number.
`⌈y⌉₊` is the least natural number `≥ y`, and `⌊y⌋₊` is the largest natural number `≤ y` (for
`y ≥ 0`). `max x y` is the larger of `x` and `y`. `⨆ p, f p` is the supremum of the numbers
`f p`; in `maxDeepBad` these are natural numbers that are at most `|F|`, so it is their maximum.

**Reading interactively.** In VS Code with the Lean 4 extension, hovering over a name shows its
statement or its definition, and a click with the `Ctrl` key (`Cmd` on a Mac) opens the place
where it is defined.

**Plan.** The first two definitions are numbers: the relative Hamming distance (`relDist`) and
the number `N` of Theorem 3.4 (`boundN`). `Setup` collects the data of Sections 2.2, 2.3 and 3.1,
and after it come the weights, the fold and the set `C^{≡2}` (`allPairs`). The section `MCA` has
Definition 3.1 (`Agrees`, `CA`, `CAUpTo`, `IsPretender`, `MCABad`, `MCAError`). Then come
Definition 3.2 (`pairPoly`, `Constraint`, `constraintZero`, `constrainedCode`) and, in the section
`DeepMCABad`, Definition 3.3 (`Consistent`, `ConsistentPretender`, `DeepMCABad`), the set `A_ctt`
(`deepBadChallenges`), the number `|A_z|` (`maxDeepBad`) and the set `A_{z, b₁, b₂}` of
Theorem 1.2 (`pretChallenges`). The last section has the hypotheses on the code and on the zero
evader (`ListDecodable`, `LtMinDist`, `ListDecodable₂`, `IsErrorBound`).
-/

-- `open Finset` lets us write `univ`, `filter`, `card`, ... instead of `Finset.univ`,
-- `Finset.filter`, `Finset.card`, ... (Mathlib's library on finite sets), and `open Polynomial`
-- lets us write `F[X]`, `X` and `C` for `Polynomial F`, `Polynomial.X` and `Polynomial.C`.
open Finset Polynomial

-- From here to the end of the file, definitions may use non-constructive ingredients (classical
-- logic in `deepBadChallenges`, real numbers in `relDist`), so Lean does not try to compile them
-- into executable code.
noncomputable section

-- All names defined below get the prefix `BEEP.Scalar.` (e.g. `BEEP.Scalar.Setup.IsPretender`),
-- so that they cannot clash with names in Mathlib or in `BEEP/Affine`. The namespace is closed by
-- `end BEEP.Scalar` at the end of the file.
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

/-! ### Two numbers: the relative Hamming distance, and the `N` of Theorem 3.4 -/

/-- The relative Hamming distance `Δ(w, w')` of two words (Section 2.2): the number of positions
where they differ, divided by the block length `n`. The symbols of the words may be in any set:
the alphabet of the code for the words of `C`, and the pairs of symbols for the words of
`C^{≡2}`. -/
def relDist {A : Type*} (w w' : ι → A) : ℝ :=
  ((univ.filter fun i => w i ≠ w' i).card : ℝ) / Fintype.card ι

/-- The number `N = max(2, 1 + δ n/(s + 1))` of Theorem 3.4, where `n` is the block length, `δ`
the proximity parameter and `s` the agreement loss. -/
def boundN (n : ℕ) (δ : ℝ) (s : ℕ) : ℝ := max 2 (1 + δ * n / (s + 1))

/-! ### The setting of Sections 2.2, 2.3 and 3.1 -/

/-- The data that the paper fixes in Sections 2.2, 2.3 and 3.1: the code (through its encoding
map), the weights of the fold, and the zero evader. `A` is the alphabet of the code, an
`F`-vector space, and `κ` is the finite set that indexes a message, so that `F^ℓ` is `κ → F`
and a word is a function `ι → A`. -/
structure Setup (F : Type*) [Field F] (A : Type*) [AddCommGroup A] [Module F A] (κ : Type*)
    (ι : Type*) (Z : Type*) where
  /-- the number `m` of entries of an output of the zero evader -/
  m : ℕ
  /-- the linear encoding map `Enc_C : F^ℓ → A^n`, whose image is the code `C` -/
  enc : (κ → F) →ₗ[F] (ι → A)
  /-- the encoding map is injective -/
  enc_inj : Function.Injective enc
  /-- the constant term of the weight `θ₁(α) = a₁ + α d₁` -/
  a₁ : F
  /-- the coefficient of `α` in `θ₁(α) = a₁ + α d₁` -/
  d₁ : F
  /-- the constant term of the weight `θ₂(α) = a₂ + α d₂` -/
  a₂ : F
  /-- the coefficient of `α` in `θ₂(α) = a₂ + α d₂` -/
  d₂ : F
  /-- the assumption `a₁ d₂ ≠ a₂ d₁` of Section 3.1 -/
  det_ne : a₁ * d₂ ≠ a₂ * d₁
  /-- the zero evader: for every `z ∈ Z`, a linear map `φ_z : F^ℓ → F^m` -/
  φ : Z → (κ → F) →ₗ[F] (Fin m → F)

namespace Setup

-- `R` is the data of the setting. Every definition and theorem below that mentions `R` takes it
-- as its first explicit argument, written with a dot: `R.fold`, `R.IsPretender`, ...
variable (R : Setup F A κ ι Z)

/-- The weight `θ₁(α) = a₁ + α d₁`. -/
def θ₁ (α : F) : F := R.a₁ + α * R.d₁

/-- The weight `θ₂(α) = a₂ + α d₂`. -/
def θ₂ (α : F) : F := R.a₂ + α * R.d₂

/-- The fold `y_α = θ₁(α) · y₁ + θ₂(α) · y₂` of two vectors with the challenge `α`. For two words
`u₁, u₂` it is the word `u_α`, whose `i`-th entry is `θ₁(α) u₁(i) + θ₂(α) u₂(i)`. For the linear
constraint weights `v₁, v₂`, for the vectors `b₁, b₂` of a reply and for a pair of codewords
`c₁, c₂` (given by their messages) it is the paper's `v_α`, `b_α` and `c_α`. -/
-- (`V` is any `F`-vector space: an abelian group with a scalar multiplication by `F`. Here it is
-- `ι → A` (words), `κ → F` (messages and linear constraint weights) or `Fin R.m → F`.)
def fold {V : Type*} [AddCommGroup V] [Module F V] (y₁ y₂ : V) (α : F) : V :=
  R.θ₁ α • y₁ + R.θ₂ α • y₂

/-- The polynomial `θ₁(X) = a₁ + d₁ X`: the weight `θ₁(α)` with the variable `X` in place of
`α`. -/
def θX₁ : F[X] := C R.a₁ + C R.d₁ * X

/-- The polynomial `θ₂(X) = a₂ + d₂ X`. -/
def θX₂ : F[X] := C R.a₂ + C R.d₂ * X

/-- The interleaved code `C^{≡2}`, as a set of pairs of codewords: the set of all the pairs. With
`D` equal to this set, the notions of the section `MCA` below are the standard ones: "Correlated
Agreement with `C`", "MCA-bad" and "`δ`-MCA error". -/
-- (A pair of codewords is given by a pair of messages, and every pair of messages gives a pair of
-- codewords. So the set of all the pairs of codewords is the set of all the pairs of messages.)
def allPairs (_R : Setup F A κ ι Z) : Set ((κ → F) × (κ → F)) := Set.univ

/-! ### Correlated Agreement, pretenders and Mutual Correlated Agreement (Definition 3.1) -/

section MCA

-- In this section `u₁ u₂` are the two words, `D` is a set of pairs of codewords, `δ` is the
-- proximity parameter and `s` is the agreement loss. Round brackets make them explicit arguments.
-- A definition takes only those that it mentions.
variable (u₁ u₂ : ι → A) (D : Set ((κ → F) × (κ → F))) (δ : ℝ) (s : ℕ)

/-- `(u₁, u₂)` agrees with the pair of codewords `(c₁, c₂)` on `S`: `u₁` agrees with `c₁` on `S`
and `u₂` agrees with `c₂` on `S`. -/
-- (The codewords are given by their messages `c₁ c₂`, as everywhere in these files.)
def Agrees (c₁ c₂ : κ → F) (S : Finset ι) : Prop :=
  ∀ i ∈ S, u₁ i = R.enc c₁ i ∧ u₂ i = R.enc c₂ i

/-- `(u₁, u₂)` has Correlated Agreement with `D` over `S`: there exists a pair `(c₁, c₂) ∈ D` such
that `(u₁, u₂)` agrees with it on `S`. With `D = C^{≡2}` (`R.allPairs`) this is Correlated
Agreement with `C`. -/
def CA (S : Finset ι) : Prop :=
  ∃ c₁ c₂ : κ → F, (c₁, c₂) ∈ D ∧ R.Agrees u₁ u₂ c₁ c₂ S

/-- `(u₁, u₂)` has Correlated Agreement with `D` over `S` up to `s` positions: it has Correlated
Agreement with `D` over some set `S' ⊆ S` with `|S'| ≥ |S| - s`. With `s = 0` this is Correlated
Agreement over `S`. -/
-- (`|S'| ≥ |S| - s` is written `|S| ≤ |S'| + s`, which avoids the truncated subtraction of `ℕ`.)
def CAUpTo (S : Finset ι) : Prop :=
  ∃ S' : Finset ι, S' ⊆ S ∧ S.card ≤ S'.card + s ∧ R.CA u₁ u₂ D S'

/-- **Definition 3.1, pretenders.** The codeword `c ∈ C` is an `α`-pretender with respect to
`u₁, u₂` and `D`: `c` agrees with the fold `u_α` on a set `S` with `|S| ≥ (1 - δ) n` over which
`(u₁, u₂)` does not have Correlated Agreement with `D` up to `s` positions. -/
def IsPretender (α : F) (c : κ → F) : Prop :=
  ∃ S : Finset ι, (1 - δ) * Fintype.card ι ≤ S.card ∧
    (∀ i ∈ S, R.enc c i = R.fold u₁ u₂ α i) ∧ ¬ R.CAUpTo u₁ u₂ D s S

/-- **Definition 3.1, MCA-bad elements.** `α` is MCA-bad with respect to `D`: there exists an
`α`-pretender with respect to `u₁, u₂` and `D`. -/
def MCABad (α : F) : Prop := ∃ c : κ → F, R.IsPretender u₁ u₂ D δ s α c

/-- **Definition 3.1, the MCA error.** `C` has `δ`-MCA with respect to `D` (for the weights
`θ₁, θ₂`, and with agreement loss `s`) with error `ε`: any two words have at most `ε |F|` elements
that are MCA-bad with respect to `D`. With `D = C^{≡2}` (`R.allPairs`) this is the standard
notion, "`C` has `δ`-MCA error `ε`". -/
-- (This definition is about all pairs of words, so `u₁ u₂` are not among its arguments.)
def MCAError (ε : ℝ) : Prop :=
  ∀ w₁ w₂ : ι → A,
    ((univ.filter fun α : F => R.MCABad w₁ w₂ D δ s α).card : ℝ) ≤ ε * Fintype.card F

end MCA

/-! ### Constraints and constrained codes (Definition 3.2) -/

/-- The polynomial `⟨c_X, v_X⟩` of a pair of codewords `(c₁, c₂)` and linear constraint weights
`v₁, v₂` (Section 3.1), where `c_X = θ₁(X) c₁ + θ₂(X) c₂` and `v_X = θ₁(X) v₁ + θ₂(X) v₂`. Written
out, it is `∑_{i, j ∈ {1, 2}} θ_i(X) θ_j(X) ⟨c_i, v_j⟩`, and this is how we define it. It has
degree at most `2`, and its value at `α` is `⟨c_α, v_α⟩` (`pairPoly_natDegree_le` and
`eval_pairPoly` in `BEEP/Scalar/Theorem.lean`). -/
def pairPoly (c₁ c₂ v₁ v₂ : κ → F) : F[X] :=
  R.θX₁ * R.θX₁ * C (c₁ ⬝ᵥ v₁) + R.θX₁ * R.θX₂ * C (c₁ ⬝ᵥ v₂) +
    R.θX₂ * R.θX₁ * C (c₂ ⬝ᵥ v₁) + R.θX₂ * R.θX₂ * C (c₂ ⬝ᵥ v₂)

/-- **Definition 3.2, constraints.** A constraint `ctt = (z, v₁, v₂, b₁, b₂, h)`: an element
`z ∈ Z`, linear constraint weights `v₁, v₂ ∈ F^ℓ`, and a reply `(b₁, b₂, h)`, that is, two vectors
`b₁, b₂ ∈ F^m` and a polynomial `h ∈ F[X]` of degree at most `2`. For an honest prover, `b₁, b₂`
are the values `φ_z(c₁), φ_z(c₂)` of the zero evader at two codewords, and `h` is the polynomial
`⟨c_X, v_X⟩` of a sumcheck round. -/
structure Constraint (R : Setup F A κ ι Z) where
  /-- the element `z ∈ Z` -/
  z : Z
  /-- the first vector `v₁ ∈ F^ℓ` of the linear constraint weights -/
  v₁ : κ → F
  /-- the second vector `v₂ ∈ F^ℓ` of the linear constraint weights -/
  v₂ : κ → F
  /-- the vector `b₁ ∈ F^m` of the reply -/
  b₁ : Fin R.m → F
  /-- the vector `b₂ ∈ F^m` of the reply -/
  b₂ : Fin R.m → F
  /-- the polynomial `h` of the reply -/
  h : F[X]
  /-- `h` has degree at most `2` -/
  hdeg : h.natDegree ≤ 2

/-- The constraint `(z, 0, 0, b₁, b₂, 0)`: the linear constraint weights are zero, and the
polynomial of the reply is the zero polynomial. The folding challenges of Theorem 1.2 are
DEEP-MCA-bad challenges with respect to this constraint (`pretChallenges_subset` in
`BEEP/Scalar/Theorem.lean`). -/
def constraintZero (z : Z) (b₁ b₂ : Fin R.m → F) : R.Constraint where
  z := z
  v₁ := 0
  v₂ := 0
  b₁ := b₁
  b₂ := b₂
  h := 0
  -- The zero polynomial has degree `0` (`natDegree_zero`), and `0 ≤ 2`.
  hdeg := natDegree_zero.le.trans (Nat.zero_le 2)

/-- **Definition 3.2, the constrained code.** The set `C^{≡2}_ctt` of the pairs of codewords
`(c₁, c₂)` with `φ_z(c₁) = b₁`, `φ_z(c₂) = b₂` and `⟨c_X, v_X⟩ = h(X)`. The last one is an
equality of polynomials in `F[X]`, not of their values at the elements of `F`. -/
-- (`{c | P c}` is the set of the pairs `c` with the property `P`, and `c.1`, `c.2` are the two
-- entries of the pair `c`.)
def constrainedCode (ctt : R.Constraint) : Set ((κ → F) × (κ → F)) :=
  {c | R.φ ctt.z c.1 = ctt.b₁ ∧ R.φ ctt.z c.2 = ctt.b₂ ∧
    R.pairPoly c.1 c.2 ctt.v₁ ctt.v₂ = ctt.h}

/-! ### Consistency, consistent pretenders and DEEP-MCA-bad challenges (Definition 3.3) -/

section DeepMCABad

-- In this section `u₁ u₂` are the two words, `δ` is the proximity parameter and `s` is the
-- agreement loss.
variable (u₁ u₂ : ι → A) (δ : ℝ) (s : ℕ)

/-- **Definition 3.3, consistency.** `(α, c)` is consistent with the constraint
`ctt = (z, v₁, v₂, b₁, b₂, h)`: `φ_z(c) = b_α` and `⟨c, v_α⟩ = h(α)`. -/
def Consistent (ctt : R.Constraint) (α : F) (c : κ → F) : Prop :=
  R.φ ctt.z c = R.fold ctt.b₁ ctt.b₂ α ∧ c ⬝ᵥ R.fold ctt.v₁ ctt.v₂ α = ctt.h.eval α

/-- **Definition 3.3, consistent pretenders.** The codeword `c` is a consistent `α`-pretender
(with respect to the constraint `ctt` and `u₁, u₂`): it is an `α`-pretender with respect to
`u₁, u₂` and the constrained code `C^{≡2}_ctt`, and `(α, c)` is consistent with `ctt`. -/
def ConsistentPretender (ctt : R.Constraint) (α : F) (c : κ → F) : Prop :=
  R.IsPretender u₁ u₂ (R.constrainedCode ctt) δ s α c ∧ R.Consistent ctt α c

/-- **Definition 3.3, DEEP-MCA-bad challenges.** `α` is a DEEP-MCA-bad challenge (with respect to
the constraint `ctt` and `u₁, u₂`): `α` is MCA-bad with respect to the constrained code
`C^{≡2}_ctt`, and there is a consistent `α`-pretender. -/
-- (The first condition follows from the second one: a consistent `α`-pretender is an
-- `α`-pretender with respect to `C^{≡2}_ctt`. See `deepMCABad_iff` in
-- `BEEP/Scalar/Theorem.lean`. We keep both, as the paper does.)
def DeepMCABad (ctt : R.Constraint) (α : F) : Prop :=
  R.MCABad u₁ u₂ (R.constrainedCode ctt) δ s α ∧
    ∃ c : κ → F, R.ConsistentPretender u₁ u₂ δ s ctt α c

/-- The set `A_ctt` of Theorem 3.4: the DEEP-MCA-bad challenges with respect to the constraint
`ctt` and `u₁, u₂`. -/
def deepBadChallenges (ctt : R.Constraint) : Finset F :=
  univ.filter fun α => R.DeepMCABad u₁ u₂ δ s ctt α

/-- `|A_z|` of Theorem 3.4: the largest size of a set `A_ctt`, over the constraints `ctt` whose
first entry is `z`. (The paper lets `A_z` be one of these sets of maximal size.) -/
-- `{ctt : R.Constraint // ctt.z = z}` is the type of the constraints `ctt` with `ctt.z = z`, and
-- `⨆ ctt, f ctt` is the supremum of the numbers `f ctt` over its elements. These numbers are at
-- most `|F|`, so the supremum is their maximum. `le_maxDeepBad_iff` in
-- `BEEP/Scalar/Theorem.lean` says what `t ≤ maxDeepBad z` means without this symbol: some
-- constraint with this `z` has at least `t` DEEP-MCA-bad challenges.
def maxDeepBad (z : Z) : ℕ :=
  ⨆ ctt : {ctt : R.Constraint // ctt.z = z}, (R.deepBadChallenges u₁ u₂ δ s ctt.1).card

/-- The set `A_{z, b₁, b₂}` of Theorem 1.2 (the informal version of Theorem 3.4 in the
introduction): the elements `α` that are MCA-bad (with respect to `C^{≡2}`, the standard notion)
and such that some `α`-pretender `c` has `φ_z(c) = b_α`. These are DEEP-MCA-bad challenges, see
`pretChallenges_subset` in `BEEP/Scalar/Theorem.lean`. -/
-- (Theorem 1.2 has no agreement loss: its set is the one with `s = 0`, and this is how
-- `main_thm_informal` uses the definition. The first condition follows from the second, by the
-- definition of `MCABad`; we keep both, as the paper does.)
def pretChallenges (z : Z) (b₁ b₂ : Fin R.m → F) : Finset F :=
  univ.filter fun α => R.MCABad u₁ u₂ R.allPairs δ s α ∧
    ∃ c, R.IsPretender u₁ u₂ R.allPairs δ s α c ∧ R.φ z c = R.fold b₁ b₂ α

end DeepMCABad

/-! ### The hypotheses on the code and on the zero evader (Sections 2.2 and 2.3) -/

/-- `C` is `(δ, L)`-list decodable (Section 2.2): every word `w` has at most `L` codewords of `C`
at relative Hamming distance at most `δ`. -/
-- (The codewords are counted through their messages. This is the same number, since the encoding
-- map is injective.)
def ListDecodable (δ : ℝ) (L : ℕ) : Prop :=
  ∀ w : ι → A, (univ.filter fun c : κ → F => relDist (R.enc c) w ≤ δ).card ≤ L

/-- `x < Δ(C)`, where `Δ(C)` is the relative minimum distance of `C` (Section 2.2): any two
distinct codewords are at relative Hamming distance larger than `x`. With `x = δ + s/n` it is the
assumption `δ + s/n < Δ(C)` of the second part of Theorem 3.4. -/
-- (`Δ(C)` is the minimum of these distances. We do not define it as a number: this would need a
-- convention for a code with a single codeword.)
def LtMinDist (x : ℝ) : Prop :=
  ∀ c c' : κ → F, c ≠ c' → x < relDist (R.enc c) (R.enc c')

/-- The interleaved code `C^{≡2} ⊂ (A²)^n` is `(δ, L₂)`-list decodable (Section 2.2): every pair
of words `(w₁, w₂)`, seen as a word with symbols in `A × A`, has at most `L₂` pairs of codewords
at relative Hamming distance at most `δ`. A position counts in this distance when the two pairs
differ there in at least one of their two entries. With `δ + s/n` in place of `δ` it is the
assumption "`C^{≡2}` is `(δ + s/n, L_{≡2})`-list decodable" of the second part of Theorem 3.4. -/
def ListDecodable₂ (δ : ℝ) (L₂ : ℕ) : Prop :=
  ∀ w₁ w₂ : ι → A, (univ.filter fun c : (κ → F) × (κ → F) =>
    relDist (fun i => (R.enc c.1 i, R.enc c.2 i)) (fun i => (w₁ i, w₂ i)) ≤ δ).card ≤ L₂

/-- **Definition 2.2.** `ε` is an error bound of the zero evader: `ε ≥ 0`, and for every nonzero
`v ∈ F^ℓ`, `Pr_z[φ_z(v) = 0] ≤ ε`. The probability is the number of such `z` divided by `|Z|`. -/
-- (The paper takes `ε ∈ [0, 1]`; the bound `ε ≤ 1` is not needed.)
def IsErrorBound (ε : ℝ) : Prop :=
  0 ≤ ε ∧ ∀ v : κ → F, v ≠ 0 →
    ((univ.filter fun z : Z => R.φ z v = 0).card : ℝ) / Fintype.card Z ≤ ε

end Setup

end BEEP.Scalar
