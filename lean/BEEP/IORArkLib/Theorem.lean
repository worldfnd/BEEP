-- [AI-drafted (claude-fable-5-2), 2026-12-22, at the author's request, which was to write a
-- version of the formalization of the BEEP IOR that uses ArkLib, as an alternative to the
-- definitions of Section 2.4 that `BEEP/Fold/Defs.lean` formalizes itself: the statements.
-- Theorem 4.6 is the one of `BEEP/Fold/Theorem.lean`, with the same hypotheses, and its
-- conclusions are ArkLib's notions of perfect completeness, of round-by-round knowledge soundness
-- and of knowledge soundness. ArkLib is the one of `lakefile.toml` (commit `1cc8962`). Please
-- review the statements against `BEEP/Fold/Theorem.lean` and against ArkLib's definitions.]
-- [AI-revised (claude-fable-5-2), 2026-12-22, later, after a read of the first version by a
-- separate agent: the statements `..._knowledgeSoundnessWith_..._of_isExtractor` and
-- `knowledgeSoundnessWith_of_forall_rbrErrors` are new (knowledge soundness for the extractors
-- of the paper's proof), and the documentation says what the statements without a named
-- extractor amount to, and that ArkLib's theorems used here are about guarded verifiers.]
-- [AI-revised (claude-fable-5-2), 2026-12-22, later still, after a read of the added parts by
-- a second separate agent: comments only (which statements name no extractor, what ArkLib's
-- theorems ask besides, the assumptions that the types of the output statement are nonempty);
-- please review]
-- [AI-revised (claude-fable-5-2), 2026-12-22, after the author renamed the folder `BEEP/Fold` to
-- `BEEP/IOR` (commit `452e687`): the namespace that is opened (`BEEP.IOR`; it was `BEEP.Fold`)
-- and the comments below have the new names. No statement changed. The entries above keep the
-- name of that day; please review]
-- [AI-revised (claude-fable-5-2), 2026-12-22, later, at the author's request, which was to make
-- this folder self-contained, with in `Defs.lean` only what the statements of the main theorem
-- need and the rest in `Proof.lean`. The 27 statements of Theorem 4.6 are unchanged; their
-- proofs now call the theorems `..._proof` of `BEEP/IORArkLib/Proof.lean` in the place of the
-- statements of `BEEP/IOR/Theorem.lean`, which is no longer imported, and the documentation of
-- seven of them no longer points to that file. Ten general statements are no longer here: the
-- transfer theorems, the theorems on knowledge soundness, the composition for completeness and
-- the two statements in the interaction layer. Their hypotheses are Definitions 2.9 and 2.12 as
-- the paper states them, which are not in `Defs.lean` any more; they are the theorems
-- `..._proof` of `BEEP/IORArkLib/Proof.lean`. New here, copied from `BEEP/IOR/Theorem.lean`
-- (AI-drafted 2026-12-16, AI-revised 2026-12-18): the three statements that the extractors of
-- the paper's proof exist, and the ten reading aids; please review]
-- [AI-revised (claude-fable-5-2), 2026-12-22, later still, after the author found that the
-- definitions and the statements of this folder were long to review, and asked whether so many
-- definitions are needed. This file now has three statements: Theorem 4.6 for Construction 4.3
-- with its three first rounds (completeness, and the two parts on round-by-round knowledge
-- soundness). The 43 other statements (the two special cases of the last paragraph of the
-- theorem, the statements that name the extractor, the existence of these extractors,
-- knowledge soundness, the composition and the reading aids) are now in
-- `BEEP/IORArkLib/Extra/Theorem.lean`, with their text unchanged. The module documentation is
-- cut to what is about the three statements, and its list of differences is renumbered. A
-- separate agent then read the comments of this file, and five passages were corrected. No
-- statement changed; please review]

-- A line starting with `--` is a comment, which Lean ignores. The text between `/--` and `-/`
-- before a theorem says in words what the theorem states.

-- Load the proofs, and with them the definitions of this folder, `BEEP/Scalar` and ArkLib.
import BEEP.IORArkLib.Proof

/-!
# The BEEP IOR with ArkLib's definitions: Theorem 4.6

The statement of Theorem 4.6 of the BEEP paper (`paper/main.typ`, Section 4.1, label
`t:beep_soundness`, "Completeness and round-by-round knowledge soundness of Construction 4.3"),
with ArkLib's definitions of completeness and of round-by-round knowledge soundness, about the
objects defined in `BEEP/IORArkLib/Defs.lean` and `BEEP/Scalar/Defs.lean`. Read those two files
first.

**This file has three theorems,** for Construction 4.3 with its three first rounds, the
protocol `P.beepSwitch encHat Q J`: completeness, and the two parts of the theorem on
round-by-round knowledge soundness. The 43 other statements of this folder are in
`BEEP/IORArkLib/Extra/Theorem.lean`: the two special cases of the last paragraph of the
theorem, six more statements for Construction 4.3 (the two parts for the extractors of the
paper's proof, and ArkLib's knowledge soundness), the existence of these extractors, the
composition of two verifiers, and reading aids. None of them is needed to know what the three
theorems below say.

Every proof in this file is a single term: a theorem of `BEEP/IORArkLib/Proof.lean` which says
that a definition of the paper gives ArkLib's (`perfectCompleteness_of_complete_proof`,
`rbrKnowledgeSoundness_of_rbrKnowledgeSound_proof`), applied to the theorem of that file for
the paper's definition (`P.beepSwitch_complete_proof`, `P.beepSwitch_rbr_proof`,
`P.beepSwitch_rbr_mca_proof`). Lean checks these proofs when it compiles this file, and
`lean/check-arklib.sh` verifies that no statement below mentions a definition of
`BEEP/IORArkLib/Proof.lean` or of `BEEP/IORArkLib/Extra/Defs.lean`, and that none depends on
`sorry` or on an axiom other than the three standard ones (`propext`, `Classical.choice`,
`Quot.sound`). So the statements below are proved, and to know what they say it is enough to
read this file, the two files of definitions (`BEEP/IORArkLib/Defs.lean`,
`BEEP/Scalar/Defs.lean`) and ArkLib's definitions.

The numbers of theorems and definitions are those of the PDF compiled from `paper/main.typ` on
December 18, 2026 (branch `samples-once-list-free`, commit `c77ddc0`); the notes at the end of
`BEEP/IORArkLib/Defs.lean` have the later numbers.

## The statements

All the names below are in the namespace `BEEP.IORArkLib`. Those written `P.x` are in
`BEEP.IORArkLib.Setup`. Everywhere, `oSpec` is the oracle that ArkLib's prover and verifier
share, `init` draws its first state and `impl` answers its queries. BEEP uses no such oracle,
and the statements hold for every `oSpec`, `init` and `impl`.

`P` is the data that Section 4.1 fixes (the code `C`, the number `r = log k` of folds, a chain
of zero evaders), and `P.beepSwitch encHat Q J` is Construction 4.3, for the code `Ĉ` with the
encoding map `encHat`, with `Q` queries, for instances with `J` linear constraints.

**Theorem 4.6.** Let `s ≥ 0` be an agreement loss, let `δ ≥ 0`, and let
`δ_j = δ + (r - j) s/n` for `j ∈ {0, ..., r}`. For each `j ∈ {0, ..., r}` let `C_j` be
`(δ_j, L_j)`-list decodable and let `ε_j` be an error bound of the zero evader of level `j` of
the chain. For each `j ∈ [r]` let `N_j = max(2, 1 + δ_j n/(s + 1))`, and let `t_j ≥ N_j + 1` be
an integer. For each `j ∈ {2, ..., r}` let `p_j > 0`. Let `δ̂ ≤ 1`.

* `beepSwitch_perfectCompleteness`: Construction 4.3, as an ArkLib reduction, is perfectly
  complete from `R_Ĉ` to `R_C`.
* `beepSwitch_rbrKnowledgeSoundness` (the first part): the verifier of Construction 4.3, as an
  ArkLib verifier, has round-by-round knowledge soundness from the relaxed relation `R_Ĉ^δ̂` to
  the relaxed relation `R_C^δ`. The error of Round 1 is `κ_pin + κ_sample`, the error of Round 2
  is `κ_query`, the error of Round 3 is `κ_batch`, and the error of Round `i + 3`, the fold to
  level `i ∈ [r]`, is `κ_fold,i`, where
  `κ_pin = L_0² ε_0 / 2`, `κ_sample = ∑_{j ∈ [r]} ε_j^DEEP / p_j^(j-1)`,
  `κ_query = (1 - δ̂)^Q`, `κ_batch = 1/|F|`,
  `κ_fold,i = (t_i - 1)/|F| + ∑_{j=i+1}^r (⌈p_j |F|⌉ - 1)/|F|` and
  `ε_j^DEEP = (|F| L_j)³ ε_j / (t_j (t_j - 1) (t_j - N_j))`.
* `beepSwitch_rbrKnowledgeSoundness_mca` (the second part): if moreover `δ_0 < Δ(C)` and `C_j`
  has `δ_j`-MCA error `ε_MCA,j` with agreement loss `s` for each `j ∈ [r]`, then the same holds
  with `ε_j^DEEP = (ε_MCA,j |F| L_j)³ ε_j / (t_j (t_j - 1) (t_j - N_j))` and
  `κ_fold,i = (t_i - 1 + 2 L_{i-1})/|F| + ∑_{j=i+1}^r (⌈p_j |F|⌉ - 1)/|F|`.

## How the statements are written

* `|F|` and `n` are `Fintype.card F` and `Fintype.card ι`.
* The parameters indexed by `j` are functions on the natural numbers: `L j`, `ε j`, `εM j`,
  `t j`, `p j`. A hypothesis is asked only for the `j` that the theorem names: for instance
  `hL : ∀ j, j ≤ P.r → ...` is "for each `j ∈ {0, ..., r}`", and
  `ht : ∀ j, 1 ≤ j → j ≤ P.r → ...` is "for each `j ∈ [r]`".
* "`C_j` is `(δ_j, L_j)`-list decodable" is `(P.code j).ListDecodable (P.δAt δ s j) (L j)`, where
  the distance counts the columns in which two words of `C_j` differ. "`ε_j` is an error bound of
  the zero evader of level `j`" is `(P.code j).IsErrorBound (ε j)`. "`C_j` has `δ_j`-MCA error
  `ε_MCA,j`" is `(P.code j).MCAError (P.code j).allPairs (P.δAt δ s j) s (εM j)`, with the
  agreement loss `s`; an error without agreement loss is also such an error
  (`Scalar.Setup.mcaError_of_zero`, in `BEEP/Scalar/Theorem.lean`), which covers the paper's
  "(with agreement loss `s`, or without it)".
* "`t_j ≥ N_j + 1`" is `Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j`, an inequality
  of real numbers for the natural number `t j`.
* "`δ_0 < Δ(C)`" is `P.LtMinDist (P.δAt δ s 0)`.
* **The code `Ĉ`** is given by `encHat`, a linear map from the messages of `C^{≡k}` (the
  functions `Row P.r 0 × κ → F`, that is, `F^(k ℓ)`) to the words `ιh → F`, where the finite
  nonempty type `ιh` is the set of the positions of `Ĉ` (`n̂ = |ιh|`). The row `x` of the
  encoding matrix `M_Ĉ` is `encRow encHat x`. The number `δ̂` is `δh`.
* **The relations.** `relJ encHat J` and `relJRelaxed encHat J δh` are `R_Ĉ` and `R_Ĉ^δ̂` for the
  instances with `J` linear constraints, and `rel (P.code P.r)` and `relRelaxed (P.code P.r) δ`
  are `R_C` and `R_C^δ`. In a statement each of them is inside `assocRel`, which reads a set of
  triples `(inp, orc, wit)` as ArkLib's set of pairs `((inp, orc), wit)`.
* **The conclusions**, for the protocol `I = P.beepSwitch encHat Q J`, with `relIn` and `relOut`
  the two relations and `κ` the errors by round.
  * `(reduction oSpec I).perfectCompleteness init impl relIn relOut` is ArkLib's perfect
    completeness of the protocol.
  * `(verifier oSpec I).rbrKnowledgeSoundness init impl relIn relOut (rbrErrors I κ)` is
    ArkLib's round-by-round knowledge soundness of its verifier, where the error of the
    verifier's message of the round `j` (the message number `2 * j + 1`) is `κ j`.
* **An example.** The conclusion of `beepSwitch_rbrKnowledgeSoundness` is

      (verifier oSpec (P.beepSwitch encHat Q J)).rbrKnowledgeSoundness init impl
        (assocRel (relJRelaxed encHat J δh)) (assocRel (relRelaxed (P.code P.r) δ))
        (rbrErrors (P.beepSwitch encHat Q J) (P.errorsSwitch ...))

  It says: the verifier of Construction 4.3, as an ArkLib verifier, has ArkLib's round-by-round
  knowledge soundness, from the relaxed relation `R_Ĉ^δ̂` to the relaxed relation `R_C^δ`, and
  the error of the verifier's message of the round `j` is the number `P.errorsSwitch ... j`:
  `κ_pin + κ_sample` for `j = 0`, `κ_query` for `j = 1`, `κ_batch` for `j = 2`, and `κ_fold,i`
  for `j = i + 2`.
* **The errors, by round, with the rounds counted from `0`,** are
  `P.errorsSwitch (L 0) (ε 0) δh Q η T p`. Here `η j` is `ε_j^DEEP`, written
  `P.epsDeep δ s M L ε t j` with `M j = |F|` in the first part and `M j = ε_MCA,j |F|` in the
  second; and `T j` is `t_j` in the first part and `t_j + 2 L_{j-1}` in the second. The value of
  `P.errorsSwitch ...` at `0` is `κ_pin + κ_sample` (the paper's Round 1), at `1` it is
  `κ_query` (Round 2), at `2` it is `κ_batch` (Round 3), and at `i + 2` for `i ∈ [r]` it is
  `κ_fold,i` (Round `i + 3`).
* **The letters of the indices.** Here the fold is to level `i`, and `j` runs over the levels of
  the sums, as in the Lean definitions (`errors`). The paper of December 18, 2026 has the two
  letters exchanged: it writes `κ_fold,j` for the fold to level `j`, with a sum over `i`, and
  `κ_sample` as a sum over `i`.

## What the two statements on soundness say

The two statements on soundness say that some extractor and some knowledge state function
satisfy ArkLib's bound. As in Definition 2.12 of the paper, the extractor is then any function,
so they say nothing about how the witness is computed. ArkLib proves what is left of such a
statement: when the type of the input witnesses is nonempty, as it is here, it holds if and
only if the verifier has round-by-round soundness, with the same errors, for the languages of
the two relations, the sets of the statements that have a witness
(`Verifier.rbrSoundness_iff_rbrKnowledgeSoundness`, in the file
`OracleReduction/Security/Implications.lean` of ArkLib).

The statements that say how a witness is obtained name the extractor. They are in
`BEEP/IORArkLib/Extra/Theorem.lean`: `beepSwitch_rbrKnowledgeSoundnessWith_of_isExtractor` and
`beepSwitch_rbrKnowledgeSoundnessWith_mca_of_isExtractor` are the two parts of the theorem for
every extractor that is the identity in Rounds 1 to 3 and that solves the system of the paper's
proof, without its second line, in each fold. Reading them takes eight more definitions, which
are in `BEEP/IORArkLib/Extra/Defs.lean`. Nothing in this folder bounds the running time of an
extractor.

## Differences from the statement in the paper

1. **The notions of completeness and of soundness are ArkLib's,** not Definitions 2.9 and 2.12
   of the paper. The proofs show that the paper's definitions give ArkLib's; the other
   direction is not formalized. Items 12 to 21 of the list of differences in
   `BEEP/IORArkLib/Defs.lean` compare the two (the text of item 18 is in
   `BEEP/IORArkLib/Extra/Defs.lean`).
2. **The first part does not assume `δ_0 < Δ(C)`.** The paper assumes it for the whole theorem,
   and its proof uses it only for one line of the system that the extractor solves; the proof
   here does not need that line (see `BEEP/IORArkLib/Proof.lean`). The second part assumes it,
   because the second part of Theorem 3.4 does.
3. **Weaker hypotheses on the parameters:** `δ ≥ 0` instead of `δ ∈ (0, 1)`, `δ̂ ≤ 1` instead of
   `δ̂ ∈ (0, 1)`, and `p_j > 0` instead of `p_j ∈ [1/|F|, 1]`. The number `p_1` plays no role: it
   appears in `κ_sample` as `p_1^0 = 1`. The numbers `Q` and `J` are any natural numbers (the
   paper has `Q ≥ 1` and `Ĵ ≥ 1`), and so is `r`: the statements hold for `k = 1` too. The map
   `encHat` is any linear map: it need not be injective (the paper's `Ĉ` has dimension `k ℓ`,
   that is, an injective encoding map). As in `BEEP/Scalar`, that `n` is a power of two, that
   `ε_j ≤ 1` and that `L_j ≥ 1` are not used.
4. **The number of linear constraints is a parameter.** In the paper an instance of `R_Ĉ`
   carries its number `Ĵ` of linear constraints, and the verifier's message `γ` is in
   `F^(Ĵ + Q)`. Here `J` is a parameter of `P.beepSwitch`, and an instance is a tuple of `J`
   constraints, because the types of the verifier's messages of an IOR do not depend on the
   instance. The statements hold for every `J`.
5. **The code `Ĉ` has its symbols in `F`,** as in the paper (`Ĉ ⊂ F^n̂`), and the distance of
   `R_Ĉ^δ̂` counts the positions of `ιh`. Item 9 of the list of `BEEP/IORArkLib/Defs.lean` says
   what this means when `Ĉ = C^{≡k}`.
6. **The protocol is the modified one of the paper's proof:** the prover's reply `b_0` to `z` is
   its message of Round 2, and its message of Round 3 is empty. The paper proves the theorem
   for this protocol.
7. **The extractor.** Definition 2.12 asks for an extractor and does not bound it, and neither
   does ArkLib's notion; the two statements on soundness say that there is one. The sentence
   "The extractor is polynomial on `n`, `ℓ`, `k`, `log |F|` and `binom(n, s)`, and it does not
   use a decoder for the codes `C_j`" is not formalized, because running times are not. In its
   place, `BEEP/IORArkLib/Extra/Theorem.lean` has the two parts of the theorem for every
   extractor that is the identity before the folds and that outputs a solution of the system
   (e:beep_system) of the paper's proof, without its second line (the line of item 2), whenever
   there is one. Its documentation says how these extractors compare with the one of the paper.
8. **Not formalized:** the query model of an IOR (the verifier here is a function of the whole
   transcript and of the oracle; in Round 2 it uses the oracle `ĝ` only through the values
   `ĝ(x_1), ..., ĝ(x_Q)`, by the definition of `switchClaims`), and the proof length and query
   complexity of Construction 4.3.
9. **The last paragraph of the theorem is not in this file.** Its two special cases, in which
   the prover sends no new oracle, are protocols of their own (`P.beepBatch J` and `P.beep`, in
   `BEEP/IORArkLib/Extra/Defs.lean`), and the statements about them are in
   `BEEP/IORArkLib/Extra/Theorem.lean`.
10. **The errors do not depend on the instance** (item 19 of the list of differences in
    `BEEP/IORArkLib/Defs.lean`).
-/

-- The names of VCVio and of ArkLib without their prefixes, and the notation `ℝ≥0` (which the
-- three statements below do not use).
open OracleComp OracleSpec ProtocolSpec
open scoped NNReal

-- All names defined below get the prefix `BEEP.IORArkLib.`.
namespace BEEP.IORArkLib

-- Classical logic, as in the other files.
open Classical

-- The oracle that ArkLib's prover and verifier share (`ιₒ` is the type of its queries), the type
-- `σ` of its states, the computation `init` that draws the first state, and `impl`, which
-- answers the queries. BEEP uses no shared oracle: the statements hold for every choice.
variable {ιₒ : Type} (oSpec : OracleSpec.{0, 0} ιₒ)
variable {σ : Type} (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

/-! ### Theorem 4.6 -/

section Theorem46

-- `F` is a finite field, `κ` indexes the messages of `C`, `ι` is the set of positions and `Z` is
-- the set of DEEP sampling points; they are finite, and `Z` is not empty.
variable {F κ ι Z : Type} [Field F] [Fintype F] [Fintype κ] [Fintype ι] [Fintype Z] [Nonempty Z]

-- `P` is the data that Section 4.1 fixes: the code `C`, the number `r = log k` of folds and a
-- chain of zero evaders.
variable (P : Setup F κ ι Z)

section General

-- The code `Ĉ` is given by its encoding map `encHat`, a linear map from the messages of `C^{≡k}`
-- to the words on the finite nonempty set `ιh` of positions (`n̂ = |ιh|`).
variable {ιh : Type} [Fintype ιh] [Nonempty ιh] (encHat : (Row P.r 0 × κ → F) →ₗ[F] (ιh → F))

/-- **Theorem 4.6, completeness, with ArkLib's definition.** Construction 4.3 with `Q` queries,
as an ArkLib reduction, is perfectly complete from the relation `R_Ĉ`, for instances with `J`
linear constraints, to the relation `R_C`: for every `((μ̂_i, v̂_i)_i, ĝ, w)` with `ĝ = Enc_Ĉ(w)`
and `⟨w, v̂_i⟩ = μ̂_i` for every `i`, with probability `1` the verifier accepts and outputs a list
of linear constraints and an oracle `f_r` such that the honest prover's output `w'` satisfies
`f_r = Enc_C(w')` and all the constraints of the list, and the prover's output statement is the
verifier's. -/
theorem beepSwitch_perfectCompleteness (Q J : ℕ) :
    (reduction oSpec (P.beepSwitch encHat Q J)).perfectCompleteness init impl
      (assocRel (relJ encHat J)) (assocRel (rel (P.code P.r))) :=
  perfectCompleteness_of_complete_proof oSpec _ init impl (P.beepSwitch_complete_proof encHat Q J)

/-- **Theorem 4.6, round-by-round knowledge soundness (the first part), with ArkLib's
definition.** Let `δ ≥ 0`, let `s` be an agreement loss and let `δ̂ ≤ 1` (`hδh`). For each
`j ∈ {0, ..., r}`, let `C_j` be `(δ_j, L_j)`-list decodable (`hL`) and let `ε_j` be an error
bound of the zero evader of level `j` (`hε`); for each `j ∈ [r]` let `t_j ≥ N_j + 1` be an
integer (`ht`); for each `j ∈ {2, ..., r}` let `p_j > 0` (`hp`). Then the verifier of
Construction 4.3, as an ArkLib verifier, has round-by-round knowledge soundness from the relaxed
relation `R_Ĉ^δ̂` to the relaxed relation `R_C^δ`. The error of the verifier's message is
`κ_pin + κ_sample` in the round `0` (the paper's Round 1), `κ_query = (1 - δ̂)^Q` in the round
`1`, `κ_batch = 1/|F|` in the round `2`, and `κ_fold,i` in the round `i + 2`, the fold to level
`i`, for `κ_pin = L_0² ε_0 / 2` and `ε_j^DEEP = (|F| L_j)³ ε_j / (t_j (t_j - 1) (t_j - N_j))`. -/
theorem beepSwitch_rbrKnowledgeSoundness (Q J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) {δh : ℝ}
    (hδh : δh ≤ 1) (L : ℕ → ℕ) (ε : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hε : ∀ j, j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    (verifier oSpec (P.beepSwitch encHat Q J)).rbrKnowledgeSoundness init impl
      (assocRel (relJRelaxed encHat J δh)) (assocRel (relRelaxed (P.code P.r) δ))
      (rbrErrors (P.beepSwitch encHat Q J)
        (P.errorsSwitch (L 0) (ε 0) δh Q (P.epsDeep δ s (fun _ => Fintype.card F) L ε t) t p)) :=
  rbrKnowledgeSoundness_of_rbrKnowledgeSound_proof oSpec _ init impl
    (P.beepSwitch_rbr_proof encHat Q J hδ s hδh L ε t p hL hε ht hp)

/-- **Theorem 4.6, the second part, with ArkLib's definition.** In addition to the hypotheses
of `beepSwitch_rbrKnowledgeSoundness`, let `δ_0 < Δ(C)` (`hΔ`), and for each `j ∈ [r]` let `C_j`
have `δ_j`-MCA error `ε_MCA,j` with agreement loss `s` (`hMCA`). Then the conclusion of
`beepSwitch_rbrKnowledgeSoundness` holds with
`ε_j^DEEP = (ε_MCA,j |F| L_j)³ ε_j / (t_j (t_j - 1) (t_j - N_j))` and with `t_i + 2 L_{i-1}` in
the place of `t_i` in `κ_fold,i`. -/
theorem beepSwitch_rbrKnowledgeSoundness_mca (Q J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) {δh : ℝ}
    (hδh : δh ≤ 1) (L : ℕ → ℕ) (ε εM : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hΔ : P.LtMinDist (P.δAt δ s 0))
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hMCA : ∀ j, 1 ≤ j → j ≤ P.r →
      (P.code j).MCAError (P.code j).allPairs (P.δAt δ s j) s (εM j))
    (hε : ∀ j, j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    (verifier oSpec (P.beepSwitch encHat Q J)).rbrKnowledgeSoundness init impl
      (assocRel (relJRelaxed encHat J δh)) (assocRel (relRelaxed (P.code P.r) δ))
      (rbrErrors (P.beepSwitch encHat Q J)
        (P.errorsSwitch (L 0) (ε 0) δh Q (P.epsDeep δ s (fun j => εM j * Fintype.card F) L ε t)
          (fun j => t j + 2 * L (j - 1)) p)) :=
  rbrKnowledgeSoundness_of_rbrKnowledgeSound_proof oSpec _ init impl
    (P.beepSwitch_rbr_mca_proof encHat Q J hδ s hδh L ε εM t p hΔ hL hMCA hε ht hp)

end General

end Theorem46

end BEEP.IORArkLib
