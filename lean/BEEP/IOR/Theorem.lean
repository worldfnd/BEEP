-- [AI-drafted (claude-fable-5-2), 2026-12-16, at the author's request, which was to formalize
-- Theorem 4.6 of `paper/main.typ`: the statements, written with the definitions of
-- `BEEP/Fold/Defs.lean` and `BEEP/Scalar/Defs.lean`, for the paper as of December 16, 2026
-- (branch `samples-once-list-free`, commit `4d9a040`). Please review the statements against the
-- paper; the differences are listed in the module documentation.]
-- [AI-revised (claude-fable-5-2), 2026-12-18, at the author's request, which was to update the
-- formalization after the changes to the main results of Section 4: Construction 4.3 is now an
-- IOR from `R_Ĉ` to `R_C` (a new oracle and out of domain samples, queries, the batching of the
-- linear claims, and the folds), and Theorem 4.6 has the errors `κ_pin`, `κ_query` and `κ_batch`
-- and a last paragraph on two special cases. New statements: `beepSwitch_*` (the theorem) and
-- `beepBatch_*` (its case without a new oracle), and the reading aids `relJ_iff` and
-- `relJRelaxed_iff`. The statements `beep_*`, now the basic form of the last paragraph, are
-- unchanged. The paper is the one of December 18, 2026 (branch `samples-once-list-free`, commit
-- `c77ddc0`). Please review the new statements against the paper.]
-- [AI-revised (claude-fable-5-2), 2026-12-22, after the author renamed this folder from
-- `BEEP/Fold` to `BEEP/IOR` (commit `452e687`): the namespace is now `BEEP.IOR` (it was
-- `BEEP.Fold`), the import and the comments below have the new names, and a line switches off
-- Mathlib's warning on the repeated `IOR` of `BEEP.IOR.IOR.rbrKnowledgeSound_iff`. No statement
-- changed. The entries above keep the names of their day; please review]

-- A line starting with `--` is a comment, which Lean ignores. The reading guides of
-- `BEEP/Scalar/Defs.lean` and `BEEP/IOR/Defs.lean` explain the notation.

-- Load the proofs. `BEEP/IOR/Proof.lean` loads `BEEP/IOR/Defs.lean` (the definitions) and the
-- files of `BEEP/Scalar` (Section 3), which load Mathlib.
import BEEP.IOR.Proof

/-!
# The BEEP IOR: Theorem 4.6

The statement of Theorem 4.6 of the BEEP paper (`paper/main.typ`, Section 4.1, label
`t:beep_soundness`, "Completeness and round-by-round knowledge soundness of Construction 4.3"),
about the objects defined in `BEEP/IOR/Defs.lean` and `BEEP/Scalar/Defs.lean`. Read those files
first: the module documentation of `BEEP/IOR/Defs.lean` has the setting, the dictionary between
the paper and Lean, and the differences between the Lean definitions and the paper's.

Every proof in this file is one line: it calls the theorem of `BEEP/IOR/Proof.lean` that has the
same name followed by `_proof` (or, for `foldW_eq_fold`, the theorem `foldW_eq`). Lean checks
these proofs when it compiles this file, and `lean/check.sh` verifies that no statement below
mentions a definition of `BEEP/IOR/Proof.lean` or of `BEEP/Scalar/Proof.lean`, and that none
depends on `sorry` or on an axiom other than the three standard ones. So the statements below are
proved, and to know what they say it is enough to read this file, `BEEP/IOR/Defs.lean` and
`BEEP/Scalar/Defs.lean`.

The numbers of theorems and definitions are those of the PDF compiled from `paper/main.typ` on
December 18, 2026 (branch `samples-once-list-free`, commit `c77ddc0`).

## The statements

All the names below except `relJ_iff`, `relJRelaxed_iff`, `card_row` and
`IOR.rbrKnowledgeSound_iff` are in the namespace `BEEP.IOR.Setup`. `P` is the data that
Section 4.1 fixes (the code `C`, the number `r = log k` of folds, a chain of zero evaders). The
theorem is stated for Construction 4.3 and for the two special cases of its last paragraph:

* `P.beepSwitch encHat Q J` is Construction 4.3, for the code `Ĉ` with the encoding map `encHat`,
  with `Q` queries, for instances with `J` linear constraints;
* `P.beepBatch J` is Construction 4.3 when `Ĉ = C^{≡k}` and the prover sends no new oracle, so
  that Round 2 is skipped, for instances with `J` linear constraints;
* `P.beep` is the basic form of Construction 4.3: `Ĉ = C^{≡k}`, no new oracle and one linear
  constraint, so that Rounds 2 and 3 are skipped.

**Theorem 4.6.** Let `s ≥ 0` be an agreement loss, let `δ ≥ 0`, and let
`δ_j = δ + (r - j) s/n` for `j ∈ {0, ..., r}`. For each `j ∈ {0, ..., r}` let `C_j` be
`(δ_j, L_j)`-list decodable and let `ε_j` be an error bound of the zero evader of level `j` of
the chain. For each `j ∈ [r]` let `N_j = max(2, 1 + δ_j n/(s + 1))`, and let `t_j ≥ N_j + 1` be
an integer. For each `j ∈ {2, ..., r}` let `p_j > 0`. Let `δ̂ ≤ 1`.

* `beepSwitch_complete`: Construction 4.3 is a perfectly complete IOR from `R_Ĉ` to `R_C`.
* `beepSwitch_rbr` (the first part): Construction 4.3 has round-by-round knowledge soundness with
  relaxation `(R_Ĉ^δ̂, R_C^δ)`. The error of Round 1 is `κ_pin + κ_sample`, the error of Round 2
  is `κ_query`, the error of Round 3 is `κ_batch`, and the error of Round `i + 3`, the fold to
  level `i ∈ [r]`, is `κ_fold,i`, where
  `κ_pin = L_0² ε_0 / 2`, `κ_sample = ∑_{j ∈ [r]} ε_j^DEEP / p_j^(j-1)`,
  `κ_query = (1 - δ̂)^Q`, `κ_batch = 1/|F|`,
  `κ_fold,i = (t_i - 1)/|F| + ∑_{j=i+1}^r (⌈p_j |F|⌉ - 1)/|F|` and
  `ε_j^DEEP = (|F| L_j)³ ε_j / (t_j (t_j - 1) (t_j - N_j))`.
* `beepSwitch_rbr_mca` (the second part): if moreover `δ_0 < Δ(C)` and `C_j` has `δ_j`-MCA error
  `ε_MCA,j` with agreement loss `s` for each `j ∈ [r]`, then the same holds with
  `ε_j^DEEP = (ε_MCA,j |F| L_j)³ ε_j / (t_j (t_j - 1) (t_j - N_j))` and
  `κ_fold,i = (t_i - 1 + 2 L_{i-1})/|F| + ∑_{j=i+1}^r (⌈p_j |F|⌉ - 1)/|F|`.
* `beepSwitch_rounds`: Construction 4.3 has `r + 3 = log k + 3` rounds.

**The last paragraph of the theorem, first case: `Ĉ = C^{≡k}` and no new oracle.**

* `beepBatch_complete`, `beepBatch_rbr`, `beepBatch_rbr_mca`: the three statements above hold
  for `P.beepBatch J`, from `R_{C^{≡k}}`, with relaxation `(R_{C^{≡k}}^{δ_0}, R_C^δ)` (that is,
  with `δ̂ = δ_0`) and without the error `κ_query`: the error of Round 1 is `κ_pin + κ_sample`,
  the error of Round 3 is `κ_batch`, and the error of the fold to level `i` is `κ_fold,i`.
* `beepBatch_rounds`: this form has `r + 2 = log k + 2` rounds.

**The last paragraph of the theorem, second case: the basic form.**

* `beep_complete`, `beep_rbr`, `beep_rbr_mca`: the three statements hold for `P.beep`, from
  `R_{C^{≡k}}` for instances with one linear constraint, with relaxation
  `(R_{C^{≡k}}^{δ_0}, R_C^δ)`, without the errors `κ_query` and `κ_batch`, and with the error
  `κ_sample` for Round 1. These three statements assume `1 ≤ P.r`, that is, `k ≥ 2`. The first
  part asks for the list sizes `L_j` and the error bounds `ε_j` for `j ∈ [r]` only, and the
  second part also for `L_0`: without the error `κ_pin`, the numbers `L_0` and `ε_0` play no
  other role.
* `beep_rounds`: the basic form has `r + 1 = log k + 1` rounds.

**The extractor.** Definition 2.12 does not bound the extractor, so the statements above say no
more than round-by-round soundness for the relaxed relations (`IOR.rbrKnowledgeSound_iff`). The
paper adds that the extractor is efficient, and its proof describes it: it is the identity in
Rounds 1 to 3, and in each fold it solves the system of linear equations (e:beep_system).
Running times are not formalized here; the next statements say which extractors the errors hold
for.

* `beepSwitch_rbr_of_isExtractor`, `beepSwitch_rbr_mca_of_isExtractor`: there is a knowledge
  state function with which the condition of Definition 2.12 holds, with the errors of the first
  part and of the second part, for **every** extractor that is the identity in Rounds 1 to 3 and
  that solves the system of the paper's proof, without its second line, in each fold
  (`IsExtractorSwitch`, defined in `BEEP/IOR/Defs.lean`).
* `beepBatch_rbr_of_isExtractor`, `beepBatch_rbr_mca_of_isExtractor` and
  `beep_rbr_of_isExtractor`, `beep_rbr_mca_of_isExtractor`: the same for the two special cases
  (`IsExtractorBatch`, `IsExtractor`).
* `exists_isExtractorSwitch`, `exists_isExtractorBatch`, `exists_isExtractor`: such extractors
  exist.
* `foldM_eq_of_caUpTo`: when `δ_0 < Δ(C)`, a solution of the system without its second line
  `(1 - α_i) w_{1*} + α_i w_{2*} = w` satisfies that line. So under the paper's hypothesis the
  system of the paper has the same solutions.

**How the definitions read** (reading aids; they are not part of the theorem).

* `IOR.rbrKnowledgeSound_iff`: Definition 2.12, with an extractor that is any function, says that
  for some knowledge state function, in every round, the probability that some witness has state
  `1` after the verifier's message while no witness has state `1` before it is at most the error
  of the round.
* `relJ_iff`, `relJRelaxed_iff`: the relations `relJ C.enc J` and `relJRelaxed C.enc J δ`, for
  the instances that are tuples of `J` linear constraints, are the relations `R_{C'}` and
  `R_{C'}^δ` of the paper (`rel C`, `relRelaxed C δ`) for the list of the `J` constraints. Here
  `C` is a code of Section 3, such as `C^{≡k}`.
* `card_row`: a word of `C_j` has `2^(r-j)` rows, so a word of `C_0` has `k = 2^r` rows and a
  word of `C_r` has one.
* `code_enc_apply`: the encoding map of `C_j` encodes each row with `Enc_C`.
* `code_fold`: with the weights of `P.code j`, the fold of Section 3 is `(1 - α) y₁ + α y₂`.
* `foldW_eq_fold`: the fold `f_{i+1} = (1 - α) f_{i,1*} + α f_{i,2*}` of Construction 4.3 is the
  fold of Section 3, for the code `C_{i+1}`, of the two halves of `f_i`.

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
  (`Scalar.Setup.mcaError_of_zero`), which covers "with agreement loss `s`, or without it".
* "`t_j ≥ N_j + 1`" is `Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j`, an inequality
  of real numbers for the natural number `t j`.
* "`δ_0 < Δ(C)`" is `P.LtMinDist (P.δAt δ s 0)`.
* **The code `Ĉ`** is given by `encHat`, a linear map from the messages of `C^{≡k}` (the
  functions `Row P.r 0 × κ → F`, that is, `F^(k ℓ)`) to the words `ιh → F`, where the finite
  nonempty type `ιh` is the set of the positions of `Ĉ` (`n̂ = |ιh|`). The row `x` of the
  encoding matrix `M_Ĉ` is `encRow encHat x`. The number `δ̂` is `δh`.
* **The relations.** `relJ encHat J` and `relJRelaxed encHat J δh` are `R_Ĉ` and `R_Ĉ^δ̂` for the
  instances with `J` linear constraints, `relJ (P.code 0).enc J` and
  `relJRelaxed (P.code 0).enc J (P.δAt δ s 0)` are `R_{C^{≡k}}` and `R_{C^{≡k}}^{δ_0}` for these
  instances, `P.relIn` and `P.relInRelaxed (P.δAt δ s 0)` are the same for the instances with
  one linear constraint, and `rel (P.code P.r)` and `relRelaxed (P.code P.r) δ` are `R_C` and
  `R_C^δ`.
* The conclusion `I.RBRKnowledgeSound W Rel Rel' κ` is Definition 2.12 for the IOR `I`, with the
  relaxation `(Rel, Rel')`, the errors `κ` and the knowledge state witnesses of the types `W`
  (`P.StateWitSwitch`, `P.StateWitBatch` or `P.StateWit`).
* `I.RBRErrors st ext κ` is the condition of Definition 2.12 for the knowledge state function
  `st`, the extractor `ext` and the errors `κ`; `RBRKnowledgeSound` says that some `st` and some
  `ext` satisfy it.
* `P.IsExtractor δ s ext` says that `ext` returns its input in the round of `z` and that, in the
  fold to each level `i`, for an input `w` whose codeword is `δ_i`-close to `f_i`: if some pair
  of the constrained code of the round agrees with the two halves of `f_{i-1}` on a subset of
  `S_α` that misses at most `s` positions, then the two halves of the output are such a pair.
  Here `S_α` is the set of the positions on which `Enc(w)` and `f_i` agree.
  `P.IsExtractorBatch J δ s ext` and `P.IsExtractorSwitch encHat Q J δ s ext` say the same of
  the folds, and that `ext` returns its input in the rounds before the folds.
* **The errors, by round, with the rounds counted from `0`.** `η j` is `ε_j^DEEP`, written
  `P.epsDeep δ s M L ε t j` with `M j = |F|` in the first part and `M j = ε_MCA,j |F|` in the
  second; and `T j` is `t_j` in the first part and `t_j + 2 L_{j-1}` in the second.
  * Construction 4.3: `P.errorsSwitch (L 0) (ε 0) δh Q η T p`. Its value at `0` is
    `κ_pin + κ_sample` (the paper's Round 1), at `1` it is `κ_query` (Round 2), at `2` it is
    `κ_batch` (Round 3), and at `i + 2` for `i ∈ [r]` it is `κ_fold,i` (Round `i + 3`).
  * No new oracle: `P.errorsBatch (L 0) (ε 0) η T p`. Its value at `0` is `κ_pin + κ_sample`
    (Round 1), at `1` it is `κ_batch` (Round 3), and at `i + 1` for `i ∈ [r]` it is `κ_fold,i`.
  * The basic form: `P.errors η T p`. Its value at `0` is `κ_sample` (Round 1), and at `i` for
    `i ∈ [r]` it is `κ_fold,i`.
* **The letters of the indices.** Here the fold is to level `i`, and `j` runs over the levels of
  the sums, as in the Lean definitions (`errors`). The paper of December 18, 2026 has the two
  letters exchanged: it writes `κ_fold,j` for the fold to level `j`, with a sum over `i`, and
  `κ_sample` as a sum over `i`.

## Differences from the statement in the paper

1. **`k ≥ 2` in the basic form only.** The statements on the completeness and on the
   soundness of `P.beep` assume `1 ≤ P.r`: with
   `k = 1` there is no fold round, and `P.beep` is not the protocol of the paper (see
   `BEEP/IOR/Defs.lean`). The statements for `P.beepSwitch` and `P.beepBatch` hold for every
   `r ≥ 0`.
2. **The first part does not assume `δ_0 < Δ(C)`.** The paper assumes it for the whole theorem,
   and its proof uses it only for one line of the system that the extractor solves; the proof
   here does not need that line (see `BEEP/IOR/Proof.lean`). The second part assumes it, because
   the second part of Theorem 3.4 does.
3. **Weaker hypotheses on the parameters:** `δ ≥ 0` instead of `δ ∈ (0, 1)`, `δ̂ ≤ 1` instead of
   `δ̂ ∈ (0, 1)`, and `p_j > 0` instead of `p_j ∈ [1/|F|, 1]`. The number `p_1` plays no role: it
   appears in `κ_sample` as `p_1^0 = 1`. The numbers `Q` and `J` are any natural numbers (the
   paper has `Q ≥ 1` and `Ĵ ≥ 1`). The map `encHat` is any linear map: it need not be injective
   (the paper's `Ĉ` has dimension `k ℓ`, that is, an injective encoding map). As in
   `BEEP/Scalar`, that `n` is a power of two, that `ε_j ≤ 1` and that `L_j ≥ 1` are not used.
4. **The number of linear constraints is a parameter.** In the paper an instance of `R_Ĉ`
   carries its number `Ĵ` of linear constraints, and the verifier's message `γ` is in
   `F^(Ĵ + Q)`. Here `J` is a parameter of `P.beepSwitch` and `P.beepBatch`, and an instance is a
   tuple of `J` constraints, because the types of the verifier's messages of an IOR do not depend
   on the instance. The statements hold for every `J`.
5. **The two special cases are separate protocols.** `P.beepBatch J` is not defined as
   `P.beepSwitch` with `Q = 0`, and `P.beep` is not `P.beepBatch 1`: each is defined on its own,
   without the rounds that are skipped, and the three share the fold rounds (`Claim.step`). In
   particular `P.beepBatch 1` has the round of `γ`, which the paper skips when `Ĵ + Q = 1`; the
   statements for it have the errors `κ_pin + κ_sample` and `κ_batch`, and those for `P.beep`
   have `κ_sample` only.
6. **The code `Ĉ` has its symbols in `F`,** as in the paper (`Ĉ ⊂ F^n̂`), and the distance of
   `R_Ĉ^δ̂` counts the positions of `ιh`. In the case without a new oracle the input oracle is a
   word of `C^{≡k}`, whose symbols are the columns in `F^k`, and the distance of
   `R_{C^{≡k}}^{δ_0}` counts columns.
7. **The protocols are the modified ones of the paper's proof:** the prover's reply `b_0` to `z`
   is its message of the next round that takes place (Round 2 in `P.beepSwitch`, Round 3 in
   `P.beepBatch`, and it is part of the message of the first fold in `P.beep`); the prover's
   message of Round 1 is the new oracle `f` in `P.beepSwitch` and it is empty in the other two;
   the prover's message of Round 3 in `P.beepSwitch` is empty. The paper proves the theorem for
   these protocols.
8. **The extractor.** Definition 2.12 asks for an extractor and does not bound it; the statements
   `*_rbr` and `*_rbr_mca` say that there is one. The sentence "The extractor is polynomial on
   `n`, `ℓ`, `k`, `log |F|` and `binom(n, s)`, and it does not use a decoder for the codes `C_j`"
   is not formalized, because running times are not. In its place, the statements
   `*_of_isExtractor` hold for every extractor that is the identity before the folds and that
   outputs a solution of the system (e:beep_system) whenever there is one, and when
   `δ_0 < Δ(C)`, as the paper assumes, the extractor of
   the paper's proof is such an extractor: it goes through the sets `S' ⊆ S_α` that miss `s`
   positions and solves a linear system for each. Three points on this:
   * the system here has no second line; by `foldM_eq_of_caUpTo` this changes nothing when
     `δ_0 < Δ(C)`, and it is why the first part needs no hypothesis on the minimum distance.
     Without `δ_0 < Δ(C)` the procedure of the paper, which asks for the second line too, may
     find no solution where the system here has one, and then it is not such an extractor. The
     two other differences from the paper's description are in item 13 of the list of
     `BEEP/IOR/Defs.lean`;
   * that the paper's procedure, as an algorithm, meets `IsExtractor` is argued in words (the
     procedure itself is not written in Lean);
   * the extractors that the proofs of the statements `*_rbr`, `*_rbr_mca` and `exists_*` use
     are defined with the axiom of choice.
9. **Not formalized:** the query model of an IOR (the verifier here is a function of the whole
   transcript and of the oracle; in Round 2 it uses the oracle `ĝ` only through the values
   `ĝ(x_1), ..., ĝ(x_Q)`, by the definition of `switchClaims`), that the prover may choose
   whether to send a new oracle (the two choices are `P.beepSwitch` and `P.beepBatch`), and the
   proof length and query complexity of Construction 4.3.
10. **Knowledge state witnesses are typed** by round (`P.StateWitSwitch`, `P.StateWitBatch`,
    `P.StateWit`), and the errors do not depend on the instance. See the list of differences in
    `BEEP/IOR/Defs.lean`.
-/

-- `open Finset` lets us write `univ`, `Icc`, ... instead of `Finset.univ`, ..., and
-- `open Polynomial` does the same for polynomials.
open Finset Polynomial

-- All names defined below get the prefix `BEEP.IOR.`.
namespace BEEP.IOR

-- Classical logic, as in the other files.
open Classical

namespace Setup

-- `F` is a finite field, `κ` indexes the messages of `C`, `ι` is the set of positions and `Z` is
-- the set of DEEP sampling points; they are finite, and `Z` is not empty.
variable {F κ ι Z : Type} [Field F] [Fintype F] [Fintype κ] [Fintype ι] [Fintype Z] [Nonempty Z]

-- `P` is the data that Section 4.1 fixes: the code `C`, the number `r = log k` of folds and a
-- chain of zero evaders.
variable (P : Setup F κ ι Z)

/-! ### Theorem 4.6 -/

section General

-- The code `Ĉ` is given by its encoding map `encHat`, a linear map from the messages of `C^{≡k}`
-- to the words on the finite nonempty set `ιh` of positions (`n̂ = |ιh|`).
variable {ιh : Type} [Fintype ιh] [Nonempty ιh] (encHat : (Row P.r 0 × κ → F) →ₗ[F] (ιh → F))

/-- **Theorem 4.6, completeness.** Construction 4.3 with `Q` queries is a perfectly complete IOR
from the relation `R_Ĉ`, for instances with `J` linear constraints, to the relation `R_C`: for
every `((μ̂_i, v̂_i)_i, ĝ, w)` with `ĝ = Enc_Ĉ(w)` and `⟨w, v̂_i⟩ = μ̂_i` for every `i`, and for all
the verifier's messages, the verifier outputs a list of linear constraints and an oracle `f_r`
such that the honest prover's output `w'` satisfies `f_r = Enc_C(w')` and all the constraints of
the list. -/
theorem beepSwitch_complete (Q J : ℕ) :
    (P.beepSwitch encHat Q J).Complete (relJ encHat J) (rel (P.code P.r)) :=
  P.beepSwitch_complete_proof encHat Q J

/-- **Theorem 4.6, round-by-round knowledge soundness (the first part).** Let `δ ≥ 0`, let `s` be
an agreement loss and let `δ̂ ≤ 1` (`hδh`). For each `j ∈ {0, ..., r}`, let `C_j` be
`(δ_j, L_j)`-list decodable (`hL`) and let `ε_j` be an error bound of the zero evader of level
`j` (`hε`); for each `j ∈ [r]` let `t_j ≥ N_j + 1` be an integer (`ht`); for each
`j ∈ {2, ..., r}` let `p_j > 0` (`hp`). Then Construction 4.3 has round-by-round knowledge
soundness with relaxation `(R_Ĉ^δ̂, R_C^δ)`, with the error `κ_pin + κ_sample` in Round 1, the
error `κ_query = (1 - δ̂)^Q` in Round 2, the error `κ_batch = 1/|F|` in Round 3 and the error
`κ_fold,i` in the fold to level `i`, for `κ_pin = L_0² ε_0 / 2` and
`ε_j^DEEP = (|F| L_j)³ ε_j / (t_j (t_j - 1) (t_j - N_j))`. -/
theorem beepSwitch_rbr (Q J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) {δh : ℝ} (hδh : δh ≤ 1)
    (L : ℕ → ℕ) (ε : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hε : ∀ j, j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    (P.beepSwitch encHat Q J).RBRKnowledgeSound P.StateWitSwitch (relJRelaxed encHat J δh)
      (relRelaxed (P.code P.r) δ)
      (P.errorsSwitch (L 0) (ε 0) δh Q (P.epsDeep δ s (fun _ => Fintype.card F) L ε t) t p) :=
  P.beepSwitch_rbr_proof encHat Q J hδ s hδh L ε t p hL hε ht hp

/-- **Theorem 4.6, the second part.** In addition to the hypotheses of the first part, let
`δ_0 < Δ(C)` (`hΔ`), and for each `j ∈ [r]` let `C_j` have `δ_j`-MCA error `ε_MCA,j` with
agreement loss `s` (`hMCA`). Then the conclusion of the first part holds with
`ε_j^DEEP = (ε_MCA,j |F| L_j)³ ε_j / (t_j (t_j - 1) (t_j - N_j))` and with `t_i + 2 L_{i-1}` in
the place of `t_i` in `κ_fold,i`. -/
theorem beepSwitch_rbr_mca (Q J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) {δh : ℝ} (hδh : δh ≤ 1)
    (L : ℕ → ℕ) (ε εM : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ) (hΔ : P.LtMinDist (P.δAt δ s 0))
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hMCA : ∀ j, 1 ≤ j → j ≤ P.r →
      (P.code j).MCAError (P.code j).allPairs (P.δAt δ s j) s (εM j))
    (hε : ∀ j, j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    (P.beepSwitch encHat Q J).RBRKnowledgeSound P.StateWitSwitch (relJRelaxed encHat J δh)
      (relRelaxed (P.code P.r) δ)
      (P.errorsSwitch (L 0) (ε 0) δh Q (P.epsDeep δ s (fun j => εM j * Fintype.card F) L ε t)
        (fun j => t j + 2 * L (j - 1)) p) :=
  P.beepSwitch_rbr_mca_proof encHat Q J hδ s hδh L ε εM t p hΔ hL hMCA hε ht hp

/-- Construction 4.3 has `r + 3 = log k + 3` rounds. -/
theorem beepSwitch_rounds (Q J : ℕ) : (P.beepSwitch encHat Q J).rounds = P.r + 3 :=
  P.beepSwitch_rounds_proof encHat Q J

/-- **Theorem 4.6, the first part, for the extractors of the paper's proof.** Under the
hypotheses of `beepSwitch_rbr`, there is a knowledge state function `st` with relaxation
`(R_Ĉ^δ̂, R_C^δ)` such that the condition of Definition 2.12 holds, with the errors of
`beepSwitch_rbr`, for every extractor that is the identity in Rounds 1 to 3 and that solves the
system of the paper's proof in each fold (`IsExtractorSwitch`). -/
theorem beepSwitch_rbr_of_isExtractor (Q J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) {δh : ℝ}
    (hδh : δh ≤ 1) (L : ℕ → ℕ) (ε : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hε : ∀ j, j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    ∃ st : KState (P.beepSwitch encHat Q J) P.StateWitSwitch (relJRelaxed encHat J δh)
        (relRelaxed (P.code P.r) δ),
      ∀ ext, P.IsExtractorSwitch encHat Q J δ s ext →
        (P.beepSwitch encHat Q J).RBRErrors st ext
          (P.errorsSwitch (L 0) (ε 0) δh Q (P.epsDeep δ s (fun _ => Fintype.card F) L ε t)
            t p) :=
  P.beepSwitch_rbr_of_isExtractor_proof encHat Q J hδ s hδh L ε t p hL hε ht hp

/-- **Theorem 4.6, the second part, for the extractors of the paper's proof.** Under the
hypotheses of `beepSwitch_rbr_mca`, there is a knowledge state function `st` with relaxation
`(R_Ĉ^δ̂, R_C^δ)` such that the condition of Definition 2.12 holds, with the errors of
`beepSwitch_rbr_mca`, for every extractor that is the identity in Rounds 1 to 3 and that solves
the system of the paper's proof in each fold. -/
theorem beepSwitch_rbr_mca_of_isExtractor (Q J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) {δh : ℝ}
    (hδh : δh ≤ 1) (L : ℕ → ℕ) (ε εM : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hΔ : P.LtMinDist (P.δAt δ s 0))
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hMCA : ∀ j, 1 ≤ j → j ≤ P.r →
      (P.code j).MCAError (P.code j).allPairs (P.δAt δ s j) s (εM j))
    (hε : ∀ j, j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    ∃ st : KState (P.beepSwitch encHat Q J) P.StateWitSwitch (relJRelaxed encHat J δh)
        (relRelaxed (P.code P.r) δ),
      ∀ ext, P.IsExtractorSwitch encHat Q J δ s ext →
        (P.beepSwitch encHat Q J).RBRErrors st ext
          (P.errorsSwitch (L 0) (ε 0) δh Q
            (P.epsDeep δ s (fun j => εM j * Fintype.card F) L ε t)
            (fun j => t j + 2 * L (j - 1)) p) :=
  P.beepSwitch_rbr_mca_of_isExtractor_proof encHat Q J hδ s hδh L ε εM t p hΔ hL hMCA hε ht hp

/-- An extractor that is the identity in Rounds 1 to 3 and that solves the system of the paper's
proof in each fold exists, for every `δ` and `s`. So the two statements above are not empty. -/
theorem exists_isExtractorSwitch (Q J : ℕ) (δ : ℝ) (s : ℕ) :
    ∃ ext : (P.beepSwitch encHat Q J).Extractor P.StateWitSwitch,
      P.IsExtractorSwitch encHat Q J δ s ext :=
  P.exists_isExtractorSwitch_proof encHat Q J δ s

end General

/-! ### The last paragraph of Theorem 4.6: `Ĉ = C^{≡k}` and no new oracle -/

/-- **Theorem 4.6 without a new oracle, completeness.** When `Ĉ = C^{≡k}` and the prover sends no
new oracle, Construction 4.3 is a perfectly complete IOR from the relation `R_{C^{≡k}}`, for
instances with `J` linear constraints, to the relation `R_C`: for every `((μ̂_i, v̂_i)_i, f, w)`
with `f = Enc_{C^{≡k}}(w)` and `⟨w, v̂_i⟩ = μ̂_i` for every `i`, and for all the verifier's
messages, the verifier outputs a list of linear constraints and an oracle `f_r` such that the
honest prover's output `w'` satisfies `f_r = Enc_C(w')` and all the constraints of the list. -/
theorem beepBatch_complete (J : ℕ) :
    (P.beepBatch J).Complete (relJ (P.code 0).enc J) (rel (P.code P.r)) :=
  P.beepBatch_complete_proof J

/-- **Theorem 4.6 without a new oracle, round-by-round knowledge soundness (the first part).**
Under the hypotheses of `beepSwitch_rbr` on `δ`, `s`, `L`, `ε`, `t` and `p`, Construction 4.3
without a new oracle has round-by-round knowledge soundness with relaxation
`(R_{C^{≡k}}^{δ_0}, R_C^δ)`, with the error `κ_pin + κ_sample` in Round 1, the error
`κ_batch = 1/|F|` in Round 3 and the error `κ_fold,i` in the fold to level `i`. -/
theorem beepBatch_rbr (J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) (L : ℕ → ℕ) (ε : ℕ → ℝ)
    (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hε : ∀ j, j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    (P.beepBatch J).RBRKnowledgeSound P.StateWitBatch
      (relJRelaxed (P.code 0).enc J (P.δAt δ s 0)) (relRelaxed (P.code P.r) δ)
      (P.errorsBatch (L 0) (ε 0) (P.epsDeep δ s (fun _ => Fintype.card F) L ε t) t p) :=
  P.beepBatch_rbr_proof J hδ s L ε t p hL hε ht hp

/-- **Theorem 4.6 without a new oracle, the second part.** Under the hypotheses of
`beepSwitch_rbr_mca` on `δ`, `s`, `L`, `ε`, `εM`, `t` and `p`, the conclusion of `beepBatch_rbr`
holds with `ε_j^DEEP = (ε_MCA,j |F| L_j)³ ε_j / (t_j (t_j - 1) (t_j - N_j))` and with
`t_i + 2 L_{i-1}` in the place of `t_i` in `κ_fold,i`. -/
theorem beepBatch_rbr_mca (J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) (L : ℕ → ℕ) (ε εM : ℕ → ℝ)
    (t : ℕ → ℕ) (p : ℕ → ℝ) (hΔ : P.LtMinDist (P.δAt δ s 0))
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hMCA : ∀ j, 1 ≤ j → j ≤ P.r →
      (P.code j).MCAError (P.code j).allPairs (P.δAt δ s j) s (εM j))
    (hε : ∀ j, j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    (P.beepBatch J).RBRKnowledgeSound P.StateWitBatch
      (relJRelaxed (P.code 0).enc J (P.δAt δ s 0)) (relRelaxed (P.code P.r) δ)
      (P.errorsBatch (L 0) (ε 0) (P.epsDeep δ s (fun j => εM j * Fintype.card F) L ε t)
        (fun j => t j + 2 * L (j - 1)) p) :=
  P.beepBatch_rbr_mca_proof J hδ s L ε εM t p hΔ hL hMCA hε ht hp

/-- Construction 4.3 without a new oracle has `r + 2 = log k + 2` rounds. -/
theorem beepBatch_rounds (J : ℕ) : (P.beepBatch J).rounds = P.r + 2 :=
  P.beepBatch_rounds_proof J

/-- **Theorem 4.6 without a new oracle, the first part, for the extractors of the paper's
proof.** Under the hypotheses of `beepBatch_rbr`, there is a knowledge state function `st` with
relaxation `(R_{C^{≡k}}^{δ_0}, R_C^δ)` such that the condition of Definition 2.12 holds, with the
errors of `beepBatch_rbr`, for every extractor that is the identity in Rounds 1 and 3 and that
solves the system of the paper's proof in each fold (`IsExtractorBatch`). -/
theorem beepBatch_rbr_of_isExtractor (J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) (L : ℕ → ℕ)
    (ε : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hε : ∀ j, j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    ∃ st : KState (P.beepBatch J) P.StateWitBatch
        (relJRelaxed (P.code 0).enc J (P.δAt δ s 0)) (relRelaxed (P.code P.r) δ),
      ∀ ext, P.IsExtractorBatch J δ s ext →
        (P.beepBatch J).RBRErrors st ext
          (P.errorsBatch (L 0) (ε 0) (P.epsDeep δ s (fun _ => Fintype.card F) L ε t) t p) :=
  P.beepBatch_rbr_of_isExtractor_proof J hδ s L ε t p hL hε ht hp

/-- **Theorem 4.6 without a new oracle, the second part, for the extractors of the paper's
proof.** Under the hypotheses of `beepBatch_rbr_mca`, there is a knowledge state function `st`
with relaxation `(R_{C^{≡k}}^{δ_0}, R_C^δ)` such that the condition of Definition 2.12 holds,
with the errors of `beepBatch_rbr_mca`, for every extractor that is the identity in Rounds 1 and
3 and that solves the system of the paper's proof in each fold. -/
theorem beepBatch_rbr_mca_of_isExtractor (J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) (L : ℕ → ℕ)
    (ε εM : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ) (hΔ : P.LtMinDist (P.δAt δ s 0))
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hMCA : ∀ j, 1 ≤ j → j ≤ P.r →
      (P.code j).MCAError (P.code j).allPairs (P.δAt δ s j) s (εM j))
    (hε : ∀ j, j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    ∃ st : KState (P.beepBatch J) P.StateWitBatch
        (relJRelaxed (P.code 0).enc J (P.δAt δ s 0)) (relRelaxed (P.code P.r) δ),
      ∀ ext, P.IsExtractorBatch J δ s ext →
        (P.beepBatch J).RBRErrors st ext
          (P.errorsBatch (L 0) (ε 0) (P.epsDeep δ s (fun j => εM j * Fintype.card F) L ε t)
            (fun j => t j + 2 * L (j - 1)) p) :=
  P.beepBatch_rbr_mca_of_isExtractor_proof J hδ s L ε εM t p hΔ hL hMCA hε ht hp

/-- An extractor that is the identity in Rounds 1 and 3 and that solves the system of the paper's
proof in each fold exists, for every `δ` and `s`. So the two statements above are not empty. -/
theorem exists_isExtractorBatch (J : ℕ) (δ : ℝ) (s : ℕ) :
    ∃ ext : (P.beepBatch J).Extractor P.StateWitBatch, P.IsExtractorBatch J δ s ext :=
  P.exists_isExtractorBatch_proof J δ s

/-! ### The last paragraph of Theorem 4.6: the basic form -/

/-- **Theorem 4.6 for the basic form, completeness.** The basic form of Construction 4.3 is a
perfectly complete IOR from the relation
`R_{C^{≡k}}`, for instances with one linear constraint, to the relation `R_C`: for every
`((μ, v), f, w)` with `f = Enc_{C^{≡k}}(w)` and `⟨w, v⟩ = μ`, and for all the verifier's
messages, the verifier outputs a list of linear constraints and an oracle `f_r` such that the
honest prover's output `w'` satisfies `f_r = Enc_C(w')` and all the constraints of the list. -/
theorem beep_complete (hr : 1 ≤ P.r) : P.beep.Complete P.relIn (rel (P.code P.r)) :=
  P.beep_complete_proof hr

/-- **Theorem 4.6 for the basic form, round-by-round knowledge soundness (the first part).** Let
`δ ≥ 0` and let `s`
be an agreement loss. For each `j ∈ [r]`, let `C_j` be `(δ_j, L_j)`-list decodable (`hL`), let
`ε_j` be an error bound of the zero evader of level `j` (`hε`), and let `t_j ≥ N_j + 1` be an
integer (`ht`); for each `j ∈ {2, ..., r}` let `p_j > 0` (`hp`). Then the basic form of
Construction 4.3 has
round-by-round knowledge soundness with relaxation `(R_{C^{≡k}}^{δ_0}, R_C^δ)`, with the error
`κ_sample` in the round of `z` and the error `κ_fold,i` in the fold to level `i`, for
`ε_j^DEEP = (|F| L_j)³ ε_j / (t_j (t_j - 1) (t_j - N_j))`. -/
theorem beep_rbr (hr : 1 ≤ P.r) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) (L : ℕ → ℕ) (ε : ℕ → ℝ)
    (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hL : ∀ j, 1 ≤ j → j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hε : ∀ j, 1 ≤ j → j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    P.beep.RBRKnowledgeSound P.StateWit (P.relInRelaxed (P.δAt δ s 0))
      (relRelaxed (P.code P.r) δ)
      (P.errors (P.epsDeep δ s (fun _ => Fintype.card F) L ε t) t p) :=
  P.beep_rbr_proof hr hδ s L ε t p hL hε ht hp

/-- **Theorem 4.6 for the basic form, the second part.** In addition to the hypotheses of
`beep_rbr`, let
`δ_0 < Δ(C)` (`hΔ`), let `C^{≡k} = C_0` be `(δ_0, L_0)`-list decodable (`hL` now includes
`j = 0`), and for each `j ∈ [r]` let `C_j` have `δ_j`-MCA error `ε_MCA,j` with agreement loss `s`
(`hMCA`). Then the conclusion of `beep_rbr` holds with
`ε_j^DEEP = (ε_MCA,j |F| L_j)³ ε_j / (t_j (t_j - 1) (t_j - N_j))` and with `t_i + 2 L_{i-1}` in
the place of `t_i` in `κ_fold,i`. -/
theorem beep_rbr_mca (hr : 1 ≤ P.r) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) (L : ℕ → ℕ)
    (ε εM : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ) (hΔ : P.LtMinDist (P.δAt δ s 0))
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hMCA : ∀ j, 1 ≤ j → j ≤ P.r →
      (P.code j).MCAError (P.code j).allPairs (P.δAt δ s j) s (εM j))
    (hε : ∀ j, 1 ≤ j → j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    P.beep.RBRKnowledgeSound P.StateWit (P.relInRelaxed (P.δAt δ s 0))
      (relRelaxed (P.code P.r) δ)
      (P.errors (P.epsDeep δ s (fun j => εM j * Fintype.card F) L ε t)
        (fun j => t j + 2 * L (j - 1)) p) :=
  P.beep_rbr_mca_proof hr hδ s L ε εM t p hΔ hL hMCA hε ht hp

/-- The basic form of Construction 4.3 has `r + 1 = log k + 1` rounds. -/
theorem beep_rounds : P.beep.rounds = P.r + 1 :=
  P.beep_rounds_proof

/-- **Theorem 4.6 for the basic form, the first part, for the extractors of the paper's proof.**
Under the
hypotheses of `beep_rbr`, there is a knowledge state function `st` with relaxation
`(R_{C^{≡k}}^{δ_0}, R_C^δ)` such that the condition of Definition 2.12 holds, with the errors of
`beep_rbr`, for every extractor that solves the system of the paper's proof (`IsExtractor`). -/
theorem beep_rbr_of_isExtractor (hr : 1 ≤ P.r) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) (L : ℕ → ℕ)
    (ε : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hL : ∀ j, 1 ≤ j → j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hε : ∀ j, 1 ≤ j → j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    ∃ st : KState P.beep P.StateWit (P.relInRelaxed (P.δAt δ s 0)) (relRelaxed (P.code P.r) δ),
      ∀ ext, P.IsExtractor δ s ext →
        P.beep.RBRErrors st ext (P.errors (P.epsDeep δ s (fun _ => Fintype.card F) L ε t) t p) :=
  P.beep_rbr_of_isExtractor_proof hr hδ s L ε t p hL hε ht hp

/-- **Theorem 4.6 for the basic form, the second part, for the extractors of the paper's proof.**
Under the
hypotheses of `beep_rbr_mca`, there is a knowledge state function `st` with relaxation
`(R_{C^{≡k}}^{δ_0}, R_C^δ)` such that the condition of Definition 2.12 holds, with the errors of
`beep_rbr_mca`, for every extractor that solves the system of the paper's proof. -/
theorem beep_rbr_mca_of_isExtractor (hr : 1 ≤ P.r) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) (L : ℕ → ℕ)
    (ε εM : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ) (hΔ : P.LtMinDist (P.δAt δ s 0))
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hMCA : ∀ j, 1 ≤ j → j ≤ P.r →
      (P.code j).MCAError (P.code j).allPairs (P.δAt δ s j) s (εM j))
    (hε : ∀ j, 1 ≤ j → j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    ∃ st : KState P.beep P.StateWit (P.relInRelaxed (P.δAt δ s 0)) (relRelaxed (P.code P.r) δ),
      ∀ ext, P.IsExtractor δ s ext →
        P.beep.RBRErrors st ext
          (P.errors (P.epsDeep δ s (fun j => εM j * Fintype.card F) L ε t)
            (fun j => t j + 2 * L (j - 1)) p) :=
  P.beep_rbr_mca_of_isExtractor_proof hr hδ s L ε εM t p hΔ hL hMCA hε ht hp

/-- An extractor that solves the system of the paper's proof exists, for every `δ` and `s`. So
the two statements above are not empty. -/
theorem exists_isExtractor (δ : ℝ) (s : ℕ) :
    ∃ ext : P.beep.Extractor P.StateWit, P.IsExtractor δ s ext :=
  P.exists_isExtractor_proof δ s

/-! ### The second line of the system of the extractor, and how the definitions read -/

/-- **The second line of the system (e:beep_system),** `(1 - α) w'_{1*} + α w'_{2*} = w`, follows
from its first line when `δ_0 < Δ(C)` (`hΔ`). Let `u` be a word of level `i < r` (in the proof,
the oracle `f_i`), and let `Enc(w)` be `δ_{i+1}`-close to the fold `(1 - α) u_{1*} + α u_{2*}`
(`hclose`). If the codewords of the two halves of a message `w'` of level `i` agree with the two
halves of `u` on a subset of `S_α` that misses at most `s` positions (`h`), then
`(1 - α) w'_{1*} + α w'_{2*} = w`. -/
theorem foldM_eq_of_caUpTo {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) (hΔ : P.LtMinDist (P.δAt δ s 0))
    (i : ℕ) (hi : i < P.r) (u : ι → Row P.r i → F) (α : F) (w : Row P.r (i + 1) × κ → F)
    (w' : Row P.r i × κ → F)
    (hclose : Scalar.relDist (foldW α u) ((P.code (i + 1)).enc w) ≤ P.δAt δ s (i + 1))
    (h : (P.code (i + 1)).CAUpTo (halfW false u) (halfW true u)
      {(halfM false w', halfM true w')} s (agreeSet (P.code (i + 1)) (foldW α u) w)) :
    foldM α w' = w :=
  P.foldM_eq_of_caUpTo_proof hδ s hΔ i hi u α w w' hclose h

/-- The encoding of `C_j` encodes each row with `Enc_C`: the entry of `Enc_{C_j}(g)` in the row
`b` and the column `x` is the entry `x` of the codeword of the row `b` of `g`. -/
theorem code_enc_apply (j : ℕ) (g : Row P.r j × κ → F) (x : ι) (b : Row P.r j) :
    (P.code j).enc g x b = P.enc (fun k => g (b, k)) x :=
  P.code_enc_apply_proof j g x b

/-- The fold of Section 3 with the weights of `C_j` is `(1 - α) y₁ + α y₂`: the weights are
`θ₁(α) = 1 - α` and `θ₂(α) = α`. -/
theorem code_fold {V : Type} [AddCommGroup V] [Module F V] (j : ℕ) (y₁ y₂ : V) (α : F) :
    (P.code j).fold y₁ y₂ α = (1 - α) • y₁ + α • y₂ :=
  P.code_fold_proof j y₁ y₂ α

/-- The fold of a word of level `j` is the fold of Section 3 of its two halves, for `C_{j+1}`. -/
theorem foldW_eq_fold (j : ℕ) (α : F) (u : ι → Row P.r j → F) :
    foldW α u = (P.code (j + 1)).fold (halfW false u) (halfW true u) α :=
  P.foldW_eq j α u

end Setup

/-- **The relation for the instances with `J` linear constraints** is the relation `R_{C'}` of
the paper: a tuple `inp` of `J` linear constraints, a word `f` and a message `w` are in
`relJ C.enc J` if and only if the list of the `J` constraints, `f` and `w` are in `rel C`. -/
theorem relJ_iff {F A K ι Z : Type} [Field F] [Fintype F] [AddCommGroup A] [Module F A]
    [Fintype K] [Fintype ι] [Fintype Z] (C : Scalar.Setup F A K ι Z) (J : ℕ)
    (inp : Fin J → F × (K → F)) (f : ι → A) (w : K → F) :
    (inp, f, w) ∈ relJ C.enc J ↔ (List.ofFn inp, f, w) ∈ rel C :=
  relJ_iff_proof C J inp f w

/-- **The relaxed relation for the instances with `J` linear constraints** is the relaxed
relation `R_{C'}^δ` of Definition 4.5, for the list of the `J` constraints. -/
theorem relJRelaxed_iff {F A K ι Z : Type} [Field F] [Fintype F] [AddCommGroup A] [Module F A]
    [Fintype K] [Fintype ι] [Fintype Z] (C : Scalar.Setup F A K ι Z) (J : ℕ) (δ : ℝ)
    (inp : Fin J → F × (K → F)) (f : ι → A) (w : K → F) :
    (inp, f, w) ∈ relJRelaxed C.enc J δ ↔ (List.ofFn inp, f, w) ∈ relRelaxed C δ :=
  relJRelaxed_iff_proof C J δ inp f w

/-- A word of `C_j` has `2^(r-j)` rows: a word of `C_0 = C^{≡k}` has `k = 2^r` rows, and a word
of `C_r` has one row. -/
theorem card_row (r j : ℕ) : Fintype.card (Row r j) = 2 ^ (r - j) :=
  card_row_proof r j

-- The full name of the next theorem is `BEEP.IOR.IOR.rbrKnowledgeSound_iff`: the first `IOR` is
-- the namespace of this folder and the second is the structure `IOR`. Mathlib warns when a
-- part of a name is repeated like this, and the next line switches that warning off for this
-- theorem. It has no effect on the statement.
set_option linter.dupNamespace false in
/-- **Definition 2.12 with an extractor that is any function.** Let every type `W j` of knowledge
state witnesses be nonempty. Then an IOR has round-by-round knowledge soundness with relaxation
`(Rel, Rel')` and errors `κ` if and only if there is a knowledge state function such that, in
every round `j` and for every transcript `(tr, msg)` in which the verifier is about to send its
message `c`: the probability over `c` that some witness has state `1` after `c`, while no witness
has state `1` before `c`, is at most `κ j`. -/
theorem IOR.rbrKnowledgeSound_iff {Inp Orc Wit Inp' Orc' Wit' : Type}
    (I : IOR Inp Orc Wit Inp' Orc' Wit') (W : ℕ → Type) [∀ j, Nonempty (W j)]
    (Rel : Set (Inp × Orc × W 0)) (Rel' : Set (Inp' × Orc' × W I.rounds)) (κ : ℕ → ℝ) :
    I.RBRKnowledgeSound W Rel Rel' κ ↔
      ∃ st : KState I W Rel Rel', ∀ j, j < I.rounds → ∀ (inp : Inp) (orc : Orc)
        (tr : Transcript I.Msg I.Chal j) (msg : I.Msg j),
        ((univ.filter fun c : I.Chal j =>
            (∃ w : W (j + 1), st.atProver (j + 1) inp orc (tr, msg, c) w) ∧
              ∀ w' : W j, ¬ st.atVerifier j inp orc tr msg w').card : ℝ) /
          Fintype.card (I.Chal j) ≤ κ j :=
  I.rbrKnowledgeSound_iff_proof W Rel Rel' κ

end BEEP.IOR
