-- [AI-drafted (claude-fable-5-2), 2026-12-22, after the author found that the definitions and
-- the statements of `BEEP/IORArkLib` were long to review, and asked whether so many definitions
-- are needed: this file is new. It has the 35 declarations that were in
-- `BEEP/IORArkLib/Defs.lean` until now and that the three statements of
-- `BEEP/IORArkLib/Theorem.lean` do not need: the two special cases of the last paragraph of
-- Theorem 4.6, and the description of the extractors of the paper's proof. Their text is
-- unchanged (the protocols and the extractors were AI-drafted 2026-12-16
-- and AI-revised 2026-12-18 in what is now `BEEP/IOR/Defs.lean`; `witMid` and `extractor` were
-- AI-drafted 2026-12-22). Nine headings and comments were adapted to the two files, and the
-- module documentation is put together from the parts of the documentation of
-- `BEEP/IORArkLib/Defs.lean` that were about these declarations. A separate agent then read
-- the comments of this file, and six passages were corrected; please review]
-- [AI-revised (claude-fable-5-2), 2026-12-22, in the evening, at the author's request, which
-- was to name the entries of a transcript wherever one is taken apart, as was done for
-- `claimSwitch` in `BEEP/IORArkLib/Defs.lean`: `claim`, `witAt`, `claimBatch`, `witAtBatch`
-- and `proverBatch` now take the transcript apart with a pattern, in the place of projections
-- such as `tr.2.2`, and `let` names the claim of the level before. The functions are the
-- same: a Lean proof, which is not kept in the repository, shows for each of them that it
-- equals the definition of before on all its arguments. The reading guide of
-- `BEEP/IORArkLib/Defs.lean` says what such a pattern and `let` are; please review]
-- [AI-revised (claude-fable-5-2), 2026-12-22, late in the evening, at the author's request,
-- which was to give the relations the treatment of the transcripts: `relIn` and
-- `relInRelaxed` are now written as sets of named triples, `{(c, f, w) | ...}`, in the place
-- of `{x | ...}` with `x.1`, `x.2.1` and `x.2.2`. The sets are the same: a Lean proof, which
-- is not kept in the repository, shows for each of them that it equals the definition of
-- before. The reading guide of `BEEP/IORArkLib/Defs.lean` says what the notation is; please
-- review]

-- A line starting with `--` is a comment, which Lean ignores. In this file each comment explains
-- the line, or the few lines, directly below it.

-- Load the definitions of the three statements of `BEEP/IORArkLib/Theorem.lean`, and with them
-- `BEEP/Scalar/Defs.lean`, Mathlib and ArkLib's definitions.
import BEEP.IORArkLib.Defs

/-!
# The BEEP IOR with ArkLib's definitions: the definitions of the other statements

`BEEP/IORArkLib/Defs.lean` has the definitions that the three statements of
`BEEP/IORArkLib/Theorem.lean` use: Theorem 4.6 for Construction 4.3 with its three first rounds.
This file has what the other statements of this folder, those of
`BEEP/IORArkLib/Extra/Theorem.lean`, use besides. There are 35 declarations, of three kinds.

* **The basic form of Construction 4.3** (15 declarations): its relations (`relIn`,
  `relInRelaxed`), the protocol (`Msg`, `Chal` and the two instances for it, `foldMsg`, `prevB`,
  `claim`, `verifier`, `witAt`, `prover`, `beep`), the types of its knowledge state witnesses
  (`StateWit`) and the extractors of the paper's proof (`IsExtractor`).
* **The form without a new oracle** (12 declarations): the protocol (`MsgBatch`, `ChalBatch` and
  the two instances for it, `claimBatch`, `verifierBatch`, `witAtBatch`, `proverBatch`,
  `beepBatch`), `StateWitBatch`, the errors `errorsBatch` and `IsExtractorBatch`.
* **The extractors** (8 declarations): the extractors of Definition 2.12 (`IOR.Extractor`); the
  description of the extractors of the paper's proof for Construction 4.3 (`agreeSet`, `cttOf`,
  `FoldExtracts`, `StateWitSwitch`, `IsExtractorSwitch`); and, in the second part, ArkLib's
  round-by-round extractor made from an extractor of Definition 2.12 (`witMid`, `extractor`).

**There is no need to read this file to know what `BEEP/IORArkLib/Theorem.lean` states.** None
of its three statements mentions a declaration of this file, and `lean/check-arklib.sh`
verifies it. The script also verifies that every declaration of this file is needed by one of
the statements of Theorem 4.6 that are in `BEEP/IORArkLib/Extra/Theorem.lean`. The proofs use
a part of this file: the proof of Theorem 4.6 for Construction 4.3 goes through the extractors
(the 8 declarations of the third kind). It does not go through the two special cases.

The file has no theorem. Its proofs are the line that makes `cttOf` well defined (the
polynomial `h_j` has degree at most `2`), the facts on numbers that the casts of `extractor`
need, and the instances that say that a type of verifier's messages is finite and not empty.

## The three forms of Construction 4.3

The construction of the paper is an IOR from `R_Ĉ` to `R_C` with three rounds before the folds:
Round 1 (a new oracle `f` and the out of domain sample `z`), Round 2 (queries to the input
oracle `ĝ`) and Round 3 (the batching of the linear claims). Rounds 2 and 3 can be skipped, and
the last paragraph of Theorem 4.6 is about the two cases in which they are. There is one
protocol for each case:

* `P.beepSwitch encHat Q J` is the construction with its three first rounds (it is in
  `BEEP/IORArkLib/Defs.lean`);
* `P.beepBatch J` is the construction when `Ĉ = C^{≡k}` and the prover sends no new oracle, so
  that Round 2 is skipped;
* `P.beep` is the basic form of the construction (`Ĉ = C^{≡k}`, no new oracle and one linear
  constraint), in which Rounds 2 and 3 are skipped.

The three share the fold rounds: a `Claim`, its `step`, its `output` and the honest prover's
message of a fold (`honestMsg`) are defined once, in `BEEP/IORArkLib/Defs.lean`. What a form
defines for itself is the same list for the three, with the rounds before the folds changed.
The definitions of one row of this table are variations of each other:

| | Construction 4.3 (`BEEP/IORArkLib/Defs.lean`) | no new oracle (this file) | the basic form (this file) |
|---|---|---|---|
| the prover's messages | `MsgSwitch` | `MsgBatch` | `Msg` |
| the verifier's messages | `ChalSwitch` | `ChalBatch` | `Chal` |
| what a transcript determines | `claimSwitch` | `claimBatch` | `claim`, with `foldMsg` and `prevB` |
| the verifier | `verifierSwitch` | `verifierBatch` | `verifier` |
| the honest prover's `f_i` | `witAtSwitch` | `witAtBatch` | `witAt` |
| the honest prover | `proverSwitch` | `proverBatch` | `prover` |
| the protocol | `beepSwitch` | `beepBatch` | `beep` |
| the errors of Theorem 4.6 | `errorsSwitch` | `errorsBatch` | `errors` (in `BEEP/IORArkLib/Defs.lean`) |
| the input relation and its relaxation | `relJ encHat J`, `relJRelaxed encHat J δh` | `relJ (P.code 0).enc J`, `relJRelaxed (P.code 0).enc J δ_0` (`relJ` and `relJRelaxed` are in `BEEP/IORArkLib/Defs.lean`) | `relIn`, `relInRelaxed δ_0` |
| the knowledge state witnesses | `StateWitSwitch` (this file) | `StateWitBatch` | `StateWit` |
| the extractors of the paper's proof | `IsExtractorSwitch` (this file) | `IsExtractorBatch` | `IsExtractor` |

The setting is that of `BEEP/IORArkLib/Defs.lean`. In the two special cases the input oracle is
a word of `C^{≡k}`, of level `0`. An instance of the input relation of `P.beepBatch` is a tuple
of `J` linear constraints, as for `P.beepSwitch`, and an instance of `P.beep` is one pair
`(μ, v)`.

**The rounds,** counted from `0` (item 1 of the differences in `BEEP/IORArkLib/Defs.lean` has
those of `P.beepSwitch`):

* `P.beepBatch`: round `0` is the paper's Round 1 (the prover's message is empty, the verifier
  sends `z`); round `1` is Round 3 (the prover sends `b_0`, the verifier sends `γ`); round
  `i + 2` is the fold to level `i + 1`. So it has `r + 2 = log k + 2` rounds.
* `P.beep`: round `0` is Round 1 (the prover's message is empty, the verifier sends `z`); round
  `i + 1` is the fold to level `i + 1`, and `b_0` is sent as part of the message of round `1`.
  So it has `r + 1 = log k + 1` rounds.

## Dictionary paper ↔ Lean: the rows of this file

| paper (Sections 2.4, 4 and 4.1 of `paper/main.typ`) | Lean |
|---|---|
| Definition 2.12: an extractor `E` | `ext : I.Extractor W`; as an ArkLib object, `extractor oSpec I ext` |
| the type of the witnesses of `State` after `j` rounds | `W j`; for ArkLib, `witMid I W m = W (m / 2)` after `m` messages |
| `R_{C^{≡k}}` and `R_{C^{≡k}}^δ`, for instances with one linear constraint | `P.relIn`, `P.relInRelaxed δ` |
| `R_{C^{≡k}}`, `R_{C^{≡k}}^{δ_0}`, for instances with `J` linear constraints | `relJ (P.code 0).enc J`, `relJRelaxed (P.code 0).enc J (P.δAt δ s 0)` (`relJ` and `relJRelaxed` are in `BEEP/IORArkLib/Defs.lean`) |
| Construction 4.3 when `Ĉ = C^{≡k}` and the prover sends no new oracle | `P.beepBatch J` |
| Construction 4.3 in its basic form | `P.beep` |
| `(z, μ_i, v_i, b_i, f_i)` and "the verifier's checks so far pass", after the challenge `α_i` | `P.claimBatch J inp f i tr` or, in the basic form, `P.claim μ v f i tr`: an element `c` of `P.Claim i` (in `BEEP/IORArkLib/Defs.lean`) |
| the honest prover's `f_i` (a message, the paper's bold `f_i`) | `P.witAtBatch J wit i tr`, `P.witAt wit i tr` |
| the errors without a new oracle: `κ_pin + κ_sample`, `κ_batch`, `κ_fold,i` | `P.errorsBatch (L 0) (ε 0) η t p` at `0`, `1` and `i + 1` |
| the errors of the basic form: `κ_sample`, `κ_fold,i` | `P.errors η t p` at `0` and `i` |
| the proof of Theorem 4.6: the constraint `ctt` of the fold to level `i + 1` (Definition 3.2 for `C_{i+1}`) | `P.cttOf i c fm` |
| the set `S_α` of the positions on which `Enc(w)` and `f_{i+1}` agree | `agreeSet (P.code (i + 1)) (foldW α c.f) w` |
| "the output `w'` solves the system (e:beep_system)" (without its second line) | `P.FoldExtracts δ s i c fm α w w'` |
| an extractor that is the identity before the folds and solves the system in every fold | `ext` with `P.IsExtractorSwitch encHat Q J δ s ext`, `P.IsExtractorBatch J δ s ext` or, in the basic form, `P.IsExtractor δ s ext` |

## Differences from the paper: the items of this file

The list of the differences from the paper is in the notes at the end of
`BEEP/IORArkLib/Defs.lean`. Its items 2, 10, 18 and 22 are about the definitions of this file,
and they are here, with their numbers. Two more items of that list have a part on the special
cases. Item 4: the number `J` of linear constraints is a parameter of `P.beepBatch` too. Item 8:
the theorems on the basic form ask that `ε_j` is an error bound of the zero evader of level `j`
for the levels `1, ..., r` only, and those on the two other forms for the levels `0, ..., r`.

2. **The case `k = 1`.** With `r = 0` there is no round `1` in `P.beep` in which `b_0` could be
   sent, and `P.beep` is not the protocol of the paper (its output has `b_0 = 0`). The theorems
   on the completeness and on the soundness of `P.beep` assume `1 ≤ P.r`. The two other
   protocols have a round for `b_0` for every `r`, and the theorems about them do not assume
   `1 ≤ P.r`.
10. **The two special cases are protocols of their own.** `P.beepBatch J` is not defined as
    `P.beepSwitch` with `Q = 0`, and `P.beep` is not `P.beepBatch 1`: each is defined without
    the rounds that are skipped. So `P.beepBatch 1` has the round of `γ`, which the paper skips
    when `Ĵ + Q = 1`. That the prover "can opt to not send `f`" is the choice between
    `P.beepSwitch` and `P.beepBatch`.
18. **Knowledge state witnesses are typed.** The paper leaves the witness of `State` untyped and
    puts its type in the state ("`w ∈ F^(ℓ_i)`" in the state of the proof of Theorem 4.6). Here
    the witness of a transcript of `j` rounds has the type `W j`; for the three forms `W` is
    `P.StateWitSwitch`, `P.StateWitBatch` or `P.StateWit`. ArkLib indexes these types by the
    number of messages: `witMid I W m` is `W (m / 2)`, the type `W j` for the transcripts of
    `2 * j` and of `2 * j + 1` messages.
22. **The extractors of the paper's proof.** Theorem 4.6 adds that the extractor is efficient,
    which is not formalized. In its place, `IsExtractor` describes the extractors that output a
    solution of the system (e:beep_system) of the paper's proof whenever there is one, and the
    statements `..._of_isExtractor` hold for every such extractor. `IsExtractor` differs from
    the paper's description in three points: the system has no second line
    (`(1 - α_i) w_{1*} + α_i w_{2*} = w`, which follows from the first line when `δ_0 < Δ(C)`);
    the sets `S' ⊆ S_α` have at least `|S_α| - s` elements (the paper takes exactly that many);
    and an extractor has no failure symbol `⊥`, so where the paper's extractor may fail its
    output is not constrained. `IsExtractorBatch` and `IsExtractorSwitch` say the same of the
    folds, and that the extractor is the identity in the rounds before the folds, as in the
    paper's proof.

## Reading notes

The reading guide at the end of `BEEP/IORArkLib/Defs.lean` explains the notation. Two more
points. `abbrev` is a definition that Lean unfolds automatically (`IOR.Extractor`, `witMid`).
And `P.verifier` and `P.prover` (in full, `Setup.verifier` and `Setup.prover`) are the verifier
and the honest prover of the basic form as functions, and they are fields of the record
`P.beep`; `verifier oSpec I` and `prover oSpec I`, of `BEEP/IORArkLib/Defs.lean`, are ArkLib's
verifier and ArkLib's honest prover made from a record `I`.

**The order of the definitions.** The first part starts with `IOR.Extractor`, the set
`agreeSet` and the relations `relIn` and `relInRelaxed`. Then the basic form: the messages
(`Msg`, `Chal`), what a transcript determines (`foldMsg`, `prevB`, `claim`), the verifier, the
honest prover (`witAt`, `prover`), the protocol itself (`beep`) and `StateWit`. Then the
extractors of the paper's proof (`cttOf`, `FoldExtracts`, `IsExtractor`). Then the form without
a new oracle (`MsgBatch`, `ChalBatch`, `claimBatch`, `verifierBatch`, `witAtBatch`,
`proverBatch`, `beepBatch`), and what Theorem 4.6 uses for the two forms with Round 3
(`StateWitBatch`, `StateWitSwitch`, `errorsBatch`, `IsExtractorBatch`, `IsExtractorSwitch`). The
second part has `witMid` and `extractor`.
-/

-- From here to the end of the file, definitions may use non-constructive ingredients (classical
-- logic, real numbers, an arbitrary element of a nonempty type, a sampler for a finite type
-- without a chosen enumeration), so Lean does not try to compile them into executable code.
noncomputable section

-- All names defined below get the prefix `BEEP.IORArkLib.` (e.g. `BEEP.IORArkLib.Setup.beep`),
-- so that they cannot clash with names in Mathlib, in ArkLib or in the other folders of `BEEP`.
namespace BEEP.IORArkLib

-- Classical logic: every statement may be treated as decidable (true or false). Lean needs this
-- to form `U.filter P` and `if P then _ else _` when no algorithm deciding `P` is provided.
open Classical

/-! # Part I: the two special cases, and the extractors of the paper's proof -/

-- A `section` limits the scope of the `open` and of the `variable` lines inside it: they end at
-- the line `end Protocols` below.
section Protocols

-- `open Finset` lets us write `univ`, `filter`, `card`, `Icc`, ... instead of `Finset.univ`, ...,
-- and `open Polynomial` lets us write `F[X]`, `X` and `C` for polynomials.
open Finset Polynomial

/-! ## Section 2.4: the extractors of Definition 2.12 -/

section IORDefs

-- The six types of an IOR, for the definitions of this section.
variable {Inp Orc Wit Inp' Orc' Wit' : Type}

/-- The extractors of an IOR (Definition 2.12). An extractor computes, from `(inp, oracle)`, a
transcript `tr` of `j` rounds, the prover's message `msg` and the verifier's message `c` of round
`j`, and a knowledge state witness of the transcript `(tr, msg, c)`, a knowledge state witness of
the transcript `tr`. It is any function: nothing here bounds its running time. -/
abbrev IOR.Extractor (I : IOR Inp Orc Wit Inp' Orc' Wit') (W : ℕ → Type) : Type :=
  (j : ℕ) → Inp → Orc → Transcript I.Msg I.Chal j → I.Msg j → I.Chal j → W (j + 1) → W j

end IORDefs

-- `F` is a field, `κ` indexes the messages of `C`, `ι` is the set of positions, `Z` is the set of
-- DEEP sampling points. The definitions that count or sum over them also assume that they are
-- finite (`[Fintype _]`, declared where it is needed).
variable {F κ ι Z : Type} [Field F]

/-! ## Sections 4 and 4.1: the set `S_α`, and the relations of the basic form -/

section Relations

-- `C` below is a code in the setting of Section 3, with symbols in `A` and messages indexed by
-- the finite type `K`.
variable {A K : Type} [AddCommGroup A] [Module F A] [Fintype K] [Fintype ι]

/-- The set of the positions on which the word `u` agrees with the codeword of the message `w`.
For the fold `u = (1 - α) f_{1*} + α f_{2*}` of a word `f` it is the set `S_α` of the proof of
Theorem 4.6. -/
def agreeSet (C : Scalar.Setup F A K ι Z) (u : ι → A) (w : K → F) : Finset ι :=
  univ.filter fun x => u x = C.enc w x

end Relations

namespace Setup

-- From here on `F`, `κ`, `ι` and `Z` are finite, and `Z` is not empty.
variable [Fintype F] [Fintype κ] [Fintype ι] [Fintype Z] [Nonempty Z]

-- `P` is the data of Section 4.1 (a `Setup`, defined in `BEEP/IORArkLib/Defs.lean`).
variable (P : Setup F κ ι Z)

/-- The relation `R_{C^{≡k}}` for the instances with one linear constraint: the instance is a
pair `(μ, v)`, the oracle is a word `f` of level `0` and the witness is a message of level `0`. -/
def relIn : Set ((F × (Row P.r 0 × κ → F)) × (ι → Row P.r 0 → F) × (Row P.r 0 × κ → F)) :=
  -- The set of the triples `(c, f, w)` of a pair `c = (μ, v)`, a word `f` and a message `w`
  -- for which the list of linear constraints with the one entry `c`, then `f` and `w`, are in
  -- the relation `rel`.
  {(c, f, w) | ([c], f, w) ∈ rel (P.code 0)}

/-- The relation `R_{C^{≡k}}^δ` for the instances with one linear constraint. -/
def relInRelaxed (δ : ℝ) :
    Set ((F × (Row P.r 0 × κ → F)) × (ι → Row P.r 0 → F) × (Row P.r 0 × κ → F)) :=
  {(c, f, w) | ([c], f, w) ∈ relRelaxed (P.code 0) δ}

/-! ## Construction 4.3 in its basic form

The input code is `C^{≡k}`, the prover sends no new oracle, and the instance has one linear
constraint, so that Rounds 2 and 3 are skipped (`Msg`, `Chal`, `foldMsg`, `prevB`, `claim`,
`verifier`, `witAt`, `prover`, `beep`). The definitions of the fold rounds (`FoldMsg`, `hPoly`,
`Claim`, `Claim.step`, `evaderRow`, `Claim.output`, `honestMsg`), which the three forms of the
construction use, are in `BEEP/IORArkLib/Defs.lean`. -/

/-- The prover's messages of the rounds (counted from `0`). -/
def Msg (P : Setup F κ ι Z) : ℕ → Type
  -- Round `0`, in which the verifier sends `z`: the empty message.
  | 0 => PUnit
  -- Round `1`: the reply `b_0 ∈ F^(m_0)` to `z`, and the message of the fold to level `1`.
  | 1 => (Fin (P.m 0) → F) × P.FoldMsg 1
  -- Round `j + 2`: the message of the fold to level `j + 2`.
  | j + 2 => P.FoldMsg (j + 2)

/-- The verifier's messages of the rounds: the sample `z ∈ Z` in round `0`, and a folding and
sumcheck challenge `α ∈ F` in each later round. -/
def Chal (F Z : Type) : ℕ → Type
  | 0 => Z
  | _ + 1 => F

-- The verifier's messages of each round form a finite type,
instance instFintypeChal : (j : ℕ) → Fintype (Chal F Z j)
  | 0 => inferInstanceAs (Fintype Z)
  | _ + 1 => inferInstanceAs (Fintype F)

-- which is not empty.
instance instNonemptyChal : (j : ℕ) → Nonempty (Chal F Z j)
  | 0 => inferInstanceAs (Nonempty Z)
  | _ + 1 => inferInstanceAs (Nonempty F)

/-- The part `(b_{i+1,1}, b_{i+1,2}, h_{i+1})` of the prover's message of round `i + 1`. -/
def foldMsg (P : Setup F κ ι Z) : (i : ℕ) → P.Msg (i + 1) → P.FoldMsg (i + 1)
  -- The message of round `1` is the pair of `b_0` and of the fold message.
  | 0, msg => msg.2
  | _ + 1, msg => msg

/-- The vector `b_i` that the link check of the fold to level `i + 1` uses: for `i = 0` it is the
reply `b_0` in the prover's message of round `1`, and for `i ≥ 1` it is the `b_i` of the claim. -/
def prevB (P : Setup F κ ι Z) : (i : ℕ) → P.Claim i → P.Msg (i + 1) → (Fin (P.m i) → F)
  | 0, _, msg => msg.1
  | _ + 1, c, _ => c.b

/-- **The claim after the challenge `α_i`,** for the instance `(μ, v)`, the oracle `f` and a
transcript of the rounds `0, ..., i`. -/
def claim (P : Setup F κ ι Z) (μ : F) (v : Row P.r 0 × κ → F) (f : ι → Row P.r 0 → F) :
    (i : ℕ) → Transcript P.Msg (Chal F Z) (i + 1) → P.Claim i
  -- After round `0`. Its transcript is the empty transcript and the prover's message, which is
  -- empty (the two `_` of the pattern), and the verifier's message `z`. Here
  -- `(μ_0, v_0, f_0) = (μ, v, f)`, and no check was made. The prover has not sent `b_0` yet: the
  -- entry `b` is not used (`prevB` takes `b_0` from the next message), and it is set to `0`.
  | 0, (_, _, z) => { ok := True, z := z, μ := μ, v := v, b := 0, f := f }
  -- After round `i + 1`. The transcript is the transcript `tr` of the rounds `0, ..., i`, then
  -- the prover's message `msg` and the verifier's message `α` of round `i + 1`.
  | i + 1, (tr, msg, α) =>
    -- `c` is the claim after round `i`.
    let c := P.claim μ v f i tr
    -- One fold round from `c`, with the vector `b_i` (`prevB`), the part of `msg` that is the
    -- message of the fold (`foldMsg`), and the challenge `α`.
    c.step (P.prevB i c msg) (P.foldMsg i msg) α

/-- **The verifier** of the basic form of Construction 4.3, on a transcript of the `r + 1`
rounds: if all its
checks pass, it outputs the output of the claim after `α_r`; otherwise it rejects. -/
def verifier (inp : F × (Row P.r 0 × κ → F)) (f : ι → Row P.r 0 → F)
    (tr : Transcript P.Msg (Chal F Z) (P.r + 1)) :
    Option (List (F × (Row P.r P.r × κ → F)) × (ι → Row P.r P.r → F)) :=
  if (P.claim inp.1 inp.2 f P.r tr).ok then some (P.claim inp.1 inp.2 f P.r tr).output else none

/-- The honest prover's folded witness after the challenge `α_i` (the paper's bold `f_i`, a
message of `C_i`): `f_0` is the witness, and
`f_{i+1} = (1 - α_{i+1}) f_{i,1*} + α_{i+1} f_{i,2*}`. -/
def witAt (P : Setup F κ ι Z) (wit : Row P.r 0 × κ → F) :
    (i : ℕ) → Transcript P.Msg (Chal F Z) (i + 1) → (Row P.r i × κ → F)
  -- After round `0`: no fold was made yet.
  | 0, _ => wit
  -- After round `i + 1`. The transcript is the transcript `tr` of the rounds `0, ..., i`, then
  -- the prover's message of round `i + 1`, which is not used (`_`), and the verifier's message
  -- `α`. The witness after round `i` is folded with `α`.
  | i + 1, (tr, _, α) => foldM (F := F) α (P.witAt wit i tr)

/-- **The honest prover** of the basic form of Construction 4.3: its message of round `j`, from
the instance, the
oracle, the witness and the transcript of the rounds before. -/
def prover : (j : ℕ) → F × (Row P.r 0 × κ → F) → (ι → Row P.r 0 → F) → (Row P.r 0 × κ → F) →
    Transcript P.Msg (Chal F Z) j → P.Msg j
  -- Round `0`: the empty message.
  | 0, _, _, _, _ => PUnit.unit
  -- Round `1`: the reply `b_0 = φ^(0)_z(f_0)` to `z`, and the message of the fold to level `1`.
  | 1, inp, f, wit, tr =>
    (P.φ 0 (P.claim inp.1 inp.2 f 0 tr).z wit,
      P.honestMsg 0 (P.claim inp.1 inp.2 f 0 tr) (P.witAt wit 0 tr))
  -- Round `i + 2`: the message of the fold to level `i + 2`.
  | i + 2, inp, f, wit, tr =>
    P.honestMsg (i + 1) (P.claim inp.1 inp.2 f (i + 1) tr) (P.witAt wit (i + 1) tr)

/-- **Construction 4.3 (BEEP) in its basic form,** an IOR from `R_{C^{≡k}}` (for instances with
one linear
constraint) to `R_C`, with `r + 1 = log k + 1` rounds. The instance is `(μ, v)`, the oracle is a
word `f` of level `0` and the witness is a message of level `0`. The output instance is a list of
linear constraints, the output oracle is `f_r` and the output witness is the message `f_r`, of
level `r`. -/
def beep : IOR (F × (Row P.r 0 × κ → F)) (ι → Row P.r 0 → F) (Row P.r 0 × κ → F)
    (List (F × (Row P.r P.r × κ → F))) (ι → Row P.r P.r → F) (Row P.r P.r × κ → F) where
  rounds := P.r + 1
  Msg := P.Msg
  Chal := Chal F Z
  prover := P.prover
  verifier := P.verifier
  -- The honest prover outputs its message `f_r` after the last challenge.
  proverOut := fun _ _ wit tr => P.witAt wit P.r tr

/-! ## Theorem 4.6: the knowledge state witnesses of the basic form -/

/-- The types of the knowledge state witnesses, in the basic form: a message of level `0` for the
empty transcript,
and a message of level `i` for a transcript of the rounds `0, ..., i` (after `z`, for `i = 0`,
and after the challenge `α_i` otherwise). -/
def StateWit (P : Setup F κ ι Z) : ℕ → Type
  | 0 => Row P.r 0 × κ → F
  | i + 1 => Row P.r i × κ → F

/-! ## Theorem 4.6: the extractors

The paper's proof of Theorem 4.6 describes an extractor. In the fold to a level it computes the
set `S_α` of the positions on which the codeword of its input agrees with the folded oracle, it
goes through the subsets `S' ⊆ S_α` that miss `s` positions, and for each of them it solves a
system of linear equations (e:beep_system); it outputs the first solution that it finds. The
definitions below say what it means for an extractor of Construction 4.3 to solve that system,
without its second line (`FoldExtracts`, for the three forms, and `IsExtractor`, for the basic
form). The statements `..._of_isExtractor` of `BEEP/IORArkLib/Extra/Theorem.lean` hold for every
such extractor, and `foldM_eq_of_caUpTo` says that the second line of the system follows from
the others when `δ_0 < Δ(C)`. -/

/-- The constraint `ctt = (z, v_{i,1*}, v_{i,2*}, b_{i+1,1}, b_{i+1,2}, h_{i+1})` of the fold to
level `i + 1` (Definition 3.2, for the code `C_{i+1}`): the sample, the two halves of the weights
`v_i`, and the prover's message. -/
def cttOf (P : Setup F κ ι Z) (i : ℕ) (c : P.Claim i) (fm : P.FoldMsg (i + 1)) :
    (P.code (i + 1)).Constraint where
  z := c.z
  v₁ := halfM false c.v
  v₂ := halfM true c.v
  b₁ := fm.b₁
  b₂ := fm.b₂
  h := hPoly fm.h
  -- A constraint has a polynomial of degree at most `2`. This one is
  -- `h 2 · X² + h 1 · X + h 0`, and Mathlib has the bound for a polynomial written in this order
  -- (`natDegree_quadratic_le`).
  hdeg := by
    have e : hPoly fm.h = C (fm.h 2) * X ^ 2 + C (fm.h 1) * X + C (fm.h 0) := by
      unfold hPoly
      ring
    rw [e]
    exact natDegree_quadratic_le

/-- **What an extractor has to output in the fold to level `i + 1`** (the system (e:beep_system)
of the paper's proof, without its second line). Here `c` is the claim after `α_i`, `fm` is the
prover's message, `α = α_{i+1}`, `w` is a message of level `i + 1`, and `w'` is the output, a
message of level `i`. As in the paper, the output is specified only when `Enc(w)` is
`δ_{i+1}`-close to `f_{i+1} = (1 - α) f_{i,1*} + α f_{i,2*}`. Let `S_α` be the set of the
positions on which the two agree. If some pair of the constrained code of the constraint of the
round agrees with `(f_{i,1*}, f_{i,2*})` on a subset of `S_α` that misses at most `s` positions,
then the pair `(w'_{1*}, w'_{2*})` of the halves of `w'` is such a pair. -/
def FoldExtracts (P : Setup F κ ι Z) (δ : ℝ) (s : ℕ) (i : ℕ) (c : P.Claim i)
    (fm : P.FoldMsg (i + 1)) (α : F) (w : Row P.r (i + 1) × κ → F) (w' : Row P.r i × κ → F) :
    Prop :=
  -- The assumption under which the extractor works: `Δ(f_{i+1}, Enc(w)) ≤ δ_{i+1}`.
  Scalar.relDist (foldW α c.f) ((P.code (i + 1)).enc w) ≤ P.δAt δ s (i + 1) →
    -- "Correlated agreement up to `s` positions over `S_α`" (`CAUpTo`, Section 3.1) with the
    -- constrained code says that the system has a solution for some `S'`,
    (P.code (i + 1)).CAUpTo (halfW false c.f) (halfW true c.f)
        ((P.code (i + 1)).constrainedCode (P.cttOf i c fm)) s
        (agreeSet (P.code (i + 1)) (foldW α c.f) w) →
      -- and then the halves of `w'` are a pair of the constrained code (the last two lines of
      -- the system), which agrees with the halves of `f_i` on a subset of `S_α` that misses at
      -- most `s` positions (its first line; `CAUpTo` with the set that has this one pair).
      (halfM false w', halfM true w') ∈ (P.code (i + 1)).constrainedCode (P.cttOf i c fm) ∧
        (P.code (i + 1)).CAUpTo (halfW false c.f) (halfW true c.f)
          {(halfM false w', halfM true w')} s (agreeSet (P.code (i + 1)) (foldW α c.f) w)

/-- **An extractor of the basic form of Construction 4.3 that solves the system of the paper's
proof:** in the
round of `z` it returns the witness that it receives, and in the fold to each level `i + 1 ≤ r`
its output is as `FoldExtracts` says. -/
def IsExtractor (P : Setup F κ ι Z) (δ : ℝ) (s : ℕ) (ext : P.beep.Extractor P.StateWit) : Prop :=
  (∀ (inp : F × (Row P.r 0 × κ → F)) (f : ι → Row P.r 0 → F) (tr : Transcript P.Msg (Chal F Z) 0)
      (msg : P.Msg 0) (z : Z) (w : Row P.r 0 × κ → F), ext 0 inp f tr msg z w = w) ∧
    ∀ i, i < P.r → ∀ (inp : F × (Row P.r 0 × κ → F)) (f : ι → Row P.r 0 → F)
      (tr : Transcript P.Msg (Chal F Z) (i + 1)) (msg : P.Msg (i + 1)) (α : F)
      (w : Row P.r (i + 1) × κ → F),
      P.FoldExtracts δ s i (P.claim inp.1 inp.2 f i tr) (P.foldMsg i msg) α w
        (ext (i + 1) inp f tr msg α w)

end Setup

namespace Setup

-- As above: `F`, `κ`, `ι` and `Z` are finite, `Z` is not empty, and `P` is the data of
-- Section 4.1.
variable [Fintype F] [Fintype κ] [Fintype ι] [Fintype Z] [Nonempty Z]

variable (P : Setup F κ ι Z)

/-! ## Construction 4.3 without a new oracle

The form "`Ĉ = C^{≡k}` and the prover sends no new oracle" of Construction 4.3: Round 2 is
skipped, and Round 3 batches the `J` linear constraints of the instance. The rounds, counted from
`0`: in round `0` the verifier sends `z`; in round `1` the prover sends `b_0` and the verifier
sends `γ`; round `i + 2` is the fold to level `i + 1`. -/

/-- The prover's messages of the rounds (counted from `0`), in the form without a new oracle. -/
def MsgBatch (P : Setup F κ ι Z) : ℕ → Type
  -- Round `0`, in which the verifier sends `z`: the empty message.
  | 0 => PUnit
  -- Round `1`, in which the verifier sends `γ`: the reply `b_0 ∈ F^(m_0)` to `z`.
  | 1 => Fin (P.m 0) → F
  -- Round `j + 2`: the message of the fold to level `j + 1`.
  | j + 2 => P.FoldMsg (j + 1)

/-- The verifier's messages of the rounds, in the form without a new oracle and for instances
with `J` linear constraints: the sample `z ∈ Z` in round `0`, the batching coefficients
`γ ∈ F^J` in round `1`, and a folding and sumcheck challenge `α ∈ F` in each later round. -/
def ChalBatch (F Z : Type) (J : ℕ) : ℕ → Type
  | 0 => Z
  | 1 => Fin J → F
  | _ + 2 => F

-- The verifier's messages of each round form a finite type,
instance instFintypeChalBatch (J : ℕ) : (j : ℕ) → Fintype (ChalBatch F Z J j)
  | 0 => inferInstanceAs (Fintype Z)
  | 1 => inferInstanceAs (Fintype (Fin J → F))
  | _ + 2 => inferInstanceAs (Fintype F)

-- which is not empty.
instance instNonemptyChalBatch (J : ℕ) : (j : ℕ) → Nonempty (ChalBatch F Z J j)
  | 0 => inferInstanceAs (Nonempty Z)
  | 1 => inferInstanceAs (Nonempty (Fin J → F))
  | _ + 2 => inferInstanceAs (Nonempty F)

/-- **The claim after the challenge `α_i`** (after `γ`, for `i = 0`), in the form without a new
oracle: for the instance `inp`, the oracle `f` and a transcript of the rounds `0, ..., i + 1`. -/
def claimBatch (P : Setup F κ ι Z) (J : ℕ) (inp : Fin J → F × (Row P.r 0 × κ → F))
    (f : ι → Row P.r 0 → F) :
    (i : ℕ) → Transcript P.MsgBatch (ChalBatch F Z J) (i + 2) → P.Claim i
  -- After round `1`. A transcript of the rounds `0` and `1` is a nested tuple, and the pattern
  -- below gives its entries the names of the paper. Round `0`: the prover's message is empty
  -- (the second `_`), and the verifier sent `z`. Round `1`: the prover sent `b₀` (the paper's
  -- `b_0`), and the verifier sent `γ`. The first `_` is the empty transcript, before round `0`.
  | 0, ((_, _, z), b₀, γ) =>
    -- `c₀` is the pair `(μ_0, v_0)`: the linear constraints of the instance, combined with the
    -- coefficients `γ` (`batch`).
    let c₀ := batch inp γ
    -- The claim after `γ`. No check was made yet, and `f_0` is the input oracle `f`.
    { ok := True, z := z, μ := c₀.1, v := c₀.2, b := b₀, f := f }
  -- After round `i + 2`. The transcript is the transcript `tr` of the rounds `0, ..., i + 1`,
  -- then the prover's message `fm` and the verifier's message `α` of round `i + 2`.
  | i + 1, (tr, fm, α) =>
    -- `c` is the claim after round `i + 1`.
    let c := P.claimBatch J inp f i tr
    -- One fold round from `c`, with its vector `b_i`, the message `fm` and the challenge `α`.
    c.step c.b fm α

/-- **The verifier** of the form without a new oracle, on a transcript of the `r + 2` rounds: if
all its checks pass, it outputs the output of the claim after `α_r`; otherwise it rejects. -/
def verifierBatch (J : ℕ) (inp : Fin J → F × (Row P.r 0 × κ → F)) (f : ι → Row P.r 0 → F)
    (tr : Transcript P.MsgBatch (ChalBatch F Z J) (P.r + 2)) :
    Option (List (F × (Row P.r P.r × κ → F)) × (ι → Row P.r P.r → F)) :=
  if (P.claimBatch J inp f P.r tr).ok then some (P.claimBatch J inp f P.r tr).output else none

/-- The honest prover's folded witness after the challenge `α_i`, in the form without a new
oracle: `f_0` is the witness, and `f_{i+1} = (1 - α_{i+1}) f_{i,1*} + α_{i+1} f_{i,2*}`. -/
def witAtBatch (P : Setup F κ ι Z) (J : ℕ) (wit : Row P.r 0 × κ → F) :
    (i : ℕ) → Transcript P.MsgBatch (ChalBatch F Z J) (i + 2) → (Row P.r i × κ → F)
  -- After round `1`: no fold was made yet.
  | 0, _ => wit
  -- After round `i + 2`. The transcript is the transcript `tr` of the rounds `0, ..., i + 1`,
  -- then the prover's message of round `i + 2`, which is not used (`_`), and the verifier's
  -- message `α`. The witness after round `i + 1` is folded with `α`.
  | i + 1, (tr, _, α) => foldM (F := F) α (P.witAtBatch J wit i tr)

/-- **The honest prover** of the form without a new oracle: its message of round `j`, from the
instance, the oracle, the witness and the transcript of the rounds before. -/
def proverBatch (J : ℕ) : (j : ℕ) → (Fin J → F × (Row P.r 0 × κ → F)) → (ι → Row P.r 0 → F) →
    (Row P.r 0 × κ → F) → Transcript P.MsgBatch (ChalBatch F Z J) j → P.MsgBatch j
  -- Round `0`: the empty message.
  | 0, _, _, _, _ => PUnit.unit
  -- Round `1`: the reply `b_0 = φ^(0)_z(f_0)` to the sample `z`. The transcript before it is
  -- the one of round `0`: the empty transcript and the prover's empty message (the two `_` of
  -- the pattern), and the verifier's message `z`.
  | 1, _, _, wit, (_, _, z) => P.φ 0 z wit
  -- Round `i + 2`: the message of the fold to level `i + 1`.
  | i + 2, inp, f, wit, tr =>
    P.honestMsg i (P.claimBatch J inp f i tr) (P.witAtBatch J wit i tr)

/-- **Construction 4.3 without a new oracle,** an IOR from `R_{C^{≡k}}`, for instances with `J`
linear constraints, to `R_C`, with `r + 2 = log k + 2` rounds. The instance is the tuple of the
`J` pairs `(μ̂_i, v̂_i)`, the oracle is a word `f` of level `0` and the witness is a message of
level `0`. The outputs are as in `beep`. -/
def beepBatch (J : ℕ) :
    IOR (Fin J → F × (Row P.r 0 × κ → F)) (ι → Row P.r 0 → F) (Row P.r 0 × κ → F)
      (List (F × (Row P.r P.r × κ → F))) (ι → Row P.r P.r → F) (Row P.r P.r × κ → F) where
  rounds := P.r + 2
  Msg := P.MsgBatch
  Chal := ChalBatch F Z J
  prover := P.proverBatch J
  verifier := P.verifierBatch J
  -- The honest prover outputs its message `f_r` after the last challenge.
  proverOut := fun _ _ wit tr => P.witAtBatch J wit P.r tr

/-! ## Theorem 4.6 for the forms with Round 3: the witnesses, the errors and the extractors

The types of the knowledge state witnesses of the two forms with Round 3, the errors of the
form without a new oracle (those of Construction 4.3, `errorsSwitch`, are in
`BEEP/IORArkLib/Defs.lean`), and the extractors of the paper's proof for the two forms. -/

/-- The types of the knowledge state witnesses, in the form without a new oracle: a message of
level `0` for the transcripts of at most two rounds (the empty one, after `z`, after `γ`), and a
message of level `i` for a transcript of the rounds `0, ..., i + 1` (after the challenge
`α_i`). -/
def StateWitBatch (P : Setup F κ ι Z) : ℕ → Type
  | 0 => Row P.r 0 × κ → F
  | 1 => Row P.r 0 × κ → F
  | i + 2 => Row P.r i × κ → F

/-- The types of the knowledge state witnesses, in the general form: a message of level `0` for
the transcripts of at most three rounds (the empty one, after `z`, after the queries, after
`γ`), and a message of level `i` for a transcript of the rounds `0, ..., i + 2` (after the
challenge `α_i`). -/
def StateWitSwitch (P : Setup F κ ι Z) : ℕ → Type
  | 0 => Row P.r 0 × κ → F
  | 1 => Row P.r 0 × κ → F
  | 2 => Row P.r 0 × κ → F
  | i + 3 => Row P.r i × κ → F

/-- **The errors of Theorem 4.6 in the form without a new oracle,** by round (counted from `0`),
for the list size `L₀ = L_0`, the error bound `ε₀ = ε_0`, and `η`, `T`, `p` as in `errors` (in
`BEEP/IORArkLib/Defs.lean`). The error of round `0` is `κ_pin + κ_sample`, with
`κ_pin = L_0² ε_0 / 2`; the error of round `1` is `κ_batch = 1/|F|`; and the error of round
`i + 2`, the fold to level `i + 1`, is `κ_fold,i+1`. -/
def errorsBatch (L₀ : ℕ) (ε₀ : ℝ) (η : ℕ → ℝ) (T : ℕ → ℕ) (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => (L₀ : ℝ) ^ 2 * ε₀ / 2 + P.errors η T p 0
  | 1 => 1 / Fintype.card F
  | i + 2 => P.errors η T p (i + 1)

/-- **An extractor of the form without a new oracle that solves the system of the paper's
proof:** in the rounds of `z` and of `γ` it returns the witness that it receives, and in the fold
to each level `i + 1 ≤ r` its output is as `FoldExtracts` says. -/
def IsExtractorBatch (P : Setup F κ ι Z) (J : ℕ) (δ : ℝ) (s : ℕ)
    (ext : (P.beepBatch J).Extractor P.StateWitBatch) : Prop :=
  (∀ (inp : Fin J → F × (Row P.r 0 × κ → F)) (f : ι → Row P.r 0 → F)
      (tr : Transcript P.MsgBatch (ChalBatch F Z J) 0) (msg : P.MsgBatch 0) (z : Z)
      (w : Row P.r 0 × κ → F), ext 0 inp f tr msg z w = w) ∧
    (∀ (inp : Fin J → F × (Row P.r 0 × κ → F)) (f : ι → Row P.r 0 → F)
      (tr : Transcript P.MsgBatch (ChalBatch F Z J) 1) (msg : P.MsgBatch 1) (γ : Fin J → F)
      (w : Row P.r 0 × κ → F), ext 1 inp f tr msg γ w = w) ∧
    ∀ i, i < P.r → ∀ (inp : Fin J → F × (Row P.r 0 × κ → F)) (f : ι → Row P.r 0 → F)
      (tr : Transcript P.MsgBatch (ChalBatch F Z J) (i + 2)) (msg : P.MsgBatch (i + 2)) (α : F)
      (w : Row P.r (i + 1) × κ → F),
      P.FoldExtracts δ s i (P.claimBatch J inp f i tr) msg α w (ext (i + 2) inp f tr msg α w)

/-- **An extractor of the general form that solves the system of the paper's proof:** in the
rounds of `z`, of the queries and of `γ` it returns the witness that it receives, and in the fold
to each level `i + 1 ≤ r` its output is as `FoldExtracts` says. -/
def IsExtractorSwitch (P : Setup F κ ι Z) {ιh : Type} [Fintype ιh] [Nonempty ιh]
    (encHat : (Row P.r 0 × κ → F) →ₗ[F] (ιh → F)) (Q J : ℕ) (δ : ℝ) (s : ℕ)
    (ext : (P.beepSwitch encHat Q J).Extractor P.StateWitSwitch) : Prop :=
  (∀ (inp : Fin J → F × (Row P.r 0 × κ → F)) (gHat : ιh → F)
      (tr : Transcript P.MsgSwitch (ChalSwitch F Z ιh Q J) 0) (msg : P.MsgSwitch 0) (z : Z)
      (w : Row P.r 0 × κ → F), ext 0 inp gHat tr msg z w = w) ∧
    (∀ (inp : Fin J → F × (Row P.r 0 × κ → F)) (gHat : ιh → F)
      (tr : Transcript P.MsgSwitch (ChalSwitch F Z ιh Q J) 1) (msg : P.MsgSwitch 1)
      (x : Fin Q → ιh) (w : Row P.r 0 × κ → F), ext 1 inp gHat tr msg x w = w) ∧
    (∀ (inp : Fin J → F × (Row P.r 0 × κ → F)) (gHat : ιh → F)
      (tr : Transcript P.MsgSwitch (ChalSwitch F Z ιh Q J) 2) (msg : P.MsgSwitch 2)
      (γ : Fin J ⊕ Fin Q → F) (w : Row P.r 0 × κ → F), ext 2 inp gHat tr msg γ w = w) ∧
    ∀ i, i < P.r → ∀ (inp : Fin J → F × (Row P.r 0 × κ → F)) (gHat : ιh → F)
      (tr : Transcript P.MsgSwitch (ChalSwitch F Z ιh Q J) (i + 3)) (msg : P.MsgSwitch (i + 3))
      (α : F) (w : Row P.r (i + 1) × κ → F),
      P.FoldExtracts δ s i (P.claimSwitch encHat Q J inp gHat i tr) msg α w
        (ext (i + 3) inp gHat tr msg α w)

end Setup

end Protocols

/-! # Part II: an extractor as ArkLib's round-by-round extractor -/

section ArkLib

-- Make the names of VCVio and of ArkLib available without their prefixes: `OracleComp`,
-- `OracleSpec`, and `Direction`, `FullTranscript`, ... of `ProtocolSpec`. The name `Transcript`
-- alone still means the transcripts of `BEEP/IORArkLib/Defs.lean`, because a name of the
-- current namespace comes before an opened one; ArkLib's transcripts are written
-- `(pSpec I).Transcript m`.
open OracleComp OracleSpec ProtocolSpec
-- The notation `ℝ≥0` for the nonnegative real numbers.
open scoped NNReal

-- The types of a protocol (a record `IOR` of `BEEP/IORArkLib/Defs.lean`): the instances, the
-- oracles and the witnesses of the relation that it starts from, and those of the relation that
-- it ends in.
variable {Inp Orc Wit Inp' Orc' Wit' : Type}

-- The oracle that ArkLib's prover and verifier share: `ιₒ` is the type of its queries and
-- `oSpec` gives the type of the answer to each query. BEEP has no shared oracle; `extractor`
-- below takes any `oSpec` and never queries it (item 14 of the differences in
-- `BEEP/IORArkLib/Defs.lean`).
variable {ιₒ : Type} (oSpec : OracleSpec.{0, 0} ιₒ)

/-! ## Knowledge state witnesses and extractors -/

/-- The types of the knowledge state witnesses, indexed by the number `m` of messages of a
transcript: `W (m / 2)`, the type `W j` of the first part both for the transcripts of `j`
whole rounds (`m = 2 * j`) and for those followed by a prover's message (`m = 2 * j + 1`). It is
an `abbrev`, so Lean unfolds it by itself. -/
abbrev witMid (I : IOR Inp Orc Wit Inp' Orc' Wit') (W : ℕ → Type) :
    Fin (2 * I.rounds + 1) → Type :=
  fun m => W (m.val / 2)

/-- **An extractor of Definition 2.12 as an ArkLib round-by-round extractor.** ArkLib's
extractor has one function for every message; the extractor `ext` of the first part has
one for every round, which is used at the verifier's message of the round. -/
def extractor (I : IOR Inp Orc Wit Inp' Orc' Wit') {W : ℕ → Type} (ext : I.Extractor W) :
    Extractor.RoundByRound oSpec (Inp × Orc) (W 0) (W I.rounds) (pSpec I) (witMid I W) where
  -- A witness of the empty transcript is an input witness: `W (0 / 2)` is `W 0`.
  extractIn := fun _ w => cast (congrArg W (Nat.zero_div 2)) w
  -- The message number `m`: from a witness `w` of the transcript `T` of the messages
  -- `0, ..., m` to a witness of the transcript without the message number `m`.
  extractMid := fun m stmt T w =>
    -- `if h : c then a else b` is `if c then a else b` that also names the proof `h` of `c` (in
    -- `a`) or of `¬ c` (in `b`); the proofs `by omega` below find `h` in the context.
    if h : m.val % 2 = 0 then
      -- A prover's message (`m` is even): the witness is unchanged. Its type is too:
      -- `(m + 1) / 2 = m / 2`.
      cast (congrArg W (show (m.val + 1) / 2 = m.val / 2 by omega)) w
    else
      -- A verifier's message (`m` is odd), the one of the round `j = m / 2`: the extractor
      -- `ext` of that round, applied to the instance, the oracle, the transcript of the rounds
      -- before, the two messages of the round, and the witness `w`, which has the type
      -- `W (j + 1)` because `(m + 1) / 2 = j + 1`.
      ext (m.val / 2) stmt.1 stmt.2
        (transcriptOf I (m.val / 2) (show 2 * (m.val / 2) ≤ m.val + 1 by omega) T)
        (msgOf I (m.val / 2) (show 2 * (m.val / 2) < m.val + 1 by omega) T)
        (chalOf I (m.val / 2) (show 2 * (m.val / 2) + 1 < m.val + 1 by omega) T)
        (cast (congrArg W (show (m.val + 1) / 2 = m.val / 2 + 1 by omega)) w)
  -- An output witness is a witness of the full transcript: `W I.rounds` is
  -- `W (2 * I.rounds / 2)`.
  extractOut := fun _ _ w =>
    cast (congrArg W (show I.rounds = 2 * I.rounds / 2 by omega)) w

end ArkLib

end BEEP.IORArkLib
