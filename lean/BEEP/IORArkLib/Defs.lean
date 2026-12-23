-- [AI-drafted (claude-fable-5-2), 2026-12-22, at the author's request, which was to write a
-- version of the formalization of the BEEP IOR that uses ArkLib, as an alternative to the
-- definitions of Section 2.4 that `BEEP/Fold/Defs.lean` formalizes itself: the definitions that
-- the statements of `BEEP/IORArkLib/Theorem.lean` use. ArkLib is the one of `lakefile.toml`
-- (commit `1cc8962`). The folder is `BEEP/IORArkLib` and not `BEEP/IOR-ArkLib`: with a hyphen
-- the name would have to be written `«IOR-ArkLib»` in every `import`. Please review the
-- definitions; the dictionary and the list of differences are in the module documentation.]
-- [AI-revised (claude-fable-5-2), 2026-12-22, later, after a read of the first version by a
-- separate agent: comments only. The documentation now says that ArkLib's theorems used here
-- are about guarded verifiers, what ArkLib's two notions of knowledge soundness amount to when
-- the extractor is any function (item 10), and what the composition theorems do not give.]
-- [AI-revised (claude-fable-5-2), 2026-12-22, later still, after a read of the added parts by
-- a second separate agent: comments only (the paper's numbers at commit `9f1ccd1`, which
-- statements name no extractor, what ArkLib's roadmap says of its two layers, `BEEP/IOP`
-- without a section number); please review]
-- [AI-revised (claude-fable-5-2), 2026-12-22, after the author renamed the folder `BEEP/Fold` to
-- `BEEP/IOR` (commit `452e687`): the import, the namespace that is opened (`BEEP.IOR`; it was
-- `BEEP.Fold`) and the comments below have the new names. Nothing else changed. The entries
-- above keep the name of that day; please review]
-- [AI-revised (claude-fable-5-2), 2026-12-22, later, at the author's request, which was to make
-- this folder self-contained, with in `Defs.lean` only what the statements of the main theorem
-- need and the rest in `Proof.lean`. This file no longer imports `BEEP/IOR/Defs.lean`. Its first
-- part is a copy of the definitions of that file that the statements of Theorem 4.6 need
-- (AI-drafted 2026-12-16, AI-revised 2026-12-18: the record `IOR`, the codes `C_j`, the
-- relations, the three forms of Construction 4.3, the parameters and the extractors), now in
-- the namespace `BEEP.IORArkLib`. Not copied: Definitions 2.9, 2.11 and 2.12 as the paper states
-- them (`IOR.honest`, `IOR.Complete`, `KState`, `IOR.RBRErrors`, `IOR.RBRKnowledgeSound`), which
-- only the proofs use and which are now in `BEEP/IORArkLib/Proof.lean`, and three instances
-- (`instNonemptyStateWit`, `instNonemptyStateWitBatch`, `instNonemptyStateWitSwitch`) that
-- nothing in this folder uses. Its second part is the translation to ArkLib's objects, with
-- its definitions unchanged. The module documentation and the reading guide are those of the
-- two files, merged. No definition changed; please review]
-- [AI-revised (claude-fable-5-2), 2026-12-22, later still, after the author found that the
-- definitions and the statements of this folder were long to review, and asked whether so many
-- definitions are needed: many are small variations of others. This file now has only what
-- the three statements of `BEEP/IORArkLib/Theorem.lean` need, which are Theorem 4.6 for
-- Construction 4.3 with its three first rounds: 57 of the 92 declarations. The other 35 (the
-- two special cases of the last paragraph of the theorem, which repeat the definitions of the
-- rounds, and the description of the extractors of the paper's proof) are now in
-- `BEEP/IORArkLib/Extra/Defs.lean`, with their text unchanged. The module documentation at the
-- top is shorter; its reference parts are at the end of the file, and what they say of the 35
-- declarations is in that file. Fourteen headings and comments were adapted to the definitions
-- that stay. A separate agent then read the comments of this file, and twenty-three passages were
-- corrected or completed. No definition changed; please review]
-- [AI-revised (claude-fable-5-2), 2026-12-22, in the evening, after the author found
-- `claimSwitch` hard to read and asked for a more readable form. Its two cases now take the
-- transcript apart with a pattern, which gives the messages the names of the paper (`f`, `z`,
-- `b₀`, `x`, `γ`, and `tr`, `fm`, `α` in a fold round), in the place of projections such as
-- `tr.1.1.2.2`, and `let` names the pair `(μ_0, v_0)` and the claim of the level before. The
-- function is the same: a Lean proof, which is not kept in the repository, shows that it
-- equals the definition of before on every level and every transcript, and no proof of this
-- folder changed. The reading guide says what such a pattern and `let` are. The same change
-- was made to the copy of the definition in `BEEP/IOR/Defs.lean`; please review]
-- [AI-revised (claude-fable-5-2), 2026-12-22, later in the evening, at the author's request,
-- which was to do for the other definitions of the general form, and wherever a transcript is
-- taken apart, what was done for `claimSwitch`: `witAtSwitch` and `proverSwitch` now take the
-- transcript apart with a pattern that names its entries, in the place of projections such as
-- `tr.2.2`. The functions are the same: a Lean proof, which is not kept in the repository,
-- shows for each of them that it equals the definition of before on all its arguments. The
-- same was done in `Extra/Defs.lean` and in `BEEP/IOR/Defs.lean`, and to the state functions
-- and three cases of the proofs in `Proof.lean`; please review]
-- [AI-revised (claude-fable-5-2), 2026-12-22, late in the evening, at the author's request,
-- which was to give the relations and the state of the ArkLib prover the treatment of the
-- transcripts. The relations `rel`, `relRelaxed`, `relJ`, `relJRelaxed` and `assocRel` are
-- now written as sets of named triples (or pairs), `{(inp, f, w) | ...}`, in the place of
-- `{x | ...}` with `x.1`, `x.2.1` and `x.2.2`. The four functions of `prover` take the input
-- and the state apart with a pattern, in the place of `st.1`, `st.2.1` and `st.2.2`, and
-- `let` names the honest message. The sets and the prover are the same: a Lean proof, which
-- is not kept in the repository, shows for each of them that it equals the definition of
-- before. The reading guide says what the two notations are. The same was done to the
-- relations of `Extra/Defs.lean` and of `BEEP/IOR/Defs.lean`; please review]

-- A line starting with `--` is a comment, which Lean ignores. In this file each comment explains
-- the line, or the few lines, directly below it. The reading guide at the end of the file
-- explains the notation that `BEEP/Scalar/Defs.lean` does not already explain.

-- Load the definitions of Section 3 (`BEEP/Scalar/Defs.lean`), and with them Mathlib, Lean's
-- library of formalized mathematics.
import BEEP.Scalar.Defs
-- Load ArkLib's definitions of interactive reductions and of their security: protocol
-- specifications, provers, verifiers, completeness, knowledge soundness and round-by-round
-- knowledge soundness. ArkLib builds on VCVio, a Lean library for computations that query
-- oracles and for their probabilities, which this line loads as well.
import ArkLib.OracleReduction.Security.RoundByRound

/-!
# The BEEP IOR with ArkLib's definitions: the definitions of the main theorem

Theorem 4.6 of the BEEP paper (`paper/main.typ`, Section 4.1, label `t:beep_soundness`,
"Completeness and round-by-round knowledge soundness of Construction 4.3") is formalized in this
folder with the definitions of ArkLib (`https://github.com/Verified-zkEVM/ArkLib`), a Lean
library for interactive (oracle) proofs. An interactive reduction is ArkLib's `Reduction`,
completeness is ArkLib's `Reduction.perfectCompleteness`, and round-by-round knowledge soundness
is ArkLib's `Verifier.rbrKnowledgeSoundness`.

**What this file is.** `BEEP/IORArkLib/Theorem.lean` has three statements, for Construction 4.3
with its three first rounds: it is perfectly complete, and its verifier has round-by-round
knowledge soundness with the errors of the first part of Theorem 4.6, and with those of the
second part. This file has the definitions that these three statements use, and nothing more:
`lean/check-arklib.sh` verifies that every declaration of this file is needed by one of them.
There are 57 declarations, in two parts.

* Part I (39 declarations) is the protocol: the record `IOR` in which a protocol is written,
  the relation `R_{C'}` and its relaxation, the codes `C_j`, chains of zero evaders,
  Construction 4.3 (`P.beepSwitch encHat Q J`), and the numbers `δ_j`, `ε_j^DEEP`, `κ_pin`,
  `κ_sample`, `κ_query`, `κ_batch` and `κ_fold,i` of Theorem 4.6.
* Part II (18 declarations) turns such a record into ArkLib's objects.

The file has four theorems, the facts on types that the casts of its second part need
(`typeAt_even`, `typeAt_odd`, `message_eq`, `challenge_eq`). Its other proofs are the lines that
make `Row.cons`, `encAt` and `code` well defined (an index is in range, the encoding of `C_j` is
linear and injective, the weights `(1 - α, α)` satisfy the assumption of Section 3), the
instances that say that a type of verifier's messages is finite and not empty, and in the second
part the proofs that the messages read are among those of a transcript (in `transcriptOf`,
`fullTranscriptOf` and `honestMessage`).

**What is not in this file.** The last paragraph of Theorem 4.6 is about two special cases of
Construction 4.3, in which rounds are skipped. In the first, `Ĉ = C^{≡k}` and the prover sends
no new oracle, so that Round 2 is skipped (`P.beepBatch J`). In the second, which the comments
call the *basic form*, the instance moreover has one linear constraint, so that Rounds 2 and 3
are skipped (`P.beep`). The comments call Construction 4.3 with its three first rounds, the
protocol of this file, the *general form*. Each of the two special cases is a protocol of its
own, which repeats the definitions of the rounds of the construction with fewer rounds. They
are in `BEEP/IORArkLib/Extra/Defs.lean`, together with the description of the extractors of the
paper's proof, and the statements about them are in `BEEP/IORArkLib/Extra/Theorem.lean`. These
two files are checked like this one and like `BEEP/IORArkLib/Theorem.lean`. Nothing in them is
needed to know what the three statements of `BEEP/IORArkLib/Theorem.lean` say.

## What to read to know what is proved

1. `BEEP/Scalar/Defs.lean`, for the notions of Section 3 that Theorem 4.6 uses: the relative
   distance, list decodability, the error bound of a zero evader, the MCA error, the number `N`.
2. This file, up to the line `end BEEP.IORArkLib`.
3. ArkLib's definitions. The section "ArkLib in a few lines", after that line, says what each
   of them is and in which file of ArkLib it is defined.
4. `BEEP/IORArkLib/Theorem.lean`.

There is no need to read `BEEP/IORArkLib/Proof.lean`, nor the two files of
`BEEP/IORArkLib/Extra`: Lean checks the proof of every statement of
`BEEP/IORArkLib/Theorem.lean` when it compiles that file, and `lean/check-arklib.sh` verifies
that none of these statements depends on a missing proof or on an axiom other than the three
standard ones, and that they mention only objects defined in this file, in
`BEEP/Scalar/Defs.lean`, in ArkLib, in VCVio or in Mathlib.

**After the definitions.** The reference parts of the documentation are after the line
`end BEEP.IORArkLib`: the numbers of the paper, the other formalization of Theorem 4.6, what
ArkLib brings, ArkLib in a few lines, ArkLib's two formalizations, the two dictionaries between
the paper and Lean, the list of the differences from the paper, what is not done, and a reading
guide for newcomers to Lean. A reference such as "item 14 of the differences" in a comment
below is to that list.

## Setting

* `F` is a finite field, `ι` is the finite set of positions of a word (`n = |ι|`), `κ` is the
  finite set that indexes a message of the code `C` (`ℓ = |κ|`), and `Z` is the finite nonempty
  set of DEEP sampling points.
* The linear code `C ⊂ F^n` is given by its injective linear encoding map
  `Enc_C : F^ℓ → F^n`, here `P.enc` (`P` collects the data that Section 4.1 fixes, see `Setup`).
* `k = 2^r` is the number of rows of a word of `C^{≡k}` (such as the new oracle `f` of
  Construction 4.3), and `r` is `P.r`. A *level* is a number `j ∈ {0, ..., r}`. The code of
  level `j` is `C_j = C^{≡ k/2^j}`, which has `2^(r-j)` rows.
* **Rows.** The rows of a word or of a message of level `j` are indexed by the bit strings of
  length `r - j`: `Row r j = Fin (r - j) → Bool`. The paper indexes the entries of a `k × ℓ`
  matrix by `{0,1}^(log k + log ℓ)` "so that the first bit in the index indicates the half of the
  matrix"; the row index is the part of length `log k` of this index. The rows whose first bit is
  `false` form the first half, and the others the second half.
* **Words.** A word of level `j` is a function `u : ι → Row r j → F`: `u x b` is the entry in the
  row `b` and the column `x`. The symbol at the position `x` is the column `u x`, an element of
  `F^(k/2^j)`. So the relative distance `Scalar.relDist` of two words counts the columns in which
  they differ, which is the distance of the interleaved code `C^{≡ k/2^j} ⊂ (F^(k/2^j))^n`.
* **Messages.** A message of level `j` (the paper's `k/2^j × ℓ` matrix, an element of
  `F^(ℓ_j)` with `ℓ_j = (k/2^j) ℓ`) is a function `g : Row r j × κ → F`: `g (b, k)` is the entry
  in the row `b` and the column `k` (here `k` is an element of `κ`, not the number of rows).
  Linear constraint weights `v` have the same type, and `⟨g, v⟩` is the dot product `g ⬝ᵥ v`.
  The encoding map of `C_j` encodes each row with `Enc_C` (`P.encAt j`).
* **Halves and folds.** `halfW c u` and `halfM c g` are the halves of a word and of a message:
  `c = false` gives `u_{1*}`, `g_{1*}` and `c = true` gives `u_{2*}`, `g_{2*}`. They have level
  `j + 1`. The folds `(1 - α) u_{1*} + α u_{2*}` and `(1 - α) g_{1*} + α g_{2*}` are `foldW α u`
  and `foldM α g`.
* **The codes of Section 3.** `P.code j` is the code `C_j` as Section 3 takes it
  (`Scalar.Setup`): its symbols are in `F^(k/2^j)`, its zero evader is the `j`-th one of the
  chain, and its weights are `θ₁(α) = 1 - α` and `θ₂(α) = α`. The notions of Section 3 for `C_j`
  are then `(P.code j).ListDecodable`, `(P.code j).IsErrorBound`, `(P.code j).MCAError`, ...
* **The chain of zero evaders** (Definition 4.1) is `P.φ j z : F^(ℓ_j) → F^(m_j)` with
  `m_j = P.m j`, and its link maps are `P.ψ j z`, where `P.ψ j z` is the paper's `ψ_{j+1,z}`
  (it goes from level `j + 1` to level `j`).
* **The code `Ĉ`** of Construction 4.3 is given by a linear encoding map
  `encHat : (Row r 0 × κ → F) →ₗ[F] (ιh → F)`, from the messages of level `0` (`F^(k ℓ)`) to
  the words on the finite nonempty set `ιh` of positions (`n̂ = |ιh|`). It is an argument of
  `P.beepSwitch`, not a part of `P`.
* **Instances.** An instance of the input relation of `P.beepSwitch` is a tuple of `J` linear
  constraints, a function `inp : Fin J → F × (Row r 0 × κ → F)`: `inp i` is the pair
  `(μ̂_i, v̂_i)`. An instance of the output relation is a list of pairs.
* **Protocols as records** (Section 2.4). A protocol is a record
  `I : IOR Inp Orc Wit Inp' Orc' Wit'`: its number of rounds, the types of the messages, and the
  honest prover and the verifier as functions. The rounds are counted from `0`. In round `j` the
  prover sends a message of type `I.Msg j` and then the verifier sends a uniformly random
  element of the finite nonempty type `I.Chal j`. A transcript of the first `j` rounds is an
  element of `Transcript I.Msg I.Chal j`. The record says what the protocol is. What its
  execution is, and what its completeness and its soundness are, is said by ArkLib's
  definitions, for the objects that the second part makes from the record.

## The rounds of Construction 4.3

The rounds are counted from `0`, and each of them starts with a message of the prover (item 1
of the differences). In `P.beepSwitch encHat Q J`:

* round `0` is the paper's Round 1: the prover sends the new oracle `f`, and the verifier sends
  the out of domain sample `z`;
* round `1` is Round 2: the prover sends `b_0`, its reply to `z`, and the verifier sends the
  queries `x_1, ..., x_Q`;
* round `2` is Round 3: the prover's message is empty, and the verifier sends `γ`;
* round `i + 3`, for `i < r`, is the paper's Round `i + 4`, the fold to level `i + 1`: the
  prover sends `b_{i+1,1}`, `b_{i+1,2}` and `h_{i+1}`, and the verifier sends `α_{i+1}`.

So the protocol has `r + 3 = log k + 3` rounds.

## From a record to ArkLib's objects

Construction 4.3 is the record `P.beepSwitch encHat Q J` of the first part. The second part
translates any record `I` into ArkLib's objects:

* `pSpec I` is the protocol specification: who sends what, and in which order;
* `verifier oSpec I`, `prover oSpec I` and `reduction oSpec I` are ArkLib's verifier, ArkLib's
  honest prover, and the two together;
* `assocRel` and `rbrErrors` put the relations and the errors in the form that ArkLib takes.

A statement of `BEEP/IORArkLib/Theorem.lean` is then one of ArkLib's notions for the translation
of that record: for example, completeness is
`(reduction oSpec (P.beepSwitch encHat Q J)).perfectCompleteness init impl ...`.

## The order of the definitions

**Part I.** The records of Section 2.4: `Transcript` and `IOR`. The codes `C_j` of Section 4.1:
`Row`, `Row.cons`, the halves and the folds (`halfW`, `halfM`, `foldW`, `foldM`), `Setup` (the
code `C`, the number `r` and a chain of zero evaders, Definition 4.1), `encAt`, `code` and
`LtMinDist`. The relations: `rel`, `relRelaxed` (Definition 4.5), `relJ`, `relJRelaxed`. The
fold rounds of Construction 4.3: the prover's message (`FoldMsg`, `hPoly`), what a transcript
determines (`Claim`, `Claim.step`), the output (`evaderRow`, `Claim.output`) and the honest
prover's message (`honestMsg`). The parameters of Theorem 4.6: `δAt`, `epsDeep`, `errors`.
Rounds 2 and 3: `batch`, `encRow`, `switchClaims`. Construction 4.3: `MsgSwitch`, `ChalSwitch`
with the two instances that say that its types are finite and not empty, `claimSwitch`,
`verifierSwitch`, `witAtSwitch`, `proverSwitch`, `beepSwitch`, and its errors `errorsSwitch`.

**Part II.** The protocol specification `pSpec I` (`dirAt`, `typeAt`), the four facts on its
types and the sampler of its challenges (`instSampleableChallenge`); what reads an ArkLib
transcript as a transcript of the first part (`msgOf`, `chalOf`, `transcriptOf`,
`fullTranscriptOf`); the verifier, the honest prover (`honestMessage`, `prover`) and the
reduction; and what the statements use besides: `assocRel` and `rbrErrors`.
-/

-- From here to the end of the file, definitions may use non-constructive ingredients (classical
-- logic, real numbers, an arbitrary element of a nonempty type, a sampler for a finite type
-- without a chosen enumeration), so Lean does not try to compile them into executable code.
noncomputable section

-- All names defined below get the prefix `BEEP.IORArkLib.` (e.g. `BEEP.IORArkLib.Setup.code`),
-- so that they cannot clash with names in Mathlib, in ArkLib or in the other folders of `BEEP`.
namespace BEEP.IORArkLib

-- Classical logic: every statement may be treated as decidable (true or false). Lean needs this
-- to form `if P then _ else _` when no algorithm that decides `P` is given, as in
-- `verifierSwitch`.
open Classical

/-! # Part I: the protocol (Sections 2.4 and 4.1 of the paper) -/

-- A `section` limits the scope of the `open` and of the `variable` lines inside it: they end at
-- the line `end Protocols` below.
section Protocols

-- `open Finset` lets us write `Icc` instead of `Finset.Icc`, and `open Polynomial` lets us write
-- `F[X]`, `X` and `C` for polynomials.
open Finset Polynomial

/-! ## Section 2.4: the protocols as records -/

/-- The transcripts of the first `j` rounds of a protocol in which the prover's message of round
`i` (counted from `0`) has the type `Msg i` and the verifier's message has the type `Chal i`. -/
def Transcript (Msg Chal : ℕ → Type) : ℕ → Type
  -- There is one transcript of no rounds, the empty one.
  | 0 => PUnit
  -- A transcript of `j + 1` rounds is a transcript of `j` rounds, followed by the prover's and by
  -- the verifier's message of round `j`.
  | j + 1 => Transcript Msg Chal j × Msg j × Chal j

/-- An interactive oracle reduction (Section 2.4): the prover receives `(inp, oracle, wit)`, the
verifier receives `inp` and `oracle`, and in each round the prover sends a message and the
verifier answers with a uniformly random message. `Inp`, `Orc`, `Wit` are the types of the
instances, of the oracles and of the witnesses of the relation that the reduction starts from,
and `Inp'`, `Orc'`, `Wit'` are those of the relation that it reduces to. -/
structure IOR (Inp Orc Wit Inp' Orc' Wit' : Type) where
  /-- the number of rounds (the `k` of Section 2.4, which is not the number `k = 2^r` of rows) -/
  rounds : ℕ
  /-- the type of the prover's messages of each round -/
  Msg : ℕ → Type
  /-- the type of the verifier's messages of each round -/
  Chal : ℕ → Type
  /-- the verifier's messages of a round form a finite set, -/
  [fintypeChal : ∀ j, Fintype (Chal j)]
  /-- which is not empty -/
  [nonemptyChal : ∀ j, Nonempty (Chal j)]
  /-- the honest prover: its message of round `j`, from the transcript of the rounds before -/
  prover : (j : ℕ) → Inp → Orc → Wit → Transcript Msg Chal j → Msg j
  /-- the verifier, after the last round: it rejects (`none`) or outputs a new pair
  `(inp', oracle')` -/
  verifier : Inp → Orc → Transcript Msg Chal rounds → Option (Inp' × Orc')
  /-- the witness `wit'` that the honest prover outputs -/
  proverOut : Inp → Orc → Wit → Transcript Msg Chal rounds → Wit'

-- Lean may use the two fields above to see that `I.Chal j` is finite and nonempty.
attribute [instance] IOR.fintypeChal IOR.nonemptyChal

/-! ## Section 4.1: the codes `C_j` and their halves -/

/-- The rows of a word of the code `C_j = C^{≡ 2^(r-j)}`: the bit strings of length `r - j`. The
first bit of a row says in which half of the matrix it is. -/
abbrev Row (r j : ℕ) : Type := Fin (r - j) → Bool

/-- The row of level `j` that has the first bit `c` and then the bits of the row `b` of level
`j + 1`. With `c = false` it is the row `b` of the first half, and with `c = true` the row `b` of
the second half. -/
def Row.cons {r j : ℕ} (c : Bool) (b : Row r (j + 1)) : Row r j :=
  -- In words: bit `0` of the new row is `c`, and bit `i ≥ 1` is bit `i - 1` of `b`. For example,
  -- with `r - j = 3`, `c = true` and `b = (false, true)` the new row is `(true, false, true)`.
  --
  -- A row of level `j` is a function `Fin (r - j) → Bool` (see `Row`), so we define it as the
  -- function `fun i => ...` that gives its bit number `i`. An element `i : Fin (r - j)` is a
  -- natural number `i.val` together with a proof `i.isLt : i.val < r - j`, so Lean never reads a
  -- bit outside a row.
  --
  -- When `j ≥ r`, `r - j = 0` (the subtraction of `ℕ` stops at `0`) and a row has no bits, since
  -- `Fin 0` is empty. Then there is nothing to define, and the definition below covers this case
  -- as well. (Mathlib's `Fin.cons` puts an entry in front of a function on `Fin n` and gives a
  -- function on `Fin (n + 1)`. It does not apply here: `r - j` is `r - (j + 1) + 1` only when
  -- `j < r`, and Lean does not know that.)
  fun i =>
    -- `if h : P then x else y` is `if P then x else y` that also gives a name to the proof of the
    -- condition: in the branch `then` there is `h : i.val = 0`, and in the branch `else` there is
    -- `h : ¬ i.val = 0`.
    if h : i.val = 0 then c
    -- `b` is a row of level `j + 1`, a function on `Fin (r - (j + 1))`. Its argument is built
    -- with `⟨value, proof⟩`: the number `i.val - 1`, and a proof of `i.val - 1 < r - (j + 1)`.
    -- The proof is the tactic block `by ...`: `have := i.isLt` adds the fact `i.val < r - j`, and
    -- `omega` (linear arithmetic over `ℕ` and `ℤ`, with the subtraction of `ℕ` that stops at `0`)
    -- derives the goal from it and from `h : ¬ i.val = 0`, which it finds in the context. This is
    -- why the `if` names `h`: without it the goal would be false at `i.val = 0` when `r - j = 1`,
    -- since then it reads `0 - 1 < 0`, and `0 - 1 = 0` in `ℕ`.
    else b ⟨i.val - 1, by have := i.isLt; omega⟩

-- `F` is a field, `κ` indexes the messages of `C`, `ι` is the set of positions, `Z` is the set of
-- DEEP sampling points. The definitions that count or sum over them also assume that they are
-- finite (`[Fintype _]`, declared where it is needed).
variable {F κ ι Z : Type} [Field F]

/-- A half of a word of level `j`: the rows whose first bit is `c`. `halfW false u` is the
paper's `u_{1*}` and `halfW true u` is `u_{2*}`. -/
def halfW {r j : ℕ} (c : Bool) (u : ι → Row r j → F) : ι → Row r (j + 1) → F :=
  fun x b => u x (Row.cons c b)

/-- A half of a message of level `j`: the rows whose first bit is `c`. `halfM false g` is the
paper's `g_{1*}` and `halfM true g` is `g_{2*}`. -/
def halfM {r j : ℕ} (c : Bool) (g : Row r j × κ → F) : Row r (j + 1) × κ → F :=
  fun p => g (Row.cons c p.1, p.2)

/-- The fold `(1 - α) u_{1*} + α u_{2*}` of a word of level `j`, a word of level `j + 1`. -/
def foldW {r j : ℕ} (α : F) (u : ι → Row r j → F) : ι → Row r (j + 1) → F :=
  (1 - α) • halfW false u + α • halfW true u

/-- The fold `(1 - α) g_{1*} + α g_{2*}` of a message of level `j`, a message of level `j + 1`.
Linear constraint weights are folded in the same way. -/
def foldM {r j : ℕ} (α : F) (g : Row r j × κ → F) : Row r (j + 1) × κ → F :=
  (1 - α) • halfM false g + α • halfM true g

/-- The data that Section 4.1 fixes: the code `C`, the number `r = log k` of folds, and a chain
of zero evaders (Definition 4.1). -/
structure Setup (F κ ι Z : Type) [Field F] where
  /-- the linear encoding map `Enc_C : F^ℓ → F^n` of the code `C` -/
  enc : (κ → F) →ₗ[F] (ι → F)
  /-- the encoding map is injective -/
  enc_inj : Function.Injective enc
  /-- the number `r = log k` of folds -/
  r : ℕ
  /-- the number `m_j` of entries of an output of the zero evader of level `j` -/
  m : ℕ → ℕ
  /-- the zero evader of level `j` of the chain: for every `z ∈ Z`, a linear map
  `φ^(j)_z : F^(ℓ_j) → F^(m_j)` on the messages of `C_j` -/
  φ : (j : ℕ) → Z → (Row r j × κ → F) →ₗ[F] (Fin (m j) → F)
  /-- the link map `ψ_{j+1,z} : F^(m_{j+1}) × F^(m_{j+1}) → F^(m_j)`, from level `j + 1` to level
  `j` -/
  ψ : (j : ℕ) → Z → (Fin (m (j + 1)) → F) → (Fin (m (j + 1)) → F) → (Fin (m j) → F)
  /-- the equality of Definition 4.1: `φ^(j)_z(g) = ψ_{j+1,z}(φ^(j+1)_z(g_{1*}),
  φ^(j+1)_z(g_{2*}))` for every message `g` of level `j < r` -/
  link : ∀ j, j < r → ∀ (z : Z) (g : Row r j × κ → F),
    φ j z g = ψ j z (φ (j + 1) z (halfM false g)) (φ (j + 1) z (halfM true g))

namespace Setup

-- `P` is the data of Section 4.1. Every definition below that mentions `P` takes it as its first
-- explicit argument, written with a dot: `P.code j`, `P.beepSwitch encHat Q J`, ... The two
-- exceptions are `Claim.step` and `Claim.output`, which are written with a dot after a claim:
-- `c.step ...`, `c.output`.
variable (P : Setup F κ ι Z)

/-- The encoding map of `C_j`: each row of the message is encoded with `Enc_C`. -/
def encAt (j : ℕ) : (Row P.r j × κ → F) →ₗ[F] (ι → Row P.r j → F) where
  -- The entry in the row `b` and the column `x` is the entry `x` of the codeword of the row `b`
  -- of the message.
  toFun g := fun x b => P.enc (fun k => g (b, k)) x
  -- The map is additive, because `Enc_C` is,
  map_add' g g' := by
    funext x b
    show P.enc ((fun k => g (b, k)) + fun k => g' (b, k)) x = _
    rw [map_add]
    rfl
  -- and it commutes with the multiplication by a scalar, because `Enc_C` does.
  map_smul' a g := by
    funext x b
    show P.enc (a • fun k => g (b, k)) x = _
    rw [map_smul]
    rfl

/-- The code `C_j = C^{≡ 2^(r-j)}` in the setting of Section 3 (`Scalar.Setup`): its symbols are
the columns, in `F^(2^(r-j))`; its zero evader is the one of level `j` of the chain; and its
weights are `θ₁(α) = 1 - α` and `θ₂(α) = α`, as Section 4.1 fixes them. -/
def code (j : ℕ) : Scalar.Setup F (Row P.r j → F) (Row P.r j × κ) ι Z where
  m := P.m j
  enc := P.encAt j
  -- The encoding map of `C_j` is injective, because `Enc_C` is: if two messages have the same
  -- codeword, then each of their rows has the same codeword of `C`.
  enc_inj := by
    intro g g' h
    funext p
    have h1 : P.enc (fun k => g (p.1, k)) = P.enc (fun k => g' (p.1, k)) := by
      funext x
      exact congrFun (congrFun h x) p.1
    exact congrFun (P.enc_inj h1) p.2
  -- `θ₁(α) = a₁ + α d₁ = 1 - α` and `θ₂(α) = a₂ + α d₂ = α`.
  a₁ := 1
  d₁ := -1
  a₂ := 0
  d₂ := 1
  -- The assumption `a₁ d₂ ≠ a₂ d₁` of Section 3 is `1 ≠ 0`.
  det_ne := by simp
  φ := P.φ j

/-- `x < Δ(C)`: every two distinct codewords of `C` are at relative distance more than `x`. -/
def LtMinDist [Fintype ι] (x : ℝ) : Prop :=
  ∀ c c' : κ → F, c ≠ c' → x < Scalar.relDist (P.enc c) (P.enc c')

end Setup

/-! ## Sections 4 and 4.1: the relations -/

section Relations

-- `C` below is a code in the setting of Section 3, with symbols in `A` and messages indexed by
-- the finite type `K`.
variable {A K : Type} [AddCommGroup A] [Module F A] [Fintype K] [Fintype ι]

/-- **The relation `R_{C'}`** of Section 4, for a code `C'`. An instance is a list of pairs
`(μ_i, v_i)` (the paper's number `J` is the length of the list), an oracle is a word `f`, and a
witness is a message `w` (the paper's bold `f`). The triple is in the relation when
`f = Enc_{C'}(w)` and `⟨w, v_i⟩ = μ_i` for every `i`. -/
def rel (C : Scalar.Setup F A K ι Z) : Set (List (F × (K → F)) × (ι → A) × (K → F)) :=
  -- The set of the triples `(inp, f, w)` of a list `inp`, a word `f` and a message `w` that
  -- satisfy the two conditions. An entry `c` of the list is a pair `(μ_i, v_i)`: `c.1` is `μ_i`
  -- and `c.2` is `v_i`.
  {(inp, f, w) | f = C.enc w ∧ ∀ c ∈ inp, w ⬝ᵥ c.2 = c.1}

/-- **The relaxed relation `R_{C'}^δ` (Definition 4.5):** the same as `R_{C'}`, with
`Δ(f, Enc_{C'}(w)) ≤ δ` in place of `f = Enc_{C'}(w)`. -/
def relRelaxed (C : Scalar.Setup F A K ι Z) (δ : ℝ) :
    Set (List (F × (K → F)) × (ι → A) × (K → F)) :=
  {(inp, f, w) | Scalar.relDist f (C.enc w) ≤ δ ∧ ∀ c ∈ inp, w ⬝ᵥ c.2 = c.1}

/-- **The relation `R_{C'}` for the instances with `J` linear constraints,** for a code `C'` that
is given by its encoding map `enc`. An instance is a tuple of `J` pairs `(μ_i, v_i)`, an oracle
is a word `f` and a witness is a message `w`. The triple is in the relation when `f = Enc_{C'}(w)`
and `⟨w, v_i⟩ = μ_i` for every `i`. Construction 4.3 uses it for `C' = Ĉ` (`enc = encHat`), and
its special case without a new oracle for `C' = C^{≡k}` (`enc = (P.code 0).enc`). When `enc` is
the encoding map of a code of Section 3, such as `C^{≡k}`, it is `rel` for the list of the `J`
pairs (`relJ_iff` in `BEEP/IORArkLib/Extra/Theorem.lean`). -/
def relJ (enc : (K → F) → (ι → A)) (J : ℕ) :
    Set ((Fin J → F × (K → F)) × (ι → A) × (K → F)) :=
  -- The set of the triples `(inp, f, w)` of a tuple `inp`, a word `f` and a message `w` that
  -- satisfy the two conditions. The entry `inp i` of the tuple is the pair `(μ_i, v_i)`:
  -- `(inp i).1` is `μ_i` and `(inp i).2` is `v_i`.
  {(inp, f, w) | f = enc w ∧ ∀ i, w ⬝ᵥ (inp i).2 = (inp i).1}

/-- **The relaxed relation `R_{C'}^δ` for the instances with `J` linear constraints**
(Definition 4.5): the same as `relJ`, with `Δ(f, Enc_{C'}(w)) ≤ δ` in place of
`f = Enc_{C'}(w)`. -/
def relJRelaxed (enc : (K → F) → (ι → A)) (J : ℕ) (δ : ℝ) :
    Set ((Fin J → F × (K → F)) × (ι → A) × (K → F)) :=
  {(inp, f, w) | Scalar.relDist f (enc w) ≤ δ ∧ ∀ i, w ⬝ᵥ (inp i).2 = (inp i).1}

end Relations

namespace Setup

-- From here on `F`, `κ`, `ι` and `Z` are finite, and `Z` is not empty.
variable [Fintype F] [Fintype κ] [Fintype ι] [Fintype Z] [Nonempty Z]

-- `P` is again the data of Section 4.1.
variable (P : Setup F κ ι Z)

/-! ## Construction 4.3: the fold rounds

The prover's message of a fold (`FoldMsg`, `hPoly`), what a transcript determines (`Claim`,
`Claim.step`), the output (`evaderRow`, `Claim.output`) and the honest prover's message
(`honestMsg`). The rounds before the folds, and the protocol itself, come after them. -/

/-- The prover's message of the fold to level `j` (the paper's Round `j + 3`): the vectors
`b_{j,1}, b_{j,2} ∈ F^(m_j)` and the polynomial `h_j ∈ F^{<3}[X]`, given by its coefficients. -/
structure FoldMsg (P : Setup F κ ι Z) (j : ℕ) where
  /-- the vector `b_{j,1}`, supposedly `φ^(j)_z(f_{j-1,1*})` -/
  b₁ : Fin (P.m j) → F
  /-- the vector `b_{j,2}`, supposedly `φ^(j)_z(f_{j-1,2*})` -/
  b₂ : Fin (P.m j) → F
  /-- the coefficients of `1`, `X` and `X²` in the polynomial `h_j` -/
  h : Fin 3 → F

/-- The polynomial `h 0 + h 1 · X + h 2 · X²` with the coefficients `h`. -/
def hPoly (h : Fin 3 → F) : F[X] := C (h 0) + C (h 1) * X + C (h 2) * X ^ 2

/-- What the instance, the oracle and the transcript determine after the challenge `α_i` (for
`i = 0`: after `γ`; in the basic form of `BEEP/IORArkLib/Extra/Defs.lean`, after `z`): the
sample `z`, the value `μ_i`, the weights `v_i`, the vector `b_i`, the
oracle `f_i`, and whether the verifier's checks of the rounds so far pass. -/
structure Claim (P : Setup F κ ι Z) (i : ℕ) where
  /-- the verifier's checks of the fold rounds to the levels `1, ..., i` pass -/
  ok : Prop
  /-- the sample `z` -/
  z : Z
  /-- the value `μ_i` -/
  μ : F
  /-- the weights `v_i` of the linear constraint, of level `i` -/
  v : Row P.r i × κ → F
  /-- the vector `b_i ∈ F^(m_i)` (for `i = 0`, the claim after `γ` has the reply `b_0` of the
  prover; in the basic form of `BEEP/IORArkLib/Extra/Defs.lean` the claim after `z` does not
  have `b_0` yet) -/
  b : Fin (P.m i) → F
  /-- the oracle `f_i`, a word of level `i` -/
  f : ι → Row P.r i → F

/-- **One fold round** (the paper's Round `j + 3` with `j = i + 1`): from the claim `c` after
`α_i`, the vector `b_i` of the link check, the prover's message `fm = (b_{i+1,1}, b_{i+1,2},
h_{i+1})` and the challenge `α = α_{i+1}`, the claim after `α_{i+1}`. The vector `b_i` is an
argument of its own (`bprev`) because in the basic form of `BEEP/IORArkLib/Extra/Defs.lean` the
claim after `z` does not have `b_0` yet; `claimSwitch` below passes the `b` of the claim. -/
def Claim.step {P : Setup F κ ι Z} {i : ℕ} (c : P.Claim i) (bprev : Fin (P.m i) → F)
    (fm : P.FoldMsg (i + 1)) (α : F) : P.Claim (i + 1) where
  -- The verifier's two checks: `h_{i+1}(0) + h_{i+1}(1) = μ_i`, and the link check
  -- `ψ_{i+1,z}(b_{i+1,1}, b_{i+1,2}) = b_i`.
  ok := c.ok ∧ (hPoly fm.h).eval 0 + (hPoly fm.h).eval 1 = c.μ ∧ P.ψ i c.z fm.b₁ fm.b₂ = bprev
  z := c.z
  -- `μ_{i+1} = h_{i+1}(α_{i+1})`.
  μ := (hPoly fm.h).eval α
  -- `v_{i+1} = (1 - α) v_{i,1*} + α v_{i,2*}`.
  v := foldM α c.v
  -- `b_{i+1} = (1 - α) b_{i+1,1} + α b_{i+1,2}`.
  b := (1 - α) • fm.b₁ + α • fm.b₂
  -- `f_{i+1} = (1 - α) f_{i,1*} + α f_{i,2*}`.
  f := foldW α c.f

/-- Row `n` of the matrix of `φ^(j)_z`: its entry at `k` is entry `n` of the image of the `k`-th
unit vector. So `⟨g, row n⟩` is entry `n` of `φ^(j)_z(g)`. -/
def evaderRow (j : ℕ) (z : Z) (n : Fin (P.m j)) : Row P.r j × κ → F :=
  fun k => P.φ j z (Pi.single k 1) n

/-- **The output `(inp', oracle')`** for the claim after `α_i` (the construction uses it for
`i = r`): `inp'` is the list of the linear constraint `(μ_i, v_i)` and of the `m_i` linear
constraints `(b_{i,n}, row n of φ^(i)_z)`, which say `⟨·, v_i⟩ = μ_i` and `φ^(i)_z(·) = b_i`; and
`oracle'` is `f_i`. -/
def Claim.output {P : Setup F κ ι Z} {i : ℕ} (c : P.Claim i) :
    List (F × (Row P.r i × κ → F)) × (ι → Row P.r i → F) :=
  ((c.μ, c.v) :: List.ofFn fun n : Fin (P.m i) => (c.b n, P.evaderRow i c.z n), c.f)

/-- **The honest prover's message of the fold to level `i + 1`,** from the claim `c` after `α_i`
and its message `w = f_i`: `b_{i+1,1} = φ^(i+1)_z(f_{i,1*})`, `b_{i+1,2} = φ^(i+1)_z(f_{i,2*})`,
and the polynomial `h_{i+1}(X) = ⟨(1 - X) f_{i,1*} + X f_{i,2*}, (1 - X) v_{i,1*} + X v_{i,2*}⟩`. -/
def honestMsg (i : ℕ) (c : P.Claim i) (w : Row P.r i × κ → F) : P.FoldMsg (i + 1) where
  b₁ := P.φ (i + 1) c.z (halfM false w)
  b₂ := P.φ (i + 1) c.z (halfM true w)
  -- The polynomial is `Scalar.Setup.pairPoly` for the code `C_{i+1}`, whose weights are
  -- `(1 - X, X)`; the prover sends its coefficients of `1`, `X` and `X²`.
  h := fun n => ((P.code (i + 1)).pairPoly (halfM false w) (halfM true w) (halfM false c.v)
    (halfM true c.v)).coeff n

/-! ## Theorem 4.6: the parameters -/

/-- The proximity parameter `δ_j = δ + (r - j) · s/n` of level `j`. -/
def δAt (δ : ℝ) (s : ℕ) (j : ℕ) : ℝ := δ + ((P.r - j : ℕ) : ℝ) * s / Fintype.card ι

/-- The number `ε_j^DEEP = (M_j · L_j)³ · ε_j / (t_j (t_j - 1)(t_j - N_j))` of Theorem 4.6, where
`N_j = max(2, 1 + δ_j n/(s + 1))`. In the first part of the theorem `M_j = |F|`, and in the
second part `M_j = ε_MCA,j · |F|`. -/
def epsDeep (δ : ℝ) (s : ℕ) (M : ℕ → ℝ) (L : ℕ → ℕ) (ε : ℕ → ℝ) (t : ℕ → ℕ) (j : ℕ) : ℝ :=
  (M j * L j) ^ 3 * ε j /
    (t j * (t j - 1) * (t j - Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s))

/-- **The numbers `κ_sample` and `κ_fold,i` of Theorem 4.6,** for the numbers `η_j` in the place
of `ε_j^DEEP`, the thresholds `T_j` and the parameters `p_j`. The value at `0` is
`κ_sample = ∑_{j ∈ [r]} η_j / p_j^(j-1)`. The value at `i + 1` is the error of the fold to level
`i + 1`, `κ_fold,i+1 = (T_{i+1} - 1)/|F| + ∑_{j=i+2}^r (⌈p_j |F|⌉ - 1)/|F|`. In the first part
of the theorem `T_j = t_j`, and in the second part `T_j = t_j + 2 L_{j-1}`. `errorsSwitch` below
puts these numbers in the rounds of Construction 4.3. (The index is the number of the round in
the basic form of `BEEP/IORArkLib/Extra/Defs.lean`, which has only the round of `z` and the
folds.) -/
def errors (η : ℕ → ℝ) (T : ℕ → ℕ) (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => ∑ j ∈ Icc 1 P.r, η j / p j ^ (j - 1)
  | i + 1 => ((T (i + 1) : ℝ) - 1) / Fintype.card F +
      ∑ j ∈ Icc (i + 2) P.r, ((⌈p j * Fintype.card F⌉₊ : ℝ) - 1) / Fintype.card F

end Setup

/-! ## Rounds 2 and 3 of Construction 4.3: the linear claims and their batching

Round 2 adds, to the linear constraints of the instance, one linear claim for each query to the
input oracle (`switchClaims`, with the rows `encRow` of the encoding matrix of `Ĉ`), and Round 3
combines all these claims into one (`batch`). -/

section Batching

-- `K` indexes a message, `β` indexes a family of linear claims, and `ιh` is the set of the
-- positions of the code `Ĉ`.
variable {K β ιh : Type}

/-- **The batching of Round 3.** A linear claim on a message `g` is a pair `(μ, v)`, which says
`⟨g, v⟩ = μ`. For the claims `cl b = (μ_b, v_b)` and the coefficients `γ`, this is the claim
`(∑_b γ_b μ_b, ∑_b γ_b v_b)`, the paper's `(μ_0, v_0)`. -/
def batch [Fintype β] (cl : β → F × (K → F)) (γ : β → F) : F × (K → F) :=
  (∑ b, γ b * (cl b).1, ∑ b, γ b • (cl b).2)

/-- Row `x` of the encoding matrix `M_Ĉ` of a code that is given by its linear encoding map: its
entry at `k` is entry `x` of the codeword of the `k`-th unit vector. So `⟨g, row x⟩` is entry `x`
of the codeword of `g`. -/
def encRow (enc : (K → F) →ₗ[F] (ιh → F)) (x : ιh) : K → F :=
  fun k => enc (Pi.single k 1) x

/-- **The linear claims (e:codeswitch_lin_claims) of Round 2,** for the instance `inp`, the
oracle `gHat` (the paper's `ĝ`) and the queries `x_1, ..., x_Q`: the `Ĵ` linear constraints
`(μ̂_i, v̂_i)` of the instance, and the `Q` claims `(ĝ(x_i), row x_i of M_Ĉ)`, which say
`(M_Ĉ)_{x_i} · g = ĝ(x_i)` of a message `g`. They are indexed by the disjoint union
`Fin J ⊕ Fin Q` of the two index sets. -/
def switchClaims (encHat : (K → F) →ₗ[F] (ιh → F)) {Q J : ℕ} (inp : Fin J → F × (K → F))
    (gHat : ιh → F) (x : Fin Q → ιh) : Fin J ⊕ Fin Q → F × (K → F) :=
  -- `Sum.elim a b` is the function on the disjoint union that is `a` on the first part and `b`
  -- on the second.
  Sum.elim inp fun q => (gHat (x q), encRow encHat (x q))

end Batching

namespace Setup

-- As above: `F`, `κ`, `ι` and `Z` are finite, `Z` is not empty, and `P` is the data of
-- Section 4.1.
variable [Fintype F] [Fintype κ] [Fintype ι] [Fintype Z] [Nonempty Z]

variable (P : Setup F κ ι Z)

/-! ## Construction 4.3, with its three first rounds

The input code `Ĉ ⊂ F^(n̂)` is given by a linear encoding map `encHat : F^(kℓ) → F^(n̂)`, where
`ιh` is the set of its positions (`n̂ = |ιh|`); `Q` is the number of queries and `J` the number
of linear constraints of an instance. The rounds, counted from `0`: in round `0` the prover sends
the new oracle `f` and the verifier sends `z`; in round `1` the prover sends `b_0` and the
verifier sends the queries `x_1, ..., x_Q`; in round `2` the prover sends the empty message and
the verifier sends `γ`; round `i + 3` is the fold to level `i + 1`. -/

/-- The prover's messages of the rounds (counted from `0`), in the general form. -/
def MsgSwitch (P : Setup F κ ι Z) : ℕ → Type
  -- Round `0`, in which the verifier sends `z`: the new oracle `f`, a word of level `0`.
  | 0 => ι → Row P.r 0 → F
  -- Round `1`, in which the verifier sends the queries: the reply `b_0 ∈ F^(m_0)` to `z`.
  | 1 => Fin (P.m 0) → F
  -- Round `2`, in which the verifier sends `γ`: the empty message.
  | 2 => PUnit
  -- Round `j + 3`: the message of the fold to level `j + 1`.
  | j + 3 => P.FoldMsg (j + 1)

/-- The verifier's messages of the rounds, in the general form: the sample `z ∈ Z` in round `0`,
the queries `x_1, ..., x_Q ∈ [n̂]` in round `1`, the batching coefficients `γ ∈ F^(J+Q)` in round
`2` (indexed by the disjoint union of the two index sets), and a folding and sumcheck challenge
`α ∈ F` in each later round. -/
def ChalSwitch (F Z ιh : Type) (Q J : ℕ) : ℕ → Type
  | 0 => Z
  | 1 => Fin Q → ιh
  | 2 => Fin J ⊕ Fin Q → F
  | _ + 3 => F

-- The verifier's messages of each round form a finite type,
instance instFintypeChalSwitch {ιh : Type} [Fintype ιh] (Q J : ℕ) :
    (j : ℕ) → Fintype (ChalSwitch F Z ιh Q J j)
  | 0 => inferInstanceAs (Fintype Z)
  | 1 => inferInstanceAs (Fintype (Fin Q → ιh))
  | 2 => inferInstanceAs (Fintype (Fin J ⊕ Fin Q → F))
  | _ + 3 => inferInstanceAs (Fintype F)

-- which is not empty, when the code `Ĉ` has at least one position.
instance instNonemptyChalSwitch {ιh : Type} [Nonempty ιh] (Q J : ℕ) :
    (j : ℕ) → Nonempty (ChalSwitch F Z ιh Q J j)
  | 0 => inferInstanceAs (Nonempty Z)
  | 1 => inferInstanceAs (Nonempty (Fin Q → ιh))
  | 2 => inferInstanceAs (Nonempty (Fin J ⊕ Fin Q → F))
  | _ + 3 => inferInstanceAs (Nonempty F)

/-- **The claim after the challenge `α_i`** (after `γ`, for `i = 0`), in the general form: for
the instance `inp`, the oracle `gHat` (the paper's `ĝ`) and a transcript of the rounds
`0, ..., i + 2`. -/
def claimSwitch (P : Setup F κ ι Z) {ιh : Type} (encHat : (Row P.r 0 × κ → F) →ₗ[F] (ιh → F))
    (Q J : ℕ) (inp : Fin J → F × (Row P.r 0 × κ → F)) (gHat : ιh → F) :
    (i : ℕ) → Transcript P.MsgSwitch (ChalSwitch F Z ιh Q J) (i + 3) → P.Claim i
  -- After round `2`. A transcript of the rounds `0`, `1` and `2` is a nested tuple, and the
  -- pattern below gives its entries the names of the paper. Round `0`: the prover sent the new
  -- oracle `f`, and the verifier sent `z`. Round `1`: the prover sent `b₀` (the paper's `b_0`),
  -- and the verifier sent the queries `x`. Round `2`: the prover's message is empty (the second
  -- `_`), and the verifier sent `γ`. The first `_` is the empty transcript, before round `0`.
  | 0, (((_, f, z), b₀, x), _, γ) =>
    -- `c₀` is the pair `(μ_0, v_0)`: the linear claims of Round 2 for the queries `x`
    -- (`switchClaims`), combined with the coefficients `γ` (`batch`).
    let c₀ := batch (switchClaims encHat inp gHat x) γ
    -- The claim after `γ`. No check was made yet, and `f_0` is the new oracle `f`.
    { ok := True, z := z, μ := c₀.1, v := c₀.2, b := b₀, f := f }
  -- After round `i + 3`. The transcript is the transcript `tr` of the rounds `0, ..., i + 2`,
  -- then the prover's message `fm` and the verifier's message `α` of round `i + 3`.
  | i + 1, (tr, fm, α) =>
    -- `c` is the claim after round `i + 2`.
    let c := P.claimSwitch encHat Q J inp gHat i tr
    -- One fold round from `c`, with its vector `b_i`, the message `fm` and the challenge `α`.
    c.step c.b fm α

/-- **The verifier** of the general form, on a transcript of the `r + 3` rounds: if all its
checks pass, it outputs the output of the claim after `α_r`; otherwise it rejects. -/
def verifierSwitch {ιh : Type} (encHat : (Row P.r 0 × κ → F) →ₗ[F] (ιh → F)) (Q J : ℕ)
    (inp : Fin J → F × (Row P.r 0 × κ → F)) (gHat : ιh → F)
    (tr : Transcript P.MsgSwitch (ChalSwitch F Z ιh Q J) (P.r + 3)) :
    Option (List (F × (Row P.r P.r × κ → F)) × (ι → Row P.r P.r → F)) :=
  if (P.claimSwitch encHat Q J inp gHat P.r tr).ok then
    some (P.claimSwitch encHat Q J inp gHat P.r tr).output
  else none

/-- The honest prover's folded witness after the challenge `α_i`, in the general form: `f_0` is
the witness, and `f_{i+1} = (1 - α_{i+1}) f_{i,1*} + α_{i+1} f_{i,2*}`. -/
def witAtSwitch (P : Setup F κ ι Z) {ιh : Type} (Q J : ℕ) (wit : Row P.r 0 × κ → F) :
    (i : ℕ) → Transcript P.MsgSwitch (ChalSwitch F Z ιh Q J) (i + 3) → (Row P.r i × κ → F)
  -- After round `2`: no fold was made yet.
  | 0, _ => wit
  -- After round `i + 3`. The transcript is the transcript `tr` of the rounds `0, ..., i + 2`,
  -- then the prover's message of round `i + 3`, which is not used (`_`), and the verifier's
  -- message `α`. The witness after round `i + 2` is folded with `α`.
  | i + 1, (tr, _, α) => foldM (F := F) α (P.witAtSwitch Q J wit i tr)

/-- **The honest prover** of the general form: its message of round `j`, from the instance, the
oracle, the witness and the transcript of the rounds before. -/
def proverSwitch {ιh : Type} (encHat : (Row P.r 0 × κ → F) →ₗ[F] (ιh → F)) (Q J : ℕ) :
    (j : ℕ) → (Fin J → F × (Row P.r 0 × κ → F)) → (ιh → F) → (Row P.r 0 × κ → F) →
      Transcript P.MsgSwitch (ChalSwitch F Z ιh Q J) j → P.MsgSwitch j
  -- Round `0`: the new oracle `f = Enc_{C^{≡k}}(wit)`, the codeword of the witness in `C_0`.
  | 0, _, _, wit, _ => P.encAt 0 wit
  -- Round `1`: the reply `b_0 = φ^(0)_z(f_0)` to the sample `z`. The transcript before it is
  -- the one of round `0`: the empty transcript and the new oracle, which are not used here (the
  -- two `_` of the pattern), and the verifier's message `z`.
  | 1, _, _, wit, (_, _, z) => P.φ 0 z wit
  -- Round `2`: the empty message.
  | 2, _, _, _, _ => PUnit.unit
  -- Round `i + 3`: the message of the fold to level `i + 1`.
  | i + 3, inp, gHat, wit, tr =>
    P.honestMsg i (P.claimSwitch encHat Q J inp gHat i tr) (P.witAtSwitch Q J wit i tr)

/-- **Construction 4.3 (the BEEP IOR),** an IOR from `R_Ĉ`, for instances with `J` linear
constraints, to `R_C`, with `r + 3 = log k + 3` rounds and `Q` queries. The instance is the tuple
of the `J` pairs `(μ̂_i, v̂_i)`, the oracle is a word `ĝ ∈ F^(n̂)` and the witness is a message
of level `0`. The output instance is a list of linear constraints, the output oracle is `f_r`
and the output witness is the message `f_r`, of level `r`. -/
def beepSwitch {ιh : Type} [Fintype ιh] [Nonempty ιh]
    (encHat : (Row P.r 0 × κ → F) →ₗ[F] (ιh → F)) (Q J : ℕ) :
    IOR (Fin J → F × (Row P.r 0 × κ → F)) (ιh → F) (Row P.r 0 × κ → F)
      (List (F × (Row P.r P.r × κ → F))) (ι → Row P.r P.r → F) (Row P.r P.r × κ → F) where
  rounds := P.r + 3
  Msg := P.MsgSwitch
  Chal := ChalSwitch F Z ιh Q J
  prover := P.proverSwitch encHat Q J
  verifier := P.verifierSwitch encHat Q J
  -- The honest prover outputs its message `f_r` after the last challenge.
  proverOut := fun _ _ wit tr => P.witAtSwitch Q J wit P.r tr

/-! ## Theorem 4.6: the errors of Construction 4.3 -/

/-- **The errors of Theorem 4.6,** by round (counted from `0`), for the list size `L₀ = L_0`,
the error bound `ε₀ = ε_0`, the proximity parameter `δh = δ̂`, the number `Q` of queries, and
`η`, `T`, `p` as in `errors`. The error of round `0` is `κ_pin + κ_sample`, with
`κ_pin = L_0² ε_0 / 2`; the error of round `1` is `κ_query = (1 - δ̂)^Q`; the error of round `2`
is `κ_batch = 1/|F|`; and the error of round `i + 3`, the fold to level `i + 1`, is
`κ_fold,i+1`. -/
def errorsSwitch (L₀ : ℕ) (ε₀ : ℝ) (δh : ℝ) (Q : ℕ) (η : ℕ → ℝ) (T : ℕ → ℕ) (p : ℕ → ℝ) :
    ℕ → ℝ
  | 0 => (L₀ : ℝ) ^ 2 * ε₀ / 2 + P.errors η T p 0
  | 1 => (1 - δh) ^ Q
  | 2 => 1 / Fintype.card F
  | i + 3 => P.errors η T p (i + 1)

end Setup

end Protocols

/-! # Part II: a protocol as ArkLib's objects -/

section ArkLib

-- Make the names of VCVio and of ArkLib available without their prefixes: `OracleComp`,
-- `OracleSpec`, and `Direction`, `FullTranscript`, ... of `ProtocolSpec`. The name `Transcript`
-- alone still means the transcripts of the first part, because a name of the current namespace
-- comes before an opened one; ArkLib's transcripts are written `(pSpec I).Transcript m`.
open OracleComp OracleSpec ProtocolSpec
-- The notation `ℝ≥0` for the nonnegative real numbers.
open scoped NNReal

-- The types of a protocol (a record `IOR` of the first part): the instances, the oracles and
-- the witnesses of the relation that it starts from, and those of the relation that it ends in.
variable {Inp Orc Wit Inp' Orc' Wit' : Type}

-- The oracle that ArkLib's prover and verifier share: `ιₒ` is the type of its queries and
-- `oSpec` gives the type of the answer to each query. BEEP has no shared oracle; the definitions
-- below take any `oSpec` and never query it (item 14 of the differences).
variable {ιₒ : Type} (oSpec : OracleSpec.{0, 0} ιₒ)

/-! ## The protocol specification -/

/-- The direction of the message number `n`: the prover sends the messages with an even number,
and the verifier those with an odd number. -/
def dirAt (n : ℕ) : Direction := if n % 2 = 0 then .P_to_V else .V_to_P

/-- The type of the message number `n` of the protocol `I`. The message number `2 * j` is the
prover's message of the round `j`, of type `I.Msg j`, and the message number `2 * j + 1` is the
verifier's message of the round `j`, of type `I.Chal j`. -/
def typeAt (I : IOR Inp Orc Wit Inp' Orc' Wit') (n : ℕ) : Type :=
  if n % 2 = 0 then I.Msg (n / 2) else I.Chal (n / 2)

/-- **The protocol specification of `I`**, in ArkLib's form: `2 * I.rounds` messages, with the
directions and the types above. -/
def pSpec (I : IOR Inp Orc Wit Inp' Orc' Wit') : ProtocolSpec (2 * I.rounds) where
  -- `i : Fin (2 * I.rounds)` is the number of a message, and `i.val` is this number in `ℕ`.
  dir := fun i => dirAt i.val
  «Type» := fun i => typeAt I i.val

-- The four statements below are the facts on types that the casts of this file need. They are
-- the only theorems of this file; `Proof.lean` uses three of them too (`typeAt_even`,
-- `typeAt_odd`, `challenge_eq`).

/-- The message number `2 * j` has the type of the prover's message of the round `j`. -/
theorem typeAt_even (I : IOR Inp Orc Wit Inp' Orc' Wit') (j : ℕ) :
    typeAt I (2 * j) = I.Msg j := by
  -- Replace `typeAt` by its definition, an `if`.
  unfold typeAt
  -- The condition `2 * j % 2 = 0` holds (`omega` proves it: linear arithmetic over `ℕ`), so the
  -- `if` is its first branch, `I.Msg (2 * j / 2)`.
  rw [ite_eq_left (by omega)]
  -- It remains to see that `2 * j / 2 = j`.
  congr 1
  omega

/-- The message number `2 * j + 1` has the type of the verifier's message of the round `j`. -/
theorem typeAt_odd (I : IOR Inp Orc Wit Inp' Orc' Wit') (j : ℕ) :
    typeAt I (2 * j + 1) = I.Chal j := by
  unfold typeAt
  -- Now the condition fails, so the `if` is its second branch, `I.Chal ((2 * j + 1) / 2)`.
  rw [ite_eq_right (by omega)]
  congr 1
  omega

/-- A prover's message of `pSpec I` with the number `i` has the type `I.Msg (i / 2)`. -/
theorem message_eq (I : IOR Inp Orc Wit Inp' Orc' Wit') (i : (pSpec I).MessageIdx) :
    (pSpec I).Message i = I.Msg (i.1.val / 2) := by
  -- The number of a prover's message is even.
  have h : i.1.val % 2 = 0 := by
    -- Otherwise its direction would be `.V_to_P`, by the definition of `dirAt`, while `i.2`
    -- says that it is `.P_to_V`; the two directions are distinct.
    by_contra h
    have h2 := i.2
    simp only [pSpec, dirAt, ite_eq_right h] at h2
    exact Direction.noConfusion h2
  -- So the type of this message, the `if` of `typeAt`, is its first branch.
  exact ite_eq_left h

/-- A challenge of `pSpec I` with the number `i` has the type `I.Chal (i / 2)`. -/
theorem challenge_eq (I : IOR Inp Orc Wit Inp' Orc' Wit') (i : (pSpec I).ChallengeIdx) :
    (pSpec I).Challenge i = I.Chal (i.1.val / 2) := by
  -- The number of a challenge is odd, for the same reason.
  have h : ¬ i.1.val % 2 = 0 := by
    intro h
    have h2 := i.2
    simp only [pSpec, dirAt, ite_eq_left h] at h2
    exact Direction.noConfusion h2
  exact ite_eq_right h

/-- The sampler of the challenges of `pSpec I`: the challenge number `i` is uniform in the
finite nonempty type `I.Chal (i / 2)`. ArkLib's definitions of security need a sampler for every
challenge, and they find this one by themselves (it is an `instance`). -/
instance instSampleableChallenge (I : IOR Inp Orc Wit Inp' Orc' Wit')
    (i : (pSpec I).ChallengeIdx) : SampleableType ((pSpec I).Challenge i) :=
  -- `SampleableType.ofFintype X` is VCVio's uniform sampler of a finite nonempty type `X`. It is
  -- a sampler of `I.Chal (i / 2)`, and the cast reads it as a sampler of the type of the
  -- challenge, which is the same type by `challenge_eq`.
  cast (congrArg SampleableType (challenge_eq I i).symm)
    (SampleableType.ofFintype (I.Chal (i.1.val / 2)))

/-! ## From ArkLib's transcripts to those of the first part -/

/-- The prover's message of the round `j` in a transcript `T` of `m` messages, when the message
number `2 * j` is among them (`h`). -/
def msgOf (I : IOR Inp Orc Wit Inp' Orc' Wit') (j : ℕ) {m : Fin (2 * I.rounds + 1)}
    (h : 2 * j < m.val) (T : (pSpec I).Transcript m) : I.Msg j :=
  -- `T ⟨2 * j, h⟩` is the message number `2 * j` of `T`. Its type is `typeAt I (2 * j)`, and the
  -- cast reads it as an element of `I.Msg j`.
  cast (typeAt_even I j) (T ⟨2 * j, h⟩)

/-- The verifier's message of the round `j` in a transcript `T` of `m` messages, when the
message number `2 * j + 1` is among them (`h`). -/
def chalOf (I : IOR Inp Orc Wit Inp' Orc' Wit') (j : ℕ) {m : Fin (2 * I.rounds + 1)}
    (h : 2 * j + 1 < m.val) (T : (pSpec I).Transcript m) : I.Chal j :=
  cast (typeAt_odd I j) (T ⟨2 * j + 1, h⟩)

/-- The first `j` rounds of a transcript `T` of `m ≥ 2 * j` messages, as a transcript of the
first part (`Transcript`): the rounds `0, ..., j - 1`, each with its prover's message and its
verifier's message. -/
def transcriptOf (I : IOR Inp Orc Wit Inp' Orc' Wit') :
    (j : ℕ) → {m : Fin (2 * I.rounds + 1)} → 2 * j ≤ m.val → (pSpec I).Transcript m →
      Transcript I.Msg I.Chal j
  -- No round: the empty transcript.
  | 0, _, _, _ => PUnit.unit
  -- `j + 1` rounds: the first `j` rounds, then the two messages of the round `j`. Each
  -- `by omega` proves from `h : 2 * (j + 1) ≤ m.val` that the messages read are among the
  -- first `m`.
  | j + 1, _, h, T =>
    (transcriptOf I j (by omega) T, msgOf I j (by omega) T, chalOf I j (by omega) T)

/-- A full transcript of `pSpec I`, as a transcript of the `I.rounds` rounds of `I`. -/
def fullTranscriptOf (I : IOR Inp Orc Wit Inp' Orc' Wit') (T : (pSpec I).FullTranscript) :
    Transcript I.Msg I.Chal I.rounds :=
  -- A full transcript is a transcript of `m = 2 * I.rounds` messages, the largest element
  -- `Fin.last (2 * I.rounds)` of `Fin (2 * I.rounds + 1)`.
  transcriptOf I I.rounds (m := Fin.last (2 * I.rounds)) (le_refl _) T

/-! ## The verifier, the honest prover and the reduction -/

/-- **The verifier of `I` as an ArkLib verifier.** Its input statement is the pair of the
instance and the oracle, and its output statement is the pair of the new instance and the new
oracle. -/
def verifier (I : IOR Inp Orc Wit Inp' Orc' Wit') :
    Verifier oSpec (Inp × Orc) (Inp' × Orc') (pSpec I) where
  -- `stmt.1` is the instance and `stmt.2` is the oracle. `I.verifier` returns `none` (it
  -- rejects) or `some` output. The computation returns this optional value without querying the
  -- shared oracle (`pure`), and `OptionT.mk` reads `none` as a failure, which is how an ArkLib
  -- verifier rejects.
  verify := fun stmt T => OptionT.mk (pure (I.verifier stmt.1 stmt.2 (fullTranscriptOf I T)))

/-- The honest prover's message number `i`, for the instance and the oracle `stmt`, the witness
`wit` and the transcript `T` of the messages before it: the message `I.prover (i / 2)` of the
round `i / 2`, computed from the rounds before. -/
def honestMessage (I : IOR Inp Orc Wit Inp' Orc' Wit') (i : (pSpec I).MessageIdx)
    (stmt : Inp × Orc) (wit : Wit) (T : (pSpec I).Transcript i.1.castSucc) :
    (pSpec I).Message i :=
  -- `I.prover` gives an element of `I.Msg (i / 2)`, which the cast reads as a message of
  -- `pSpec I` (`message_eq`). `Nat.mul_div_le` is the fact `2 * (i / 2) ≤ i`: the rounds before
  -- the round `i / 2` are among the messages of `T`.
  cast (message_eq I i).symm
    (I.prover (i.1.val / 2) stmt.1 stmt.2 wit
      (transcriptOf I (i.1.val / 2) (Nat.mul_div_le i.1.val 2) T))

/-- **The honest prover of `I` as an ArkLib prover.** It never queries the shared oracle. Its
output statement is the verifier's (item 16 of the differences), which is why the types `Inp'`
and `Orc'` are assumed nonempty. -/
def prover (I : IOR Inp Orc Wit Inp' Orc' Wit') [Nonempty Inp'] [Nonempty Orc'] :
    Prover oSpec (Inp × Orc) Wit (Inp' × Orc') Wit' (pSpec I) where
  -- The state of the prover after `m` messages: the statement, the witness, and the transcript
  -- of these `m` messages.
  PrvState := fun m => (Inp × Orc) × Wit × (pSpec I).Transcript m
  -- The input is the pair of the statement `stmt` and the witness `wit`. At the start the
  -- transcript is empty (`default`).
  input := fun (stmt, wit) => (stmt, wit, default)
  -- A prover's message, from the state `(stmt, wit, T)`: the statement, the witness and the
  -- transcript `T`. It is the honest message `msg`, which is also added to the transcript of
  -- the state.
  sendMessage := fun i (stmt, wit, T) =>
    let msg := honestMessage I i stmt wit T
    pure (msg, (stmt, wit, T.concat msg))
  -- A challenge `c` is added to the transcript of the state.
  receiveChallenge := fun _ (stmt, wit, T) => pure fun c => (stmt, wit, T.concat c)
  -- At the end the prover outputs the verifier's output on the transcript (an arbitrary pair if
  -- the verifier rejects) and the witness that `I.proverOut` computes. The statement of the
  -- state is the pair of the instance `inp` and the oracle `orc`.
  output := fun ((inp, orc), wit, T) =>
    pure ((I.verifier inp orc (fullTranscriptOf I T)).getD (Classical.arbitrary _),
      I.proverOut inp orc wit (fullTranscriptOf I T))

/-- **The protocol `I` as an ArkLib reduction**: the honest prover and the verifier above. -/
def reduction (I : IOR Inp Orc Wit Inp' Orc' Wit') [Nonempty Inp'] [Nonempty Orc'] :
    Reduction oSpec (Inp × Orc) Wit (Inp' × Orc') Wit' (pSpec I) where
  prover := prover oSpec I
  verifier := verifier oSpec I

/-! ## Relations and errors -/

/-- A relation of the first part, a set of triples `(inp, orc, wit)`, as a relation of
ArkLib, a set of pairs of a statement `(inp, orc)` and a witness `wit`. -/
def assocRel {A B C : Type} (R : Set (A × B × C)) : Set ((A × B) × C) :=
  -- The set of the pairs `((inp, orc), wit)` of a statement `(inp, orc)` and a witness `wit`
  -- for which the triple `(inp, orc, wit)` is in `R`.
  {((inp, orc), wit) | (inp, orc, wit) ∈ R}

/-- The errors of the rounds as errors of the challenges of `pSpec I`: the challenge number `i`
is the verifier's message of the round `i / 2`, and its error is `κ (i / 2)`, as a nonnegative
real number (`0` if `κ (i / 2)` is negative). Here `κ` is the function that gives the error of
each round, as in Section 2.4, and not the index set `κ` of the first part. -/
def rbrErrors (I : IOR Inp Orc Wit Inp' Orc' Wit') (κ : ℕ → ℝ) :
    (pSpec I).ChallengeIdx → ℝ≥0 :=
  fun i => (κ (i.1.val / 2)).toNNReal

end ArkLib

end BEEP.IORArkLib

/-!
# Notes

The reference parts of the documentation of this folder. They are about the definitions of this
file. What they would say of the definitions of `BEEP/IORArkLib/Extra/Defs.lean` (the two
special cases of Construction 4.3, and the extractors of the paper's proof) is in the
documentation of that file.

## The numbers of the paper

The numbers of theorems and definitions are those of the PDF compiled from `paper/main.typ` on
December 18, 2026 (branch `samples-once-list-free`, commit `c77ddc0`): Definition 2.9
(completeness), Definition 2.11 (knowledge state function with relaxation), Definition 2.12
(round-by-round knowledge soundness), Lemma 2.13 (composition of IORs, the statement after
Definition 2.12), Definition 4.1 (chain of zero evaders), Construction 4.3 (BEEP),
Definition 4.5 (the relaxed relation), Theorem 4.6. These numbers have changed in the paper
since: at commit `9f1ccd1` of the same branch (December 21, 2026), Definitions 2.9, 2.11 and
2.12, Lemma 2.13, Construction 4.3 and Theorem 4.6 are Definitions 2.6, 2.8 and 2.9,
Lemma 2.10, Construction 4.4 and Theorem 4.7. Their labels in `paper/main.typ` are
`def:ior-completeness`, `def:knowledge-state-function`, `def:rbr-knowledge-new`,
`r:ior_compositoin`, `c:BEEP` and `t:beep_soundness`.

## The other formalization of Theorem 4.6

`BEEP/IOR` states the theorem with the definitions of Section 2.4 as the paper gives them,
written out in Lean: there the conclusions are Definitions 2.9 and 2.12 themselves. Neither
folder imports the other. The first parts of this file and of `BEEP/IORArkLib/Extra/Defs.lean`
have the protocols of `BEEP/IOR/Defs.lean`, and the second part of `BEEP/IORArkLib/Proof.lean`
has the proofs of `BEEP/IOR/Proof.lean`: the same text, with the names in the namespace
`BEEP.IORArkLib` in the place of `BEEP.IOR`. Nothing keeps the two copies equal, so a change to
one folder has to be made in the other by hand.

## What ArkLib brings

Most of what there is to read in ArkLib is not ours: ArkLib defines the execution of a protocol
as a computation with oracles, and probabilities through VCVio. What is gained is that the
statements are in the terms of a library that other formalizations of proof systems use, and
that theorems of that library apply. `BEEP/IORArkLib/Extra/Theorem.lean` has two uses of them:
round-by-round knowledge soundness gives knowledge soundness in the usual sense, with the sum of
the errors (its statements `..._knowledgeSoundness...`), and two verifiers can be composed
(`append_rbrKnowledgeSoundness`, as in Lemma 2.13 of the paper, label `r:ior_compositoin`). The
theorems of ArkLib behind these two are about the verifiers that ArkLib calls *guarded*: whether
the verifier accepts, and its output when it does, are functions of the statement and of the
transcript, so the verifier makes no query to the shared oracle. The verifiers of this file are
guarded when the two types of their output statement are nonempty (`guardedForm` in
`BEEP/IORArkLib/Proof.lean`).

## ArkLib in a few lines

ArkLib has two formalizations of interactive reductions (see "ArkLib's two formalizations"
below). This folder uses the one of the folder `ArkLib/OracleReduction` of ArkLib, and the names
below are those of that folder.

* **A protocol specification** `pSpec : ProtocolSpec n` (`ProtocolSpec/Basic.lean`) is a list of
  `n` messages. The message number `i` has a direction `pSpec.dir i`, which is `.P_to_V` (the
  prover sends it to the verifier) or `.V_to_P` (the verifier sends it to the prover: a
  *challenge*), and a type `pSpec.«Type» i`. `pSpec.MessageIdx` is the type of the numbers of
  the prover's messages and `pSpec.ChallengeIdx` that of the numbers of the challenges;
  `pSpec.Message i` and `pSpec.Challenge i` are the types of these messages.
* **Transcripts.** `pSpec.FullTranscript` is the type of the lists of all `n` messages, and
  `pSpec.Transcript m` that of the lists of the first `m` messages. `T.concat x` is `T` followed
  by one more message `x`.
* **A shared oracle.** ArkLib's notions are relative to an oracle that the prover and the
  verifier can both query, such as a random oracle. `oSpec` says which queries it answers, and
  `OracleComp oSpec α` is the type of the computations that may query it and that return an
  element of `α`. The oracle is implemented by `impl`, which answers the queries and keeps a
  state of type `σ`; the first state is drawn by `init`. BEEP has no such oracle: see item
  14 of the differences.
* **A verifier** `V : Verifier oSpec StmtIn StmtOut pSpec` (`Basic.lean`) is one function
  `V.verify`. From the input statement and a full transcript it gives a computation that either
  fails (the verifier rejects) or returns an output statement. The verifier does not choose its
  messages: every challenge is uniformly random, and it is drawn by the execution of the
  protocol.
* **A prover** `Pr : Prover oSpec StmtIn WitIn StmtOut WitOut pSpec` (`Basic.lean`) has a state
  after each message. `Pr.input` makes the first state from the input statement and the input
  witness; `Pr.sendMessage` gives the next message of the prover and the next state;
  `Pr.receiveChallenge` gives the next state from a challenge; `Pr.output` gives the output
  statement and the output witness from the last state.
* **A reduction** `R : Reduction oSpec StmtIn WitIn StmtOut WitOut pSpec` (`Basic.lean`) is a
  prover `R.prover` and a verifier `R.verifier`. `R.run stmt wit` (`Execution.lean`) is the
  execution: the prover and the challenges produce a transcript, and the verifier is run on it.
* **Perfect completeness** (`Security/Basic.lean`).
  `R.perfectCompleteness init impl relIn relOut` says that for every `(stmt, wit) ∈ relIn`, with
  probability `1` the execution does not fail, the verifier's output statement and the prover's
  output witness are in `relOut`, and the prover's output statement is the verifier's.
* **Round-by-round knowledge soundness** (`Security/RoundByRound.lean`). An extractor
  `E : Extractor.RoundByRound oSpec StmtIn WitIn WitOut pSpec WitMid` has a function
  `E.extractMid` for every message, which maps a witness of the transcript with that message to
  a witness of the transcript without it; `WitMid m` is the type of the witnesses of the
  transcripts of `m` messages. It also has `E.extractIn`, from `WitMid 0` to the input
  witnesses, and `E.extractOut`, from the output witnesses to the witnesses of the full
  transcripts. A knowledge state function `kSF : V.KnowledgeStateFunction init impl relIn
  relOut E` gives a truth value `kSF m stmt T w` for a transcript `T` of `m` messages and a
  witness `w : WitMid m`, with three properties, `toFun_empty`, `toFun_next` and `toFun_full`
  (item 17 of the differences compares them with those of Definition 2.11). Then
  `V.rbrKnowledgeSoundnessWith init impl relIn relOut WitMid E kSF errors` says that for every
  statement, every challenge number `i` and every transcript `T` of the messages before that
  challenge, the probability over a uniformly random challenge `c` that some witness `w` has
  `kSF` true at `(T.concat c, w)` and false at `(T, E.extractMid i (T.concat c) w)` is at most
  `errors i`. `V.rbrKnowledgeSoundness init impl relIn relOut errors` says that this holds for
  some `WitMid`, `E` and `kSF`.
* **Knowledge soundness** (`Security/Basic.lean`).
  `V.knowledgeSoundnessWith init impl relIn relOut E error`, for an extractor `E` that sees the
  input statement, the prover's output witness, the transcript and the queries made to the
  shared oracle (`E` is a computation that may query that oracle itself, and that may fail),
  says that for every prover (honest or not, with a private input of any type) and every input
  statement, the probability that the verifier accepts with an output statement that is in
  `relOut` with the prover's output witness, while `E` does not give a witness that is in
  `relIn` with the input statement (it fails, or its output is not in the relation), is at most
  `error`. `V.knowledgeSoundness init impl relIn relOut error` says that this holds for some
  `E`. The three statements of `BEEP/IORArkLib/Theorem.lean` do not use this notion; statements
  of `BEEP/IORArkLib/Extra/Theorem.lean` do.

## ArkLib's two formalizations

ArkLib formalizes interactive reductions twice (the section "Two layers" of its `README.md`).
The folder `ArkLib/OracleReduction` has the first formalization, which ArkLib calls its *legacy
layer*: a protocol is a list of messages, as described above. The folder `ArkLib/Interactive`
has the second, its *interaction layer*: a protocol is a tree of steps, so that the next step
may depend on the messages that were sent before it. ArkLib's `README.md` says that the
interaction layer is meant to replace the legacy layer, and its `ROADMAP.md` says that, at the
commit that `lakefile.toml` fixes, every protocol and commitment scheme that it lists as
complete is formalized in the legacy layer, and that the interaction layer has one protocol,
the sum-check protocol. `BEEP/IOP`, the other formalization of this repository that uses
ArkLib, is written in the interaction layer.

This folder uses the legacy layer because the translation is short and can be checked by
reading. A protocol written as a record has a fixed list of messages, so its protocol
specification is that list, and a transcript of ArkLib is the list of the messages that were
sent, which `transcriptOf` reads as a transcript of the first part.

ArkLib relates its two layers (the folder `ArkLib/Interactive/Legacy`):
`Interactive.Legacy.embedVerifier` and `Interactive.Legacy.embedReduction` turn a verifier and a
reduction of the legacy layer into a verifier and a reduction of the interaction layer, and the
theorems of `Interactive/Legacy/Security.lean` carry completeness and the notions of soundness
from one to the other. No statement of `BEEP/IORArkLib/Theorem.lean` or of
`BEEP/IORArkLib/Extra/Theorem.lean` is in the interaction layer. `BEEP/IORArkLib/Proof.lean` has
two theorems that are, for every record: its Definition 2.9 gives the completeness of that layer
for the embedded reduction, and its Definition 2.12 gives the round-by-round knowledge soundness
of that layer for the embedded verifier (part 9 of its third part, which also says what the two
notions are). The examples of `lean/check-arklib.sh` apply them to Construction 4.3 and to its
two special cases, for their example setup.

## Dictionary paper ↔ Lean: Section 2.4

The first column is the paper, the second is the record of the first part, and the third is the
ArkLib object that the second part makes from it. The statements of this folder are about the
third column. Definitions 2.9, 2.11 and 2.12 as the paper states them are not in this file:
where the second column names them, they are in `BEEP/IORArkLib/Proof.lean`. The extractors
`I.Extractor W`, the types `witMid I W` and ArkLib's extractor `extractor oSpec I ext` are in
`BEEP/IORArkLib/Extra/Defs.lean`. The three statements of `BEEP/IORArkLib/Theorem.lean` are the
row of Definition 2.9 and the row of round-by-round knowledge soundness, which do not name them.

| paper (Section 2.4 of `paper/main.typ`) | the record (first part) | ArkLib's object (second part) |
|---|---|---|
| an IOR `Π = (P, V)` with `k` rounds | `I : IOR Inp Orc Wit Inp' Orc' Wit'`, with `I.rounds`, `I.prover`, `I.verifier`, `I.proverOut` | `reduction oSpec I`, a `Reduction` for `pSpec I`, which has `2 * I.rounds` messages |
| round `j`, counted from `0`: a prover's message, then a verifier's message | `I.Msg j` and `I.Chal j` | the messages number `2 * j` (direction `.P_to_V`) and `2 * j + 1` (direction `.V_to_P`) of `pSpec I` |
| a transcript `(msg_1, vmsg_1, ..., msg_j, vmsg_j)` of `j` rounds | `tr : Transcript I.Msg I.Chal j` | `T : (pSpec I).Transcript m` with `m = 2 * j`; `transcriptOf I j _ T` reads it as `tr` |
| the instance `x` and the oracle `y` | `inp : Inp` and `orc : Orc` | the statement `stmt = (inp, orc)` |
| a relation `R` | `Rel : Set (Inp × Orc × Wit)` | `assocRel Rel : Set ((Inp × Orc) × Wit)` |
| the honest prover `P` | `I.prover` and `I.proverOut` | `prover oSpec I` |
| the verifier `V` | `I.verifier` | `verifier oSpec I` |
| Definition 2.9: `Π` is perfectly complete from `R` to `R'` | in `Proof.lean`: `I.Complete Rel Rel'` | `(reduction oSpec I).perfectCompleteness init impl (assocRel Rel) (assocRel Rel')` |
| Definition 2.11: a knowledge state function `State` with relaxation `(R̃, R̃')` | in `Proof.lean`: `st : KState I W Rel Rel'` | `kSF : (verifier oSpec I).KnowledgeStateFunction init impl (assocRel Rel) (assocRel Rel') (extractor oSpec I ext)` |
| the type of the witnesses of `State` after `j` rounds | `W j` | `witMid I W m = W (m / 2)` after `m` messages |
| Definition 2.12: an extractor `E` | `ext : I.Extractor W` | `extractor oSpec I ext` |
| the errors `κ_1, ..., κ_k` | `κ : ℕ → ℝ`, where `κ j` is the error of the round `j`, counted from `0` | `rbrErrors I κ`, which gives the challenge number `2 * j + 1` the error `κ j` as a nonnegative real number |
| Definition 2.12: round-by-round knowledge soundness with relaxation `(R̃, R̃')` and errors `κ_1, ..., κ_k` | in `Proof.lean`: `I.RBRKnowledgeSound W Rel Rel' κ` | `(verifier oSpec I).rbrKnowledgeSoundness init impl (assocRel Rel) (assocRel Rel') (rbrErrors I κ)` |
| the same for a given `State` and a given `E` | in `Proof.lean`: `I.RBRErrors st ext κ` | `(verifier oSpec I).rbrKnowledgeSoundnessWith init impl (assocRel Rel) (assocRel Rel') (witMid I W) (extractor oSpec I ext) kSF (rbrErrors I κ)` |
| knowledge soundness with error `κ_1 + ... + κ_k` (not stated in the paper) | | `(verifier oSpec I).knowledgeSoundness init impl (assocRel Rel) (assocRel Rel') (∑ j ∈ Finset.range I.rounds, (κ j).toNNReal)` |
| Lemma 2.13: the composition of two IORs | | `(verifier oSpec I₁).append (verifier oSpec I₂)` |

## Dictionary paper ↔ Lean: Section 4.1

| paper (Sections 4 and 4.1 of `paper/main.typ`) | Lean (first part) |
|---|---|
| the relation `R_{C'}`; an instance `(J, (μ_i, v_i)_{i ∈ [J]})` | `rel C'`; a list of pairs `(μ_i, v_i)`, of length `J` |
| Definition 4.5: the relaxed relation `R_{C'}^δ` | `relRelaxed C' δ` |
| `R_{C'}` and `R_{C'}^δ`, for instances `(μ̂_i, v̂_i)_{i ∈ [Ĵ]}` with `Ĵ = J` linear constraints and a code `C'` with the encoding map `enc` | `relJ enc J`, `relJRelaxed enc J δ` |
| `R_Ĉ`, `R_Ĉ^δ̂` (instances with `J` linear constraints) | `relJ encHat J`, `relJRelaxed encHat J δh` |
| the code `Ĉ ⊂ F^n̂`, `Enc_Ĉ`; `[n̂]`; the row `x` of `M_Ĉ` | `encHat`; `ιh`; `encRow encHat x` |
| `r = log k`; the code `C_j = C^{≡ k/2^j}` | `P.r`; `P.code j` |
| a word of `C_j`'s ambient space; a message in `F^(ℓ_j)` | `u : ι → Row P.r j → F`; `g : Row P.r j × κ → F` |
| the halves `u_{1*}, u_{2*}` and `g_{1*}, g_{2*}` | `halfW false u`, `halfW true u` and `halfM false g`, `halfM true g` |
| `(1 - α) u_{1*} + α u_{2*}`; `(1 - α) g_{1*} + α g_{2*}` | `foldW α u`; `foldM α g` |
| `Enc_{C_j}` | `P.encAt j`, which is `(P.code j).enc` |
| `δ_0 < Δ(C)` | `P.LtMinDist δ_0` |
| Definition 4.1: `φ^(j)_z : F^(ℓ_j) → F^(m_j)`; `ψ_{j+1,z}`; the equality of the definition | `P.φ j z`, `P.m j`; `P.ψ j z`; `P.link` |
| the `n`-th row of the matrix of `φ^(j)_z` | `P.evaderRow j z n` |
| Construction 4.3, with `Q` queries, for instances with `J` linear constraints | `P.beepSwitch encHat Q J` |
| the linear claims (e:codeswitch_lin_claims) of Round 2, for the queries `x_1, ..., x_Q` | `switchClaims encHat inp gHat x`, indexed by `Fin J ⊕ Fin Q` |
| Round 3: `(μ_0, v_0)`, the combination of the claims `cl` with `γ` | `batch cl γ` |
| the prover's message `(b_{j,1}, b_{j,2}, h_j)`; `h_j ∈ F^{<3}[X]` | `fm : P.FoldMsg j`; `hPoly fm.h`, for the three coefficients `fm.h` |
| `(z, μ_i, v_i, b_i, f_i)` and "the verifier's checks so far pass", after the challenge `α_i` | `c : P.Claim i`, with `c.z`, `c.μ`, `c.v`, `c.b`, `c.f`, `c.ok`; it is `P.claimSwitch encHat Q J inp gHat i tr` |
| one fold round: the two checks and the new `μ`, `v`, `b`, `f` | `c.step bprev fm α` |
| the output `(inp', oracle')` | `c.output`, for the claim `c` after `α_r` |
| the honest prover's `f_i` (a message, the paper's bold `f_i`) | `P.witAtSwitch Q J wit i tr` |
| `δ_j = δ + (r - j) s/n` | `P.δAt δ s j` |
| `N_j = max(2, 1 + δ_j n/(s + 1))` | `Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s` |
| `ε_j^DEEP`, first part; second part | `P.epsDeep δ s (fun _ => |F|) L ε t j`; `P.epsDeep δ s (fun j => εM j * |F|) L ε t j` |
| `κ_sample`; `κ_fold,i` (first part) | `P.errors η t p 0`; `P.errors η t p i`, for `η = ε^DEEP` |
| `κ_fold,i` of the second part | `P.errors η (fun j => t j + 2 * L (j - 1)) p i` |
| the errors of Construction 4.3: `κ_pin + κ_sample`, `κ_query`, `κ_batch`, `κ_fold,i` | `P.errorsSwitch (L 0) (ε 0) δh Q η t p` at `0`, `1`, `2` and `i + 2` |

The rows of the two special cases of Construction 4.3 and of the extractors of the paper's
proof are in the documentation of `BEEP/IORArkLib/Extra/Defs.lean`.

## Differences from the paper

Items 1 to 11 are about the protocol and the relations of the first part. Items 12 to 22 are
about Section 2.4: they compare the definitions of the paper with those of ArkLib, as the second
part uses them. Items 2, 10, 18 and 22 are about definitions of `BEEP/IORArkLib/Extra/Defs.lean`
only (the two special cases, the types of the knowledge state witnesses, and the extractors of
the paper's proof): the list below has their titles, and their text is in the documentation of
that file, under the same numbers.

1. **Rounds are counted from `0`, and the protocol is the modified one of the paper's proof.**
   A round of an IOR starts with a message of the prover. The paper's proof modifies
   Construction 4.3 accordingly: the prover "always sends its reply `b_0` to `z` as part of its
   message of the next round that takes place", which is Round 2 when a new oracle is sent, and
   its message of Round 3 is then empty. This is the protocol here. (When no new oracle is
   sent, Round 1 would start with the verifier's message, and the proof gives the prover "an
   empty message `msg_1` at the beginning of that round"; this is for the two special cases of
   `BEEP/IORArkLib/Extra/Defs.lean`.) In `P.beepSwitch`, round `0` is the paper's Round 1 (the
   prover sends `f`, the verifier sends `z`); round `1` is Round 2 (the prover sends `b_0`, the
   verifier sends the queries); round `2` is Round 3 (the prover's message is empty, the
   verifier sends `γ`); round `i + 3` is the paper's Round `i + 4`, the fold to level `i + 1`.
   The theorems about it hold for every `r ≥ 0`.
2. **The case `k = 1`** is about the basic form: see `BEEP/IORArkLib/Extra/Defs.lean`.
3. **The polynomial `h_j` is sent as its three coefficients** (`F^{<3}[X]`). The honest prover
   computes it as the inner product `⟨(1 - X) f_{j-1,1*} + X f_{j-1,2*},
   (1 - X) v_{j-1,1*} + X v_{j-1,2*}⟩`, the second expression of the paper. The first one, a
   sum over the Boolean cube of a product of multilinear extensions, is not formalized, and `ℓ`
   is any natural number (that expression needs a power of two).
4. **An instance of `R_{C'}` is a list** of pairs `(μ_i, v_i)`; the number `J` is its length.
   This is the output relation of the protocol. For the input relation of `P.beepSwitch`, **the
   number `J` of linear constraints is a parameter** and an instance is a tuple of `J` pairs
   (`relJ`, `relJRelaxed`): the verifier's message `γ` of Round 3 is in `F^(Ĵ + Q)`, and the
   types of the verifier's messages of an IOR do not depend on the instance. The two relations
   are those of the paper for the list of the `J` pairs (`relJ_iff` and `relJRelaxed_iff` in
   `BEEP/IORArkLib/Extra/Theorem.lean`; these two statements are for a code of Section 3, such
   as `C^{≡k}`, for which `rel` is defined; for the code `Ĉ`, which is given by the map `encHat`
   alone, `relJ encHat J` and `relJRelaxed encHat J δ̂` are `R_Ĉ` and `R_Ĉ^δ̂` by their
   definitions). The paper asks for `Ĵ ≥ 1` and `Q ≥ 1`; here `J` and `Q` are any natural
   numbers.
5. **The output code is `C_r = C^{≡1}`,** whose words have one row (`Row r r` has one element).
   It is `C` up to this identification. The composition of two executions of BEEP is not
   formalized: it would also need to read the list of the output as a tuple, and the output
   code as a code `Ĉ` with its symbols in `F` (see "What is not done").
6. **Types.** `F`, `ι`, `κ`, `Z` and the types of an IOR are in Lean's lowest universe
   (`Type`), and so is ArkLib's shared oracle. `P.m`, `P.φ` and `P.ψ` are given for every
   natural number `j`; only the levels `0, ..., r` matter.
7. **The relations of interleaved codes.** The paper defines `R_{C'}` and `R_{C'}^δ` for a code
   `C' ⊂ F^(n')` and uses them for `C' = C^{≡k}`. Here `rel` and `relRelaxed` take a code of
   Section 3 with any alphabet, and for `C^{≡k}` the distance of `relRelaxed` counts the columns
   in which two `k × n` matrices differ, as in the paper's proof.
8. **A chain of zero evaders carries no error bounds.** `P.φ j z` is any family of linear maps.
   That `ε_j` is an error bound of the zero evader of level `j` is a hypothesis of the theorems
   (`(P.code j).IsErrorBound (ε j)`), for the levels `0, ..., r`.
9. **The code `Ĉ` is any linear map** `encHat` from `F^(k ℓ)` to `F^(n̂)`. The paper takes a
   linear code of dimension `k ℓ`, that is, an injective encoding map; injectivity is not
   used. The symbols of `Ĉ` are in `F`, as in the paper (`Ĉ ⊂ F^(n̂)`), and the distance of
   `R_Ĉ^δ̂` counts positions of `ιh`; for the input code `C^{≡k}` of the two special cases,
   whose symbols are the columns in `F^k`, the distance counts columns. So `P.beepSwitch` with
   `Ĉ = C^{≡k}` takes `C^{≡k}` as a code with `k n` positions and its symbols in `F`: a query
   reads one entry of the `k × n` matrix `ĝ`, and `δ̂` is a fraction of the entries (the paper
   does not say which of the two it means in this case).
10. **The two special cases are protocols of their own:** see `BEEP/IORArkLib/Extra/Defs.lean`.
11. **The encoding matrix `M_Ĉ` is read off the encoding map:** its row `x` is `encRow encHat x`,
    whose entry at `k` is entry `x` of the codeword of the `k`-th unit vector, so that
    `(M_Ĉ)_x · g` is entry `x` of `Enc_Ĉ(g)`.
12. **Messages, not rounds.** The paper counts rounds, and a round is a message of the prover
    followed by a message of the verifier. ArkLib counts messages. The round `j` (from `0`) of
    `I` is the pair of the messages number `2 * j` and `2 * j + 1` of `pSpec I`.
13. **The oracle is a part of the statement, and there is no query model.** The verifier of a
    record is a function of the instance, of the whole oracle and of the whole transcript. That
    it only queries the oracles, and that `oracle'` is "specified implicitly", are not
    formalized. The prover and the verifier are functions, and the only randomness is in the
    verifier's messages. ArkLib's input statement is the pair `(inp, orc)` and the output
    statement is the pair `(inp', orc')`. ArkLib also has oracle reductions (`OracleVerifier`,
    `OracleReduction`), in which the verifier reads the oracle and the prover's messages through
    queries only, and in which a query to the output oracle is answered by queries to the
    earlier ones. This folder does not use them. So nothing here says that the verifier makes
    few queries. (ArkLib defines the security of an oracle verifier as that of the verifier that
    it induces, `OracleVerifier.toVerifier`, whose statement is the pair of the statement and of
    the oracles. The statement of the verifier of this file has that form, but this verifier is
    defined directly: it is not made from an `OracleVerifier`.)
14. **A shared oracle.** ArkLib's definitions are relative to an oracle `oSpec` that both
    parties can query (see "ArkLib in a few lines"). BEEP has none. The definitions of this file
    take any `oSpec`, and the prover and the verifier that they define never query it. The
    theorems hold for every `oSpec`, `init` and `impl`, in particular for the oracle without
    queries (written `[]ₒ`). In ArkLib's definition of knowledge soundness a dishonest prover
    may query the oracle.
15. **The verifier's messages** of a record are uniform in any finite nonempty type. Section 2.4
    takes them in `{0,1}^(r_j)`; Construction 4.3 samples them from `Z`, from `[n̂]^Q` and from
    powers of `F`. ArkLib samples a challenge of the type `X` with the sampler of an instance
    `SampleableType X` of VCVio. Such an instance is a program that outputs an element of `X`
    together with a proof that its output is uniformly distributed on `X`, so the challenges are
    uniform for every choice of instances. For `pSpec I` the instance is
    `instSampleableChallenge`, which samples from the finite nonempty type `I.Chal j`.
16. **Completeness also compares two output statements.** ArkLib's honest prover outputs a
    statement as well as a witness, and ArkLib's completeness asks that it is the verifier's
    output statement. The prover of this file outputs the statement that the verifier outputs on
    the transcript (when the verifier rejects, it outputs an arbitrary one; this is why the
    types `Inp'` and `Orc'` are assumed nonempty). Without that condition, ArkLib's perfect
    completeness is Definition 2.9: with probability `1` over the verifier's messages, the
    verifier accepts and its output is in the relation with the prover's output witness. That
    Definition 2.9 gives ArkLib's notion is `perfectCompleteness_of_complete_proof` in
    `BEEP/IORArkLib/Proof.lean`.
17. **ArkLib's knowledge state function has weaker properties than that of Definition 2.11.**
    * *Empty transcript.* Definition 2.11: `State` is true if and only if the witness is in
      `R̃`. ArkLib (`toFun_empty`): if `kSF` is true, then the witness `extractIn w` is in the
      relation.
    * *Prover moves.* Definition 2.11: if `State` is false before a prover's message, then it is
      false after it, for the same witness. ArkLib (`toFun_next`): if `kSF` is true after the
      message for `w`, then it is true before it for the witness `extractMid w`. So ArkLib lets
      the extractor change the witness at a prover's message. The extractor of
      `BEEP/IORArkLib/Extra/Defs.lean` does not: at a prover's message its `extractMid` is the
      identity.
    * *Full transcript.* Definition 2.11: `State` is true if and only if the verifier accepts
      with an output that is in `R̃'` with the witness. ArkLib (`toFun_full`): if the verifier
      accepts with such an output, then `kSF` is true for the witness `extractOut w`.

    The bound on the verifier's messages is the same in both. So Definition 2.12 gives ArkLib's
    round-by-round knowledge soundness with the same errors: this is
    `rbrKnowledgeSoundness_of_rbrKnowledgeSound_proof` in `BEEP/IORArkLib/Proof.lean`, and it is
    how the two statements on soundness of `BEEP/IORArkLib/Theorem.lean` are proved. The other
    direction is not formalized. ArkLib's notion is the one that its theorems take as a
    hypothesis, among them the two that `BEEP/IORArkLib/Extra/Theorem.lean` uses (knowledge
    soundness, and composition).
18. **Knowledge state witnesses are typed:** see `BEEP/IORArkLib/Extra/Defs.lean`. The three
    statements of `BEEP/IORArkLib/Theorem.lean` do not name these types.
19. **The errors are numbers.** The paper writes `κ_j(x, y)`; the errors of Theorem 4.6 do not
    depend on the instance. In this folder the fold is to level `i` and the sums are over `j`
    (`κ_fold,i`, as in the definition `errors`); the paper of December 18, 2026 has the two
    letters exchanged (`κ_fold,j`, with sums over `i`). ArkLib's errors are nonnegative real
    numbers (the type `ℝ≥0`) indexed by the numbers of the challenges. `rbrErrors I κ` gives the
    challenge number `2 * j + 1` the number `κ j`, or `0` if `κ j` is negative. Nothing is lost:
    a probability is not below a negative number.
20. **The relations** are sets of pairs (statement, witness): `assocRel Rel` is the set of the
    `((inp, orc), wit)` with `(inp, orc, wit) ∈ Rel`.
21. **No running times, and what a statement without a named extractor says.** In
    Definition 2.12 an extractor is any function, and ArkLib's two notions of knowledge
    soundness do not bound its running time either. ArkLib proves what the two notions then
    amount to. `V.rbrKnowledgeSoundness init impl relIn relOut errors` holds if and only if `V`
    has round-by-round soundness, with the same errors, for the languages of the two relations
    (the sets of the statements that have a witness), when the type of the input witnesses is
    nonempty (`Verifier.rbrSoundness_iff_rbrKnowledgeSoundness`, in
    `Security/Implications.lean`). And `V.knowledgeSoundness init impl relIn relOut error` holds
    if and only if, for every input statement that has no witness in `relIn` and every prover,
    the probability that the verifier accepts with an output statement that is in `relOut` with
    the prover's output witness is at most `error`
    (`Verifier.knowledgeSoundness_iff_relationSoundness`, in
    `Security/UnboundedExtraction.lean`). So the two statements of `BEEP/IORArkLib/Theorem.lean`
    on round-by-round knowledge soundness say no more than this soundness for the relaxed
    relations (see "What the two statements on soundness say" in that file), and neither do the
    statements of `BEEP/IORArkLib/Extra/Theorem.lean` on round-by-round knowledge soundness and
    on knowledge soundness without `With` in their names, among them the theorem on the
    composition of two verifiers. What is said about the witness is in the statements of that
    file that name the extractor (`..._of_isExtractor`), which are about every extractor of
    item 22.
22. **The extractors of the paper's proof:** see `BEEP/IORArkLib/Extra/Defs.lean`.

## What is not done

* The query model of item 13: a version of Construction 4.3 as an ArkLib `OracleReduction`.
* The other direction of items 16 and 17 (from ArkLib's notions to Definitions 2.9 and 2.12).
* Statements whose conclusions are Definitions 2.9 and 2.12 as the paper states them. Theorem 4.6
  in that form is proved in `BEEP/IORArkLib/Proof.lean` (the theorems `P.beepSwitch_rbr_proof`,
  `P.beepSwitch_complete_proof` and the like), but it is not a statement of this folder: these
  definitions are not in a file of definitions. `BEEP/IOR/Theorem.lean` states it.
* For the extractors of the paper's proof, one knowledge state function for all of them. The
  proof has one knowledge state function of Definition 2.11 that works for all these extractors.
  The statements of `BEEP/IORArkLib/Extra/Theorem.lean` give, for each extractor, some knowledge
  state function of ArkLib, and do not say how these are related (in the proofs they all have
  the same predicate, made from that one function; the type of ArkLib's object depends on the
  extractor).
* Lemma 2.13 as the paper states it, and the composition of two executions of BEEP. The theorem
  `append_rbrKnowledgeSoundness` of `BEEP/IORArkLib/Extra/Theorem.lean` is for any two protocols
  written as records, and its conclusion is ArkLib's notion for ArkLib's composition of the two
  translated verifiers (`Verifier.append`). That composition is not the translation of a record:
  two records cannot be composed. So the theorems of this folder do not apply to it again: a
  composition of three protocols, or the knowledge soundness of a composition, needs ArkLib's
  theorems directly. The theorem says that some extractor works; ArkLib has it for named
  extractors (`Verifier.append_rbrKnowledgeSoundnessWith_of_guarded_first`), which is not used
  here. The composition for completeness is a theorem of `BEEP/IORArkLib/Proof.lean`
  (`append_perfectCompleteness_proof`), not a statement: its hypotheses are Definition 2.9 for
  the two records. And to compose BEEP with itself, the output of the first execution has to be
  read as an input of the second (item 5).
* A bound on the running time of the extractors (items 21 and 22).
* Statements in ArkLib's interaction layer (see "ArkLib's two formalizations"), and a protocol
  written in that layer directly.
-/

/-!
## Reading guide for newcomers to Lean: what is new in this file

The reading guide of `BEEP/Scalar/Defs.lean` explains the notation (types, statements, arguments,
structures, finite sets, sets, linear algebra, polynomials, numbers). This file also uses the
following.

**Families of types.** `Msg : ℕ → Type` is a type for every natural number: `Msg j` is the type
of the prover's messages of round `j`. `(j : ℕ) → Msg j` is the type of the functions that send
each `j` to an element of `Msg j`. `Transcript Msg Chal j → Msg j` is an ordinary function type
whose domain and codomain depend on `j`.

**Definitions by cases.** A definition on the natural numbers may be given by cases:
`| 0 => a` is the value at `0` and `| j + 1 => b` is the value at `j + 1`, where `b` may use the
value at `j` (recursion). `_` stands for an argument that is not used. A case may also take a
tuple apart: `| i + 1, (tr, fm, α) => b` is the value at `i + 1` and at a triple, whose three
entries get the names `tr`, `fm` and `α` in `b`; in such a pattern `_` stands for an entry that
is not used. In the value of a case, `let c := e` gives the name `c` to `e` in the lines after
it. Every definition that takes a transcript apart does it with such a pattern.

**Products and the one-element type.** `A × B × C` means `A × (B × C)`, so a triple `t` has the
entries `t.1`, `t.2.1` and `t.2.2`. `PUnit` is a type with exactly one element, `PUnit.unit`: it
is the type of the empty transcript and of the empty message.

**Optional values.** `Option A` is `A` with one more element: `some a` for `a : A`, and `none`.
The verifier returns `some (inp', oracle')`, or `none` when it rejects. `o.getD d` is `a` when
the optional value `o` is `some a`, and `d` when it is `none`.

**Lists.** `List A` is the type of finite lists of elements of `A`: `[a]` is the list with the
one entry `a`, `a :: l` is the list `l` with `a` in front, `List.ofFn f` is the list
`[f 0, ..., f (m - 1)]` of the values of `f : Fin m → A`, and `c ∈ l` says that `c` is an entry
of `l`.

**Bits, and numbers below a bound.** `Bool` has the two elements `false` and `true`. `Fin m` is
the type of the natural numbers below `m`; an element `i` has the value `i.val` and a proof
`i.isLt` that `i.val < m`, and `⟨a, h⟩` is the element with the value `a`, where `h` proves
`a < m`. `Fin (n + 1)` has the numbers `0, ..., n`: its largest element is `Fin.last n`. For
`m : Fin n`, both `m.castSucc` and `m.succ` are in `Fin (n + 1)`: `m.castSucc` is the same
number `m.val`, and `m.succ` is `m.val + 1`. ArkLib uses them for transcripts: a transcript of
`m.castSucc` messages is one without the message number `m`, and a transcript of `m.succ`
messages is one with it.

**Conditionals.** `if c then a else b` is `a` when the statement `c` holds and `b` otherwise;
`if h : c then a else b` also gives the name `h` to the proof of `c` (or of `¬ c`) in each branch.

**Statements as fields.** A structure may have a field of type `Prop`: `c.ok` is a statement (it
holds or not), not a proof.

**Instances.** `[Fintype X]` in the arguments of a structure or of a definition says that `X` is
a finite type; Lean finds such *instances* by itself. `instance` declares one, and
`attribute [instance]` tells Lean to use two fields of the structure `IOR` as instances.
`inferInstanceAs (Fintype Z)` is the instance of `Fintype Z` that Lean finds by itself; it is
used where the type that needs an instance (`ChalSwitch F Z ιh Q J 0`) is `Z` by definition.
`abbrev` (in `abbrev Row`) is a definition that Lean unfolds automatically.

**Tuples and disjoint unions.** A tuple of `J` elements of `A` is a function `Fin J → A`.
`A ⊕ B` is the disjoint union of the types `A` and `B`: its elements are `Sum.inl a` for `a : A`
and `Sum.inr b` for `b : B`, and `Sum.elim f g` is the function on `A ⊕ B` that is `f` on the
first part and `g` on the second. So a function `Fin J ⊕ Fin Q → F` is a vector of `F^(J + Q)`.

**Other notation.** `Icc a b` is the finite set `{a, a + 1, ..., b}` of natural numbers (empty
when `b < a`). `Pi.single k 1` is the vector with the entry `1` at `k` and `0` elsewhere.
`{x | P x}` is the set of the `x` with the property `P`, and `{(a, b, c) | P}` is the set of the
triples `(a, b, c)` with the property `P`, which may mention `a`, `b` and `c`. In the same way,
`fun (a, b, c) => e` is the function that sends a triple `(a, b, c)` to `e`. In a structure,
`where` starts the list of its fields, and to define an element of a structure one writes
`where` followed by lines `field := value`, or `{ field := value, ... }`. In `«Type»` the
brackets `« »` only allow a field to have the name `Type`, which is otherwise a keyword of Lean.

**Types computed by a function.** A function may return a type: `typeAt I n` is
`I.Msg (n / 2)` when `n` is even and `I.Chal (n / 2)` when `n` is odd. On natural numbers `/` is
the division that rounds down and `%` is the remainder, so `n` is even when `n % 2 = 0`.

**Casts.** When `h : A = B` is a proof that two types are equal and `a : A`, `cast h a` is `a`
read as an element of `B`. Casts are needed because Lean does not see by itself that, for
example, `typeAt I (2 * j)` and `I.Msg j` are the same type: this takes the proof
`typeAt_even`. `congrArg W h` is the proof of `W a = W b` from a proof `h : a = b`, and
`h.symm` is the proof of `B = A` from `h : A = B`.

**Subtypes.** An element `i : (pSpec I).ChallengeIdx` is a pair: `i.1` is the number of a
message, in `Fin (2 * I.rounds)`, and `i.2` is a proof that the direction of this message is
`.V_to_P`. So `i.1.val` is that number as a natural number. `MessageIdx` is the same with
`.P_to_V`.

**Computations.** `pure a` is the computation that returns `a` and does nothing else: it queries
no oracle and uses no randomness. `OptionT.mk c` reads a computation `c` that returns an optional
value as a computation that may fail: it fails when `c` returns `none`, and returns `a` when `c`
returns `some a`.

**Arbitrary elements.** `Classical.arbitrary A` is some element of a nonempty type `A`, chosen
by the axiom of choice. `default` is the element that an instance `Inhabited A` provides; in
this file it is the empty transcript.

**Nonnegative real numbers.** `ℝ≥0` is the type of the real numbers `x ≥ 0`, and
`x.toNNReal` is `x` as an element of `ℝ≥0` when `x ≥ 0`, and `0` when `x < 0`.

**Universes.** `OracleSpec.{0, 0} ιₒ` is `OracleSpec ιₒ` with the queries and the answers of
the oracle in Lean's lowest universe of types, `Type`. ArkLib's definitions of security take the
oracle there.

**Sections, and names that the two parts share.** `section X` and `end X` limit the scope of the
`open` and `variable` lines between them; each of the two parts is a section with its own `open`
lines. `Transcript` is the type of the transcripts of the first part; ArkLib's transcripts are
written `(pSpec I).Transcript m` and `(pSpec I).FullTranscript`. `verifier oSpec I` and
`prover oSpec I` are ArkLib's verifier and ArkLib's honest prover made from a record `I`; the
verifier and the honest prover of Construction 4.3 as functions, which are fields of the record
`P.beepSwitch encHat Q J`, are `P.verifierSwitch encHat Q J` and `P.proverSwitch encHat Q J`.
-/
