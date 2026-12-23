-- [AI-drafted (claude-fable-5-2), 2026-12-22, after the author found that the definitions and
-- the statements of `BEEP/IORArkLib` were long to review, and asked whether so many definitions
-- are needed: this file is new. It has the 43 statements that were in
-- `BEEP/IORArkLib/Theorem.lean` until now and that are not the three statements of Theorem 4.6
-- for Construction 4.3 with its three first rounds. Their text and their proofs are unchanged
-- (AI-drafted and AI-revised 2026-12-22;
-- the three statements that the extractors exist and ten of the reading aids were AI-drafted
-- 2026-12-16 and AI-revised 2026-12-18 in what is now `BEEP/IOR/Theorem.lean`). The module
-- documentation is the one that file had for the 46 statements, with a new title, a new
-- introduction (up to "Every proof in this file") and the names of the files updated. A
-- separate agent then read the comments of this file, and three passages were corrected; please
-- review]

-- A line starting with `--` is a comment, which Lean ignores. The text between `/--` and `-/`
-- before a theorem says in words what the theorem states.

-- Load the proofs, and with them the definitions of this folder, `BEEP/Scalar` and ArkLib.
import BEEP.IORArkLib.Proof

/-!
# The BEEP IOR with ArkLib's definitions: the other statements

`BEEP/IORArkLib/Theorem.lean` has Theorem 4.6 of the BEEP paper (`paper/main.typ`, Section 4.1,
label `t:beep_soundness`) for Construction 4.3 with its three first rounds, in three statements:
completeness, and the two parts on round-by-round knowledge soundness. This file has the 43
other statements of this folder, with ArkLib's definitions of completeness and of soundness,
about the objects defined in `BEEP/IORArkLib/Defs.lean`, `BEEP/IORArkLib/Extra/Defs.lean` and
`BEEP/Scalar/Defs.lean`:

* six more statements for Construction 4.3: the two parts for the extractors of the paper's
  proof, and ArkLib's knowledge soundness, without and with a named extractor;
* the two special cases of the last paragraph of the theorem, with nine statements each;
* the extractors of the paper's proof exist (three statements);
* the composition of two verifiers, as in Lemma 2.13;
* fifteen reading aids.

**There is no need to read this file to know what `BEEP/IORArkLib/Theorem.lean` states.** The
documentation below is the one of the 46 statements together, as it was when they were in one
file: the three first statements of its list are those of `BEEP/IORArkLib/Theorem.lean`, and
the others are below. The documentation of `BEEP/IORArkLib/Defs.lean` has the setting, how a
protocol becomes ArkLib's objects, what ArkLib's notions are, the dictionaries between the
paper and Lean, and the differences between the Lean definitions and the paper's; the one of
`BEEP/IORArkLib/Extra/Defs.lean` has what is about the two special cases and the extractors.

Every proof in this file is a single term: a theorem of `BEEP/IORArkLib/Proof.lean` applied to
its arguments. For a statement of Theorem 4.6 the term has two theorems of that file. The inner
one is the theorem for the paper's own definitions of completeness and of round-by-round
knowledge soundness (for example `P.beepSwitch_rbr_proof`), and the outer one says that these
definitions give ArkLib's (for example `rbrKnowledgeSoundness_of_rbrKnowledgeSound_proof`). Lean
checks these proofs when it compiles this file, and `lean/check-arklib.sh` verifies that no
statement below mentions a definition of a `Proof.lean`, and that none depends on `sorry` or on
an axiom other than the three standard ones (`propext`, `Classical.choice`, `Quot.sound`). So
the statements below are proved, and to know what they say it is enough to read this file, the
three files of definitions (`BEEP/IORArkLib/Defs.lean`, `BEEP/IORArkLib/Extra/Defs.lean`,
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
of zero evaders). The theorem is stated for Construction 4.3 and for the two special cases of
its last paragraph:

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
* `beepSwitch_rbrKnowledgeSoundnessWith_of_isExtractor` and
  `beepSwitch_rbrKnowledgeSoundnessWith_mca_of_isExtractor`: the two parts for a named
  extractor. For every extractor `ext` that is the identity in Rounds 1 to 3 and that solves
  the system of the paper's proof, without its second line, in each fold (`IsExtractorSwitch`,
  defined in `BEEP/IORArkLib/Extra/Defs.lean`), ArkLib's bound holds, with the same errors,
  for the extractor `extractor oSpec _ ext` and some knowledge state function of ArkLib.
* `beepSwitch_knowledgeSoundness` and `beepSwitch_knowledgeSoundness_mca`: the verifier has
  ArkLib's knowledge soundness from `R_Ĉ^δ̂` to `R_C^δ`, with the sum of the errors of the
  rounds, for the first and for the second part. The paper's theorem does not state this: it
  is what a theorem of ArkLib gives from round-by-round knowledge soundness.
* `beepSwitch_knowledgeSoundnessWith_of_isExtractor` and
  `beepSwitch_knowledgeSoundnessWith_mca_of_isExtractor`: the same for a named extractor,
  ArkLib's `foldExtractor` of `extractor oSpec _ ext`, for every `ext` as above.

**The last paragraph of the theorem, first case: `Ĉ = C^{≡k}` and no new oracle.** The nine
statements with `beepBatch_` in the place of `beepSwitch_` are the statements above for
`P.beepBatch J`: from `R_{C^{≡k}}`, with the relaxed relations `R_{C^{≡k}}^{δ_0}` and `R_C^δ`
(that is, with `δ̂ = δ_0`), and without the error `κ_query`. The error of Round 1 is
`κ_pin + κ_sample`, the error of Round 3 is `κ_batch`, and the error of the fold to level `i` is
`κ_fold,i`. The extractors are those of `IsExtractorBatch`.

**The last paragraph of the theorem, second case: the basic form.** The nine statements with
`beep_` are the statements above for `P.beep`: from `R_{C^{≡k}}` for instances with one linear
constraint, with the relaxed relations `R_{C^{≡k}}^{δ_0}` and `R_C^δ`, without the errors
`κ_query` and `κ_batch`, and with the error `κ_sample` for Round 1. These nine statements assume
`1 ≤ P.r`, that is, `k ≥ 2`. The first part asks for the list sizes `L_j` and the error bounds
`ε_j` for `j ∈ [r]` only, and the second part also for `L_0`: without the error `κ_pin`, the
numbers `L_0` and `ε_0` play no other role. The extractors are those of `IsExtractor`.

**The extractors exist.** `P.exists_isExtractorSwitch`, `P.exists_isExtractorBatch` and
`P.exists_isExtractor`: for every `δ` and `s` there is an extractor with the property
`IsExtractorSwitch`, `IsExtractorBatch` or `IsExtractor`. So the statements
`..._of_isExtractor` are not empty.

**Composition.** `append_rbrKnowledgeSoundness`: two translated verifiers that have ArkLib's
round-by-round knowledge soundness can be composed, as in Lemma 2.13 of the paper, with ArkLib's
composition of two verifiers.

**How the definitions read** (reading aids; they are not part of the theorem).

* `pSpec_dir_even`, `pSpec_dir_odd`: for a protocol `I` written as a record, in `pSpec I` the
  message number `2 * j` is sent by the prover and the message number `2 * j + 1` by the
  verifier.
* `pSpec_type_even`, `pSpec_type_odd`: their types are `I.Msg j` and `I.Chal j`.
* `coe_rbrErrors`: the error that `rbrErrors I κ` gives to the challenge number `i` is
  `κ (i / 2)`, or `0` if that number is negative.
* `P.beepSwitch_rounds`, `P.beepBatch_rounds`, `P.beep_rounds`: the three forms have `r + 3`,
  `r + 2` and `r + 1` rounds, where `r = log k`.
* `P.foldM_eq_of_caUpTo`: when `δ_0 < Δ(C)`, a solution of the system without its second line
  `(1 - α_i) w_{1*} + α_i w_{2*} = w` satisfies that line. So under the paper's hypothesis the
  system of the paper has the same solutions.
* `P.code_enc_apply`: the encoding map of `C_j` encodes each row with `Enc_C`.
* `P.code_fold`: with the weights of `P.code j`, the fold of Section 3 is `(1 - α) y₁ + α y₂`.
* `P.foldW_eq_fold`: the fold `f_{i+1} = (1 - α) f_{i,1*} + α f_{i,2*}` of Construction 4.3 is
  the fold of Section 3, for the code `C_{i+1}`, of the two halves of `f_i`.
* `relJ_iff`, `relJRelaxed_iff`: the relations `relJ C.enc J` and `relJRelaxed C.enc J δ`, for
  the instances that are tuples of `J` linear constraints, are the relations `R_{C'}` and
  `R_{C'}^δ` of the paper (`rel C`, `relRelaxed C δ`) for the list of the `J` constraints. Here
  `C` is a code of Section 3, such as `C^{≡k}`.
* `card_row`: a word of `C_j` has `2^(r-j)` rows, so a word of `C_0` has `k = 2^r` rows and a
  word of `C_r` has one.

**What is not a statement of this file.** The theorems that compare the paper's definitions of
Section 2.4 with ArkLib's, for every protocol written as a record (Definition 2.9 gives ArkLib's
perfect completeness, Definition 2.12 gives ArkLib's round-by-round knowledge soundness and its
knowledge soundness, the composition for completeness, and the two notions of ArkLib's
interaction layer), are theorems of `BEEP/IORArkLib/Proof.lean`. Their hypotheses are
Definitions 2.9, 2.11 and 2.12 as the paper states them, which are defined in that file and not
in a file of definitions: those have only what the statements of Theorem 4.6 need. The top of
`BEEP/IORArkLib/Proof.lean` lists them.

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
  `R_C^δ`. In a statement each of them is inside `assocRel`, which reads a set of triples
  `(inp, orc, wit)` as ArkLib's set of pairs `((inp, orc), wit)`.
* **The conclusions**, for `I` one of the three protocols, `relIn` and `relOut` the two
  relations, and `κ` the errors by round.
  * `(reduction oSpec I).perfectCompleteness init impl relIn relOut` is ArkLib's perfect
    completeness of the protocol.
  * `(verifier oSpec I).rbrKnowledgeSoundness init impl relIn relOut (rbrErrors I κ)` is
    ArkLib's round-by-round knowledge soundness of its verifier, where the error of the
    verifier's message of the round `j` (the message number `2 * j + 1`) is `κ j`.
  * `∃ kSF, (verifier oSpec I).rbrKnowledgeSoundnessWith init impl relIn relOut (witMid I W)
    (extractor oSpec I ext) kSF (rbrErrors I κ)` is ArkLib's bound for the extractor
    `extractor oSpec I ext`, the knowledge state witnesses of the types `W` (`P.StateWitSwitch`,
    `P.StateWitBatch` or `P.StateWit`) and some knowledge state function `kSF` of ArkLib.
  * `(verifier oSpec I).knowledgeSoundness init impl relIn relOut (∑ j ∈ Finset.range m,
    (κ j).toNNReal)` is ArkLib's knowledge soundness with the sum of the errors of the `m`
    rounds (`m` is `P.r + 3`, `P.r + 2` or `P.r + 1`), each as a nonnegative real number.
  * `(verifier oSpec I).knowledgeSoundnessWith init impl relIn relOut
    (extractor oSpec I ext).foldExtractor (...)` is the same for a named extractor.
* **An example.** The conclusion of `beepSwitch_rbrKnowledgeSoundness` is

      (verifier oSpec (P.beepSwitch encHat Q J)).rbrKnowledgeSoundness init impl
        (assocRel (relJRelaxed encHat J δh)) (assocRel (relRelaxed (P.code P.r) δ))
        (rbrErrors (P.beepSwitch encHat Q J) (P.errorsSwitch ...))

  It says: the verifier of Construction 4.3, as an ArkLib verifier, has ArkLib's round-by-round
  knowledge soundness, from the relaxed relation `R_Ĉ^δ̂` to the relaxed relation `R_C^δ`, and
  the error of the verifier's message of the round `j` is the number `P.errorsSwitch ... j`:
  `κ_pin + κ_sample` for `j = 0`, `κ_query` for `j = 1`, `κ_batch` for `j = 2`, and `κ_fold,i`
  for `j = i + 2`.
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

## The two kinds of statements on soundness

A statement of round-by-round knowledge soundness without `With` in its name says that some
extractor and some knowledge state function satisfy ArkLib's bound. As in Definition 2.12, the
extractor is then any function, so the statement says nothing about how the witness is computed.
ArkLib proves what is left of it: when the type of the input witnesses is nonempty, as it is in
Theorem 4.6, such a statement holds if and only if the verifier has round-by-round soundness for
the languages of the two relations, the sets of the statements that have a witness
(`Verifier.rbrSoundness_iff_rbrKnowledgeSoundness`, in the file
`OracleReduction/Security/Implications.lean` of ArkLib). The theorem
`append_rbrKnowledgeSoundness`, on the composition of two verifiers, is of this kind in its
hypotheses and in its conclusion.

Knowledge soundness without a named extractor is similar. The statements
`..._knowledgeSoundness` and `..._knowledgeSoundness_mca` say that some extractor works, which
ArkLib proves equivalent to a bound for the statements that have no witness: no prover makes
the verifier accept from such a statement, with an output that is in the output relation with
the prover's output witness, with probability above the error
(`Verifier.knowledgeSoundness_iff_relationSoundness`, in
`OracleReduction/Security/UnboundedExtraction.lean`, a file of ArkLib that is not imported by
this folder).

The statements with `With` in their names are about a named extractor: `extractor oSpec I ext`,
and, for knowledge soundness, ArkLib's `foldExtractor` of it. Here `ext` is any extractor that
solves the system of the paper's proof (the properties `IsExtractorSwitch`, `IsExtractorBatch`
and `IsExtractor` of `BEEP/IORArkLib/Extra/Defs.lean`: in the rounds before the folds the
extractor returns the witness that it receives, and in each fold it outputs a solution of the
system (e:beep_system), without its second line, whenever there is one; see item 22 of the
differences in that file). Such extractors exist (`P.exists_isExtractorSwitch`,
`P.exists_isExtractorBatch`, `P.exists_isExtractor`). These are the statements that say how a
witness is obtained. Nothing here bounds the running time of these extractors.

A statement `..._rbrKnowledgeSoundnessWith_of_isExtractor` says less than the theorem of
`BEEP/IORArkLib/Proof.lean` that it comes from (`..._rbr_of_isExtractor_proof`). That theorem
gives one knowledge state function of Definition 2.11 that works for all these extractors. Here,
for each extractor there is some knowledge state function of ArkLib, with the weaker properties
of item 17 of the differences in `BEEP/IORArkLib/Defs.lean`, and the statement does not say how
these are related. (In the proof they all have the same predicate, made from that one function;
the type of ArkLib's object depends on the extractor.)

## Differences from the statement in the paper

1. **The notions of completeness and of soundness are ArkLib's,** not Definitions 2.9 and 2.12
   of the paper. The proofs show that the paper's definitions give ArkLib's; the other
   direction is not formalized. Items 12 to 21 of the list of differences in
   `BEEP/IORArkLib/Defs.lean` compare the two. The statements on knowledge soundness are not in
   the paper's theorem.
2. **`k ≥ 2` in the basic form only.** The statements on the completeness and on the soundness
   of `P.beep` assume `1 ≤ P.r`: with `k = 1` there is no fold round, and `P.beep` is not the
   protocol of the paper (item 2 of the list of `BEEP/IORArkLib/Extra/Defs.lean`). The
   statements for `P.beepSwitch` and `P.beepBatch` hold for every `r ≥ 0`.
3. **The first part does not assume `δ_0 < Δ(C)`.** The paper assumes it for the whole theorem,
   and its proof uses it only for one line of the system that the extractor solves; the proof
   here does not need that line (see `BEEP/IORArkLib/Proof.lean`). The second part assumes it,
   because the second part of Theorem 3.4 does.
4. **Weaker hypotheses on the parameters:** `δ ≥ 0` instead of `δ ∈ (0, 1)`, `δ̂ ≤ 1` instead of
   `δ̂ ∈ (0, 1)`, and `p_j > 0` instead of `p_j ∈ [1/|F|, 1]`. The number `p_1` plays no role: it
   appears in `κ_sample` as `p_1^0 = 1`. The numbers `Q` and `J` are any natural numbers (the
   paper has `Q ≥ 1` and `Ĵ ≥ 1`). The map `encHat` is any linear map: it need not be injective
   (the paper's `Ĉ` has dimension `k ℓ`, that is, an injective encoding map). As in
   `BEEP/Scalar`, that `n` is a power of two, that `ε_j ≤ 1` and that `L_j ≥ 1` are not used.
5. **The number of linear constraints is a parameter.** In the paper an instance of `R_Ĉ`
   carries its number `Ĵ` of linear constraints, and the verifier's message `γ` is in
   `F^(Ĵ + Q)`. Here `J` is a parameter of `P.beepSwitch` and `P.beepBatch`, and an instance is a
   tuple of `J` constraints, because the types of the verifier's messages of an IOR do not depend
   on the instance. The statements hold for every `J`.
6. **The two special cases are separate protocols.** `P.beepBatch J` is not defined as
   `P.beepSwitch` with `Q = 0`, and `P.beep` is not `P.beepBatch 1`: each is defined on its own,
   without the rounds that are skipped, and the three share the fold rounds (`Claim.step`). In
   particular `P.beepBatch 1` has the round of `γ`, which the paper skips when `Ĵ + Q = 1`; the
   statements for it have the errors `κ_pin + κ_sample` and `κ_batch`, and those for `P.beep`
   have `κ_sample` only.
7. **The code `Ĉ` has its symbols in `F`,** as in the paper (`Ĉ ⊂ F^n̂`), and the distance of
   `R_Ĉ^δ̂` counts the positions of `ιh`. In the case without a new oracle the input oracle is a
   word of `C^{≡k}`, whose symbols are the columns in `F^k`, and the distance of
   `R_{C^{≡k}}^{δ_0}` counts columns.
8. **The protocols are the modified ones of the paper's proof:** the prover's reply `b_0` to `z`
   is its message of the next round that takes place (Round 2 in `P.beepSwitch`, Round 3 in
   `P.beepBatch`, and it is part of the message of the first fold in `P.beep`); the prover's
   message of Round 1 is the new oracle `f` in `P.beepSwitch` and it is empty in the other two;
   the prover's message of Round 3 in `P.beepSwitch` is empty. The paper proves the theorem for
   these protocols.
9. **The extractor.** Definition 2.12 asks for an extractor and does not bound it, and neither
   do ArkLib's notions; the statements without `With` in their names say that there is one. The
   sentence "The extractor is polynomial on `n`, `ℓ`, `k`, `log |F|` and `binom(n, s)`, and it
   does not use a decoder for the codes `C_j`" is not formalized, because running times are not.
   In its place, the statements `..._of_isExtractor` hold for every extractor that is the
   identity before the folds and that outputs a solution of the system (e:beep_system) whenever
   there is one, and when `δ_0 < Δ(C)`, as the paper assumes, the extractor of the paper's proof
   is such an extractor: it goes through the sets `S' ⊆ S_α` that miss `s` positions and solves
   a linear system for each. Three points on this:
   * the system here has no second line; by `P.foldM_eq_of_caUpTo` this changes nothing when
     `δ_0 < Δ(C)`, and it is why the first part needs no hypothesis on the minimum distance.
     Without `δ_0 < Δ(C)` the procedure of the paper, which asks for the second line too, may
     find no solution where the system here has one, and then it is not such an extractor. The
     two other differences from the paper's description are in item 22 of the list of
     `BEEP/IORArkLib/Extra/Defs.lean`;
   * that the paper's procedure, as an algorithm, meets `IsExtractor` is argued in words (the
     procedure itself is not written in Lean);
   * the extractors that the proofs of the statements without a named extractor and of
     `P.exists_isExtractor`, `P.exists_isExtractorBatch` and `P.exists_isExtractorSwitch` use
     are defined with the axiom of choice.
10. **Not formalized:** the query model of an IOR (the verifier here is a function of the whole
    transcript and of the oracle; in Round 2 it uses the oracle `ĝ` only through the values
    `ĝ(x_1), ..., ĝ(x_Q)`, by the definition of `switchClaims`), that the prover may choose
    whether to send a new oracle (the two choices are `P.beepSwitch` and `P.beepBatch`), and the
    proof length and query complexity of Construction 4.3.
11. **Knowledge state witnesses are typed** by round (`P.StateWitSwitch`, `P.StateWitBatch`,
    `P.StateWit`), and the errors do not depend on the instance. See item 18 of the list of
    `BEEP/IORArkLib/Extra/Defs.lean` and item 19 of the list of `BEEP/IORArkLib/Defs.lean`.
-/

-- The names of VCVio and of ArkLib without their prefixes, and the notation `ℝ≥0`.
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

/-! ### Theorem 4.6 for Construction 4.3

The six statements for Construction 4.3 that are not in `BEEP/IORArkLib/Theorem.lean`. -/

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

/-- **Theorem 4.6, the first part, for the extractors of the paper's proof, with ArkLib's
definition.** Under the hypotheses of `beepSwitch_rbrKnowledgeSoundness`, for every extractor
`ext` that is the identity in Rounds 1 to 3 and that solves the system of the paper's proof in
each fold (`IsExtractorSwitch`), ArkLib's bound holds with the errors of
`beepSwitch_rbrKnowledgeSoundness` for the extractor `extractor oSpec _ ext` and some knowledge
state function of ArkLib. -/
theorem beepSwitch_rbrKnowledgeSoundnessWith_of_isExtractor (Q J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (s : ℕ) {δh : ℝ} (hδh : δh ≤ 1) (L : ℕ → ℕ) (ε : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hε : ∀ j, j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    ∀ ext, P.IsExtractorSwitch encHat Q J δ s ext →
      ∃ kSF : (verifier oSpec (P.beepSwitch encHat Q J)).KnowledgeStateFunction init impl
          (assocRel (relJRelaxed encHat J δh)) (assocRel (relRelaxed (P.code P.r) δ))
          (extractor oSpec (P.beepSwitch encHat Q J) ext),
        (verifier oSpec (P.beepSwitch encHat Q J)).rbrKnowledgeSoundnessWith init impl
          (assocRel (relJRelaxed encHat J δh)) (assocRel (relRelaxed (P.code P.r) δ))
          (witMid (P.beepSwitch encHat Q J) P.StateWitSwitch)
          (extractor oSpec (P.beepSwitch encHat Q J) ext) kSF
          (rbrErrors (P.beepSwitch encHat Q J)
            (P.errorsSwitch (L 0) (ε 0) δh Q (P.epsDeep δ s (fun _ => Fintype.card F) L ε t)
              t p)) :=
  rbrKnowledgeSoundnessWith_of_forall_rbrErrors_proof oSpec _ init impl
    (P.beepSwitch_rbr_of_isExtractor_proof encHat Q J hδ s hδh L ε t p hL hε ht hp)

/-- **Theorem 4.6, the second part, for the extractors of the paper's proof, with ArkLib's
definition.** As `beepSwitch_rbrKnowledgeSoundnessWith_of_isExtractor`, under the hypotheses and
with the errors of `beepSwitch_rbrKnowledgeSoundness_mca`. -/
theorem beepSwitch_rbrKnowledgeSoundnessWith_mca_of_isExtractor (Q J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (s : ℕ) {δh : ℝ} (hδh : δh ≤ 1) (L : ℕ → ℕ) (ε εM : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hΔ : P.LtMinDist (P.δAt δ s 0))
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hMCA : ∀ j, 1 ≤ j → j ≤ P.r →
      (P.code j).MCAError (P.code j).allPairs (P.δAt δ s j) s (εM j))
    (hε : ∀ j, j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    ∀ ext, P.IsExtractorSwitch encHat Q J δ s ext →
      ∃ kSF : (verifier oSpec (P.beepSwitch encHat Q J)).KnowledgeStateFunction init impl
          (assocRel (relJRelaxed encHat J δh)) (assocRel (relRelaxed (P.code P.r) δ))
          (extractor oSpec (P.beepSwitch encHat Q J) ext),
        (verifier oSpec (P.beepSwitch encHat Q J)).rbrKnowledgeSoundnessWith init impl
          (assocRel (relJRelaxed encHat J δh)) (assocRel (relRelaxed (P.code P.r) δ))
          (witMid (P.beepSwitch encHat Q J) P.StateWitSwitch)
          (extractor oSpec (P.beepSwitch encHat Q J) ext) kSF
          (rbrErrors (P.beepSwitch encHat Q J)
            (P.errorsSwitch (L 0) (ε 0) δh Q
              (P.epsDeep δ s (fun j => εM j * Fintype.card F) L ε t)
              (fun j => t j + 2 * L (j - 1)) p)) :=
  rbrKnowledgeSoundnessWith_of_forall_rbrErrors_proof oSpec _ init impl
    (P.beepSwitch_rbr_mca_of_isExtractor_proof encHat Q J hδ s hδh L ε εM t p hΔ hL hMCA hε ht hp)

/-- **Theorem 4.6 gives knowledge soundness (the first part).** Under the hypotheses of
`beepSwitch_rbrKnowledgeSoundness`, the verifier of Construction 4.3 has ArkLib's knowledge
soundness from `R_Ĉ^δ̂` to `R_C^δ`, with the sum of the errors of the `r + 3` rounds:
`κ_pin + κ_sample + κ_query + κ_batch + κ_fold,1 + ... + κ_fold,r`. The extractor is any
function here; `beepSwitch_knowledgeSoundnessWith_of_isExtractor` names it. -/
theorem beepSwitch_knowledgeSoundness (Q J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) {δh : ℝ}
    (hδh : δh ≤ 1) (L : ℕ → ℕ) (ε : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hε : ∀ j, j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    (verifier oSpec (P.beepSwitch encHat Q J)).knowledgeSoundness init impl
      (assocRel (relJRelaxed encHat J δh)) (assocRel (relRelaxed (P.code P.r) δ))
      (∑ j ∈ Finset.range (P.r + 3),
        (P.errorsSwitch (L 0) (ε 0) δh Q (P.epsDeep δ s (fun _ => Fintype.card F) L ε t) t p
          j).toNNReal) :=
  knowledgeSoundness_of_rbrKnowledgeSound_proof oSpec _ init impl
    (P.beepSwitch_rbr_proof encHat Q J hδ s hδh L ε t p hL hε ht hp)

/-- **Theorem 4.6 gives knowledge soundness (the second part).** As
`beepSwitch_knowledgeSoundness`, under the hypotheses and with the errors of
`beepSwitch_rbrKnowledgeSoundness_mca`. -/
theorem beepSwitch_knowledgeSoundness_mca (Q J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) {δh : ℝ}
    (hδh : δh ≤ 1) (L : ℕ → ℕ) (ε εM : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hΔ : P.LtMinDist (P.δAt δ s 0))
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hMCA : ∀ j, 1 ≤ j → j ≤ P.r →
      (P.code j).MCAError (P.code j).allPairs (P.δAt δ s j) s (εM j))
    (hε : ∀ j, j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    (verifier oSpec (P.beepSwitch encHat Q J)).knowledgeSoundness init impl
      (assocRel (relJRelaxed encHat J δh)) (assocRel (relRelaxed (P.code P.r) δ))
      (∑ j ∈ Finset.range (P.r + 3),
        (P.errorsSwitch (L 0) (ε 0) δh Q (P.epsDeep δ s (fun j => εM j * Fintype.card F) L ε t)
          (fun j => t j + 2 * L (j - 1)) p j).toNNReal) :=
  knowledgeSoundness_of_rbrKnowledgeSound_proof oSpec _ init impl
    (P.beepSwitch_rbr_mca_proof encHat Q J hδ s hδh L ε εM t p hΔ hL hMCA hε ht hp)

/-- **Theorem 4.6 gives knowledge soundness for the extractors of the paper's proof (the first
part).** Under the hypotheses of `beepSwitch_rbrKnowledgeSoundness`, for every extractor `ext`
that is the identity in Rounds 1 to 3 and that solves the system of the paper's proof in each
fold (`IsExtractorSwitch`), ArkLib's bound on knowledge soundness holds, with the sum of
`beepSwitch_knowledgeSoundness`, for the extractor `(extractor oSpec _ ext).foldExtractor`. That
extractor applies `ext` to the prover's output witness along the transcript, from the last
round to the first. -/
theorem beepSwitch_knowledgeSoundnessWith_of_isExtractor (Q J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (s : ℕ) {δh : ℝ} (hδh : δh ≤ 1) (L : ℕ → ℕ) (ε : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hε : ∀ j, j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    ∀ ext, P.IsExtractorSwitch encHat Q J δ s ext →
      (verifier oSpec (P.beepSwitch encHat Q J)).knowledgeSoundnessWith init impl
        (assocRel (relJRelaxed encHat J δh)) (assocRel (relRelaxed (P.code P.r) δ))
        (extractor oSpec (P.beepSwitch encHat Q J) ext).foldExtractor
        (∑ j ∈ Finset.range (P.r + 3),
          (P.errorsSwitch (L 0) (ε 0) δh Q (P.epsDeep δ s (fun _ => Fintype.card F) L ε t) t p
            j).toNNReal) :=
  knowledgeSoundnessWith_of_forall_rbrErrors_proof oSpec _ init impl
    (P.beepSwitch_rbr_of_isExtractor_proof encHat Q J hδ s hδh L ε t p hL hε ht hp)

/-- **Theorem 4.6 gives knowledge soundness for the extractors of the paper's proof (the second
part).** As `beepSwitch_knowledgeSoundnessWith_of_isExtractor`, under the hypotheses and with
the errors of `beepSwitch_rbrKnowledgeSoundness_mca`. -/
theorem beepSwitch_knowledgeSoundnessWith_mca_of_isExtractor (Q J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (s : ℕ) {δh : ℝ} (hδh : δh ≤ 1) (L : ℕ → ℕ) (ε εM : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hΔ : P.LtMinDist (P.δAt δ s 0))
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hMCA : ∀ j, 1 ≤ j → j ≤ P.r →
      (P.code j).MCAError (P.code j).allPairs (P.δAt δ s j) s (εM j))
    (hε : ∀ j, j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    ∀ ext, P.IsExtractorSwitch encHat Q J δ s ext →
      (verifier oSpec (P.beepSwitch encHat Q J)).knowledgeSoundnessWith init impl
        (assocRel (relJRelaxed encHat J δh)) (assocRel (relRelaxed (P.code P.r) δ))
        (extractor oSpec (P.beepSwitch encHat Q J) ext).foldExtractor
        (∑ j ∈ Finset.range (P.r + 3),
          (P.errorsSwitch (L 0) (ε 0) δh Q
            (P.epsDeep δ s (fun j => εM j * Fintype.card F) L ε t)
            (fun j => t j + 2 * L (j - 1)) p j).toNNReal) :=
  knowledgeSoundnessWith_of_forall_rbrErrors_proof oSpec _ init impl
    (P.beepSwitch_rbr_mca_of_isExtractor_proof encHat Q J hδ s hδh L ε εM t p hΔ hL hMCA hε ht hp)

end General

/-! ### The last paragraph of Theorem 4.6: `Ĉ = C^{≡k}` and no new oracle -/

/-- **Theorem 4.6 without a new oracle, completeness, with ArkLib's definition.** When
`Ĉ = C^{≡k}` and the prover sends no new oracle, Construction 4.3, as an ArkLib reduction, is
perfectly complete from the relation `R_{C^{≡k}}`, for instances with `J` linear constraints, to
the relation `R_C`. -/
theorem beepBatch_perfectCompleteness (J : ℕ) :
    (reduction oSpec (P.beepBatch J)).perfectCompleteness init impl
      (assocRel (relJ (P.code 0).enc J)) (assocRel (rel (P.code P.r))) :=
  perfectCompleteness_of_complete_proof oSpec _ init impl (P.beepBatch_complete_proof J)

/-- **Theorem 4.6 without a new oracle, round-by-round knowledge soundness (the first part),
with ArkLib's definition.** Under the hypotheses of `beepSwitch_rbrKnowledgeSoundness` on `δ`,
`s`, `L`, `ε`, `t` and `p`, the verifier of Construction 4.3 without a new oracle has
round-by-round knowledge soundness from `R_{C^{≡k}}^{δ_0}` to `R_C^δ`. The error of the
verifier's message is `κ_pin + κ_sample` in the round `0`, `κ_batch = 1/|F|` in the round `1`,
and `κ_fold,i` in the round `i + 1`, the fold to level `i`. -/
theorem beepBatch_rbrKnowledgeSoundness (J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) (L : ℕ → ℕ)
    (ε : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hε : ∀ j, j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    (verifier oSpec (P.beepBatch J)).rbrKnowledgeSoundness init impl
      (assocRel (relJRelaxed (P.code 0).enc J (P.δAt δ s 0)))
      (assocRel (relRelaxed (P.code P.r) δ))
      (rbrErrors (P.beepBatch J)
        (P.errorsBatch (L 0) (ε 0) (P.epsDeep δ s (fun _ => Fintype.card F) L ε t) t p)) :=
  rbrKnowledgeSoundness_of_rbrKnowledgeSound_proof oSpec _ init impl
    (P.beepBatch_rbr_proof J hδ s L ε t p hL hε ht hp)

/-- **Theorem 4.6 without a new oracle, the second part, with ArkLib's definition.** Under the
hypotheses of `beepSwitch_rbrKnowledgeSoundness_mca` on `δ`, `s`, `L`, `ε`, `εM`, `t` and `p`,
the conclusion of `beepBatch_rbrKnowledgeSoundness` holds with
`ε_j^DEEP = (ε_MCA,j |F| L_j)³ ε_j / (t_j (t_j - 1) (t_j - N_j))` and with `t_i + 2 L_{i-1}` in
the place of `t_i` in `κ_fold,i`. -/
theorem beepBatch_rbrKnowledgeSoundness_mca (J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) (L : ℕ → ℕ)
    (ε εM : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ) (hΔ : P.LtMinDist (P.δAt δ s 0))
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hMCA : ∀ j, 1 ≤ j → j ≤ P.r →
      (P.code j).MCAError (P.code j).allPairs (P.δAt δ s j) s (εM j))
    (hε : ∀ j, j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    (verifier oSpec (P.beepBatch J)).rbrKnowledgeSoundness init impl
      (assocRel (relJRelaxed (P.code 0).enc J (P.δAt δ s 0)))
      (assocRel (relRelaxed (P.code P.r) δ))
      (rbrErrors (P.beepBatch J)
        (P.errorsBatch (L 0) (ε 0) (P.epsDeep δ s (fun j => εM j * Fintype.card F) L ε t)
          (fun j => t j + 2 * L (j - 1)) p)) :=
  rbrKnowledgeSoundness_of_rbrKnowledgeSound_proof oSpec _ init impl
    (P.beepBatch_rbr_mca_proof J hδ s L ε εM t p hΔ hL hMCA hε ht hp)

/-- **Theorem 4.6 without a new oracle, the first part, for the extractors of the paper's
proof, with ArkLib's definition.** Under the hypotheses of `beepBatch_rbrKnowledgeSoundness`,
for every extractor `ext` that is the identity in Rounds 1 and 3 and that solves the system of
the paper's proof in each fold (`IsExtractorBatch`), ArkLib's bound holds with the errors of
`beepBatch_rbrKnowledgeSoundness` for the extractor `extractor oSpec _ ext` and some knowledge
state function of ArkLib. -/
theorem beepBatch_rbrKnowledgeSoundnessWith_of_isExtractor (J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ)
    (L : ℕ → ℕ) (ε : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hε : ∀ j, j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    ∀ ext, P.IsExtractorBatch J δ s ext →
      ∃ kSF : (verifier oSpec (P.beepBatch J)).KnowledgeStateFunction init impl
          (assocRel (relJRelaxed (P.code 0).enc J (P.δAt δ s 0)))
          (assocRel (relRelaxed (P.code P.r) δ)) (extractor oSpec (P.beepBatch J) ext),
        (verifier oSpec (P.beepBatch J)).rbrKnowledgeSoundnessWith init impl
          (assocRel (relJRelaxed (P.code 0).enc J (P.δAt δ s 0)))
          (assocRel (relRelaxed (P.code P.r) δ)) (witMid (P.beepBatch J) P.StateWitBatch)
          (extractor oSpec (P.beepBatch J) ext) kSF
          (rbrErrors (P.beepBatch J)
            (P.errorsBatch (L 0) (ε 0) (P.epsDeep δ s (fun _ => Fintype.card F) L ε t) t p)) :=
  rbrKnowledgeSoundnessWith_of_forall_rbrErrors_proof oSpec _ init impl
    (P.beepBatch_rbr_of_isExtractor_proof J hδ s L ε t p hL hε ht hp)

/-- **Theorem 4.6 without a new oracle, the second part, for the extractors of the paper's
proof, with ArkLib's definition.** As `beepBatch_rbrKnowledgeSoundnessWith_of_isExtractor`, under
the hypotheses and with the errors of `beepBatch_rbrKnowledgeSoundness_mca`. -/
theorem beepBatch_rbrKnowledgeSoundnessWith_mca_of_isExtractor (J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (s : ℕ) (L : ℕ → ℕ) (ε εM : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hΔ : P.LtMinDist (P.δAt δ s 0))
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hMCA : ∀ j, 1 ≤ j → j ≤ P.r →
      (P.code j).MCAError (P.code j).allPairs (P.δAt δ s j) s (εM j))
    (hε : ∀ j, j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    ∀ ext, P.IsExtractorBatch J δ s ext →
      ∃ kSF : (verifier oSpec (P.beepBatch J)).KnowledgeStateFunction init impl
          (assocRel (relJRelaxed (P.code 0).enc J (P.δAt δ s 0)))
          (assocRel (relRelaxed (P.code P.r) δ)) (extractor oSpec (P.beepBatch J) ext),
        (verifier oSpec (P.beepBatch J)).rbrKnowledgeSoundnessWith init impl
          (assocRel (relJRelaxed (P.code 0).enc J (P.δAt δ s 0)))
          (assocRel (relRelaxed (P.code P.r) δ)) (witMid (P.beepBatch J) P.StateWitBatch)
          (extractor oSpec (P.beepBatch J) ext) kSF
          (rbrErrors (P.beepBatch J)
            (P.errorsBatch (L 0) (ε 0) (P.epsDeep δ s (fun j => εM j * Fintype.card F) L ε t)
              (fun j => t j + 2 * L (j - 1)) p)) :=
  rbrKnowledgeSoundnessWith_of_forall_rbrErrors_proof oSpec _ init impl
    (P.beepBatch_rbr_mca_of_isExtractor_proof J hδ s L ε εM t p hΔ hL hMCA hε ht hp)

/-- **Theorem 4.6 without a new oracle gives knowledge soundness (the first part).** Under the
hypotheses of `beepBatch_rbrKnowledgeSoundness`, the verifier of Construction 4.3 without a new
oracle has ArkLib's knowledge soundness from `R_{C^{≡k}}^{δ_0}` to `R_C^δ`, with the sum of the
errors of the `r + 2` rounds: `κ_pin + κ_sample + κ_batch + κ_fold,1 + ... + κ_fold,r`. The
extractor is any function here; `beepBatch_knowledgeSoundnessWith_of_isExtractor` names it. -/
theorem beepBatch_knowledgeSoundness (J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) (L : ℕ → ℕ)
    (ε : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hε : ∀ j, j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    (verifier oSpec (P.beepBatch J)).knowledgeSoundness init impl
      (assocRel (relJRelaxed (P.code 0).enc J (P.δAt δ s 0)))
      (assocRel (relRelaxed (P.code P.r) δ))
      (∑ j ∈ Finset.range (P.r + 2),
        (P.errorsBatch (L 0) (ε 0) (P.epsDeep δ s (fun _ => Fintype.card F) L ε t) t p
          j).toNNReal) :=
  knowledgeSoundness_of_rbrKnowledgeSound_proof oSpec _ init impl
    (P.beepBatch_rbr_proof J hδ s L ε t p hL hε ht hp)

/-- **Theorem 4.6 without a new oracle gives knowledge soundness (the second part).** As
`beepBatch_knowledgeSoundness`, under the hypotheses and with the errors of
`beepBatch_rbrKnowledgeSoundness_mca`. -/
theorem beepBatch_knowledgeSoundness_mca (J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) (L : ℕ → ℕ)
    (ε εM : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ) (hΔ : P.LtMinDist (P.δAt δ s 0))
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hMCA : ∀ j, 1 ≤ j → j ≤ P.r →
      (P.code j).MCAError (P.code j).allPairs (P.δAt δ s j) s (εM j))
    (hε : ∀ j, j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    (verifier oSpec (P.beepBatch J)).knowledgeSoundness init impl
      (assocRel (relJRelaxed (P.code 0).enc J (P.δAt δ s 0)))
      (assocRel (relRelaxed (P.code P.r) δ))
      (∑ j ∈ Finset.range (P.r + 2),
        (P.errorsBatch (L 0) (ε 0) (P.epsDeep δ s (fun j => εM j * Fintype.card F) L ε t)
          (fun j => t j + 2 * L (j - 1)) p j).toNNReal) :=
  knowledgeSoundness_of_rbrKnowledgeSound_proof oSpec _ init impl
    (P.beepBatch_rbr_mca_proof J hδ s L ε εM t p hΔ hL hMCA hε ht hp)

/-- **Theorem 4.6 without a new oracle gives knowledge soundness for the extractors of the
paper's proof (the first part).** Under the hypotheses of `beepBatch_rbrKnowledgeSoundness`, for
every extractor `ext` that is the identity in Rounds 1 and 3 and that solves the system of the
paper's proof in each fold (`IsExtractorBatch`), ArkLib's bound on knowledge soundness holds,
with the sum of `beepBatch_knowledgeSoundness`, for the extractor
`(extractor oSpec _ ext).foldExtractor`. -/
theorem beepBatch_knowledgeSoundnessWith_of_isExtractor (J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ)
    (L : ℕ → ℕ) (ε : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hε : ∀ j, j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    ∀ ext, P.IsExtractorBatch J δ s ext →
      (verifier oSpec (P.beepBatch J)).knowledgeSoundnessWith init impl
        (assocRel (relJRelaxed (P.code 0).enc J (P.δAt δ s 0)))
        (assocRel (relRelaxed (P.code P.r) δ))
        (extractor oSpec (P.beepBatch J) ext).foldExtractor
        (∑ j ∈ Finset.range (P.r + 2),
          (P.errorsBatch (L 0) (ε 0) (P.epsDeep δ s (fun _ => Fintype.card F) L ε t) t p
            j).toNNReal) :=
  knowledgeSoundnessWith_of_forall_rbrErrors_proof oSpec _ init impl
    (P.beepBatch_rbr_of_isExtractor_proof J hδ s L ε t p hL hε ht hp)

/-- **Theorem 4.6 without a new oracle gives knowledge soundness for the extractors of the
paper's proof (the second part).** As `beepBatch_knowledgeSoundnessWith_of_isExtractor`, under
the hypotheses and with the errors of `beepBatch_rbrKnowledgeSoundness_mca`. -/
theorem beepBatch_knowledgeSoundnessWith_mca_of_isExtractor (J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (s : ℕ) (L : ℕ → ℕ) (ε εM : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hΔ : P.LtMinDist (P.δAt δ s 0))
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hMCA : ∀ j, 1 ≤ j → j ≤ P.r →
      (P.code j).MCAError (P.code j).allPairs (P.δAt δ s j) s (εM j))
    (hε : ∀ j, j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    ∀ ext, P.IsExtractorBatch J δ s ext →
      (verifier oSpec (P.beepBatch J)).knowledgeSoundnessWith init impl
        (assocRel (relJRelaxed (P.code 0).enc J (P.δAt δ s 0)))
        (assocRel (relRelaxed (P.code P.r) δ))
        (extractor oSpec (P.beepBatch J) ext).foldExtractor
        (∑ j ∈ Finset.range (P.r + 2),
          (P.errorsBatch (L 0) (ε 0) (P.epsDeep δ s (fun j => εM j * Fintype.card F) L ε t)
            (fun j => t j + 2 * L (j - 1)) p j).toNNReal) :=
  knowledgeSoundnessWith_of_forall_rbrErrors_proof oSpec _ init impl
    (P.beepBatch_rbr_mca_of_isExtractor_proof J hδ s L ε εM t p hΔ hL hMCA hε ht hp)

/-! ### The last paragraph of Theorem 4.6: the basic form -/

/-- **Theorem 4.6 for the basic form, completeness, with ArkLib's definition.** The basic form
of Construction 4.3, as an ArkLib reduction, is perfectly complete from the relation
`R_{C^{≡k}}`, for instances with one linear constraint, to the relation `R_C`. The statements on
the basic form assume `1 ≤ P.r`, that is, `k ≥ 2` (item 2 of the differences in
`BEEP/IORArkLib/Extra/Defs.lean`). -/
theorem beep_perfectCompleteness (hr : 1 ≤ P.r) :
    (reduction oSpec P.beep).perfectCompleteness init impl
      (assocRel P.relIn) (assocRel (rel (P.code P.r))) :=
  perfectCompleteness_of_complete_proof oSpec _ init impl (P.beep_complete_proof hr)

/-- **Theorem 4.6 for the basic form, round-by-round knowledge soundness (the first part), with
ArkLib's definition.** Let `δ ≥ 0` and let `s` be an agreement loss. For each `j ∈ [r]`, let
`C_j` be `(δ_j, L_j)`-list decodable (`hL`), let `ε_j` be an error bound of the zero evader of
level `j` (`hε`), and let `t_j ≥ N_j + 1` be an integer (`ht`); for each `j ∈ {2, ..., r}` let
`p_j > 0` (`hp`). Then the verifier of the basic form of Construction 4.3 has round-by-round
knowledge soundness from `R_{C^{≡k}}^{δ_0}` to `R_C^δ`. The error of the verifier's message is
`κ_sample` in the round `0`, and `κ_fold,i` in the round `i`, the fold to level `i`, for
`ε_j^DEEP = (|F| L_j)³ ε_j / (t_j (t_j - 1) (t_j - N_j))`. -/
theorem beep_rbrKnowledgeSoundness (hr : 1 ≤ P.r) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) (L : ℕ → ℕ)
    (ε : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hL : ∀ j, 1 ≤ j → j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hε : ∀ j, 1 ≤ j → j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    (verifier oSpec P.beep).rbrKnowledgeSoundness init impl
      (assocRel (P.relInRelaxed (P.δAt δ s 0))) (assocRel (relRelaxed (P.code P.r) δ))
      (rbrErrors P.beep (P.errors (P.epsDeep δ s (fun _ => Fintype.card F) L ε t) t p)) :=
  rbrKnowledgeSoundness_of_rbrKnowledgeSound_proof oSpec _ init impl
    (P.beep_rbr_proof hr hδ s L ε t p hL hε ht hp)

/-- **Theorem 4.6 for the basic form, the second part, with ArkLib's definition.** In addition
to the hypotheses of `beep_rbrKnowledgeSoundness`, let `δ_0 < Δ(C)` (`hΔ`), let `C^{≡k} = C_0`
be `(δ_0, L_0)`-list decodable (`hL` now includes `j = 0`), and for each `j ∈ [r]` let `C_j`
have `δ_j`-MCA error `ε_MCA,j` with agreement loss `s` (`hMCA`). Then the conclusion of
`beep_rbrKnowledgeSoundness` holds with
`ε_j^DEEP = (ε_MCA,j |F| L_j)³ ε_j / (t_j (t_j - 1) (t_j - N_j))` and with `t_i + 2 L_{i-1}` in
the place of `t_i` in `κ_fold,i`. -/
theorem beep_rbrKnowledgeSoundness_mca (hr : 1 ≤ P.r) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) (L : ℕ → ℕ)
    (ε εM : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ) (hΔ : P.LtMinDist (P.δAt δ s 0))
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hMCA : ∀ j, 1 ≤ j → j ≤ P.r →
      (P.code j).MCAError (P.code j).allPairs (P.δAt δ s j) s (εM j))
    (hε : ∀ j, 1 ≤ j → j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    (verifier oSpec P.beep).rbrKnowledgeSoundness init impl
      (assocRel (P.relInRelaxed (P.δAt δ s 0))) (assocRel (relRelaxed (P.code P.r) δ))
      (rbrErrors P.beep
        (P.errors (P.epsDeep δ s (fun j => εM j * Fintype.card F) L ε t)
          (fun j => t j + 2 * L (j - 1)) p)) :=
  rbrKnowledgeSoundness_of_rbrKnowledgeSound_proof oSpec _ init impl
    (P.beep_rbr_mca_proof hr hδ s L ε εM t p hΔ hL hMCA hε ht hp)

/-- **Theorem 4.6 for the basic form, the first part, for the extractors of the paper's proof,
with ArkLib's definition.** Under the hypotheses of `beep_rbrKnowledgeSoundness`, for every
extractor `ext` that solves the system of the paper's proof (`IsExtractor`), ArkLib's bound
holds with the errors of `beep_rbrKnowledgeSoundness` for the extractor `extractor oSpec _ ext`
and some knowledge state function of ArkLib. -/
theorem beep_rbrKnowledgeSoundnessWith_of_isExtractor (hr : 1 ≤ P.r) {δ : ℝ} (hδ : 0 ≤ δ)
    (s : ℕ) (L : ℕ → ℕ) (ε : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hL : ∀ j, 1 ≤ j → j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hε : ∀ j, 1 ≤ j → j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    ∀ ext, P.IsExtractor δ s ext →
      ∃ kSF : (verifier oSpec P.beep).KnowledgeStateFunction init impl
          (assocRel (P.relInRelaxed (P.δAt δ s 0))) (assocRel (relRelaxed (P.code P.r) δ))
          (extractor oSpec P.beep ext),
        (verifier oSpec P.beep).rbrKnowledgeSoundnessWith init impl
          (assocRel (P.relInRelaxed (P.δAt δ s 0))) (assocRel (relRelaxed (P.code P.r) δ))
          (witMid P.beep P.StateWit) (extractor oSpec P.beep ext) kSF
          (rbrErrors P.beep (P.errors (P.epsDeep δ s (fun _ => Fintype.card F) L ε t) t p)) :=
  rbrKnowledgeSoundnessWith_of_forall_rbrErrors_proof oSpec _ init impl
    (P.beep_rbr_of_isExtractor_proof hr hδ s L ε t p hL hε ht hp)

/-- **Theorem 4.6 for the basic form, the second part, for the extractors of the paper's proof,
with ArkLib's definition.** As `beep_rbrKnowledgeSoundnessWith_of_isExtractor`, under the
hypotheses and with the errors of `beep_rbrKnowledgeSoundness_mca`. -/
theorem beep_rbrKnowledgeSoundnessWith_mca_of_isExtractor (hr : 1 ≤ P.r) {δ : ℝ} (hδ : 0 ≤ δ)
    (s : ℕ) (L : ℕ → ℕ) (ε εM : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hΔ : P.LtMinDist (P.δAt δ s 0))
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hMCA : ∀ j, 1 ≤ j → j ≤ P.r →
      (P.code j).MCAError (P.code j).allPairs (P.δAt δ s j) s (εM j))
    (hε : ∀ j, 1 ≤ j → j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    ∀ ext, P.IsExtractor δ s ext →
      ∃ kSF : (verifier oSpec P.beep).KnowledgeStateFunction init impl
          (assocRel (P.relInRelaxed (P.δAt δ s 0))) (assocRel (relRelaxed (P.code P.r) δ))
          (extractor oSpec P.beep ext),
        (verifier oSpec P.beep).rbrKnowledgeSoundnessWith init impl
          (assocRel (P.relInRelaxed (P.δAt δ s 0))) (assocRel (relRelaxed (P.code P.r) δ))
          (witMid P.beep P.StateWit) (extractor oSpec P.beep ext) kSF
          (rbrErrors P.beep
            (P.errors (P.epsDeep δ s (fun j => εM j * Fintype.card F) L ε t)
              (fun j => t j + 2 * L (j - 1)) p)) :=
  rbrKnowledgeSoundnessWith_of_forall_rbrErrors_proof oSpec _ init impl
    (P.beep_rbr_mca_of_isExtractor_proof hr hδ s L ε εM t p hΔ hL hMCA hε ht hp)

/-- **Theorem 4.6 for the basic form gives knowledge soundness (the first part).** Under the
hypotheses of `beep_rbrKnowledgeSoundness`, the verifier of the basic form of Construction 4.3
has ArkLib's knowledge soundness from `R_{C^{≡k}}^{δ_0}` to `R_C^δ`, with the sum of the errors
of the `r + 1` rounds: `κ_sample + κ_fold,1 + ... + κ_fold,r`. The extractor is any function
here; `beep_knowledgeSoundnessWith_of_isExtractor` names it. -/
theorem beep_knowledgeSoundness (hr : 1 ≤ P.r) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) (L : ℕ → ℕ)
    (ε : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hL : ∀ j, 1 ≤ j → j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hε : ∀ j, 1 ≤ j → j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    (verifier oSpec P.beep).knowledgeSoundness init impl
      (assocRel (P.relInRelaxed (P.δAt δ s 0))) (assocRel (relRelaxed (P.code P.r) δ))
      (∑ j ∈ Finset.range (P.r + 1),
        (P.errors (P.epsDeep δ s (fun _ => Fintype.card F) L ε t) t p j).toNNReal) :=
  knowledgeSoundness_of_rbrKnowledgeSound_proof oSpec _ init impl
    (P.beep_rbr_proof hr hδ s L ε t p hL hε ht hp)

/-- **Theorem 4.6 for the basic form gives knowledge soundness (the second part).** As
`beep_knowledgeSoundness`, under the hypotheses and with the errors of
`beep_rbrKnowledgeSoundness_mca`. -/
theorem beep_knowledgeSoundness_mca (hr : 1 ≤ P.r) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) (L : ℕ → ℕ)
    (ε εM : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ) (hΔ : P.LtMinDist (P.δAt δ s 0))
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hMCA : ∀ j, 1 ≤ j → j ≤ P.r →
      (P.code j).MCAError (P.code j).allPairs (P.δAt δ s j) s (εM j))
    (hε : ∀ j, 1 ≤ j → j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    (verifier oSpec P.beep).knowledgeSoundness init impl
      (assocRel (P.relInRelaxed (P.δAt δ s 0))) (assocRel (relRelaxed (P.code P.r) δ))
      (∑ j ∈ Finset.range (P.r + 1),
        (P.errors (P.epsDeep δ s (fun j => εM j * Fintype.card F) L ε t)
          (fun j => t j + 2 * L (j - 1)) p j).toNNReal) :=
  knowledgeSoundness_of_rbrKnowledgeSound_proof oSpec _ init impl
    (P.beep_rbr_mca_proof hr hδ s L ε εM t p hΔ hL hMCA hε ht hp)

/-- **Theorem 4.6 for the basic form gives knowledge soundness for the extractors of the paper's
proof (the first part).** Under the hypotheses of `beep_rbrKnowledgeSoundness`, for every
extractor `ext` that solves the system of the paper's proof (`IsExtractor`), ArkLib's bound on
knowledge soundness holds, with the sum of `beep_knowledgeSoundness`, for the extractor
`(extractor oSpec _ ext).foldExtractor`. -/
theorem beep_knowledgeSoundnessWith_of_isExtractor (hr : 1 ≤ P.r) {δ : ℝ} (hδ : 0 ≤ δ)
    (s : ℕ) (L : ℕ → ℕ) (ε : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hL : ∀ j, 1 ≤ j → j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hε : ∀ j, 1 ≤ j → j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    ∀ ext, P.IsExtractor δ s ext →
      (verifier oSpec P.beep).knowledgeSoundnessWith init impl
        (assocRel (P.relInRelaxed (P.δAt δ s 0))) (assocRel (relRelaxed (P.code P.r) δ))
        (extractor oSpec P.beep ext).foldExtractor
        (∑ j ∈ Finset.range (P.r + 1),
          (P.errors (P.epsDeep δ s (fun _ => Fintype.card F) L ε t) t p j).toNNReal) :=
  knowledgeSoundnessWith_of_forall_rbrErrors_proof oSpec _ init impl
    (P.beep_rbr_of_isExtractor_proof hr hδ s L ε t p hL hε ht hp)

/-- **Theorem 4.6 for the basic form gives knowledge soundness for the extractors of the paper's
proof (the second part).** As `beep_knowledgeSoundnessWith_of_isExtractor`, under the hypotheses
and with the errors of `beep_rbrKnowledgeSoundness_mca`. -/
theorem beep_knowledgeSoundnessWith_mca_of_isExtractor (hr : 1 ≤ P.r) {δ : ℝ} (hδ : 0 ≤ δ)
    (s : ℕ) (L : ℕ → ℕ) (ε εM : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hΔ : P.LtMinDist (P.δAt δ s 0))
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hMCA : ∀ j, 1 ≤ j → j ≤ P.r →
      (P.code j).MCAError (P.code j).allPairs (P.δAt δ s j) s (εM j))
    (hε : ∀ j, 1 ≤ j → j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    ∀ ext, P.IsExtractor δ s ext →
      (verifier oSpec P.beep).knowledgeSoundnessWith init impl
        (assocRel (P.relInRelaxed (P.δAt δ s 0))) (assocRel (relRelaxed (P.code P.r) δ))
        (extractor oSpec P.beep ext).foldExtractor
        (∑ j ∈ Finset.range (P.r + 1),
          (P.errors (P.epsDeep δ s (fun j => εM j * Fintype.card F) L ε t)
            (fun j => t j + 2 * L (j - 1)) p j).toNNReal) :=
  knowledgeSoundnessWith_of_forall_rbrErrors_proof oSpec _ init impl
    (P.beep_rbr_mca_of_isExtractor_proof hr hδ s L ε εM t p hΔ hL hMCA hε ht hp)

end Theorem46

/-! ### The extractors of the paper's proof exist -/

namespace Setup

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

/-- An extractor that is the identity in Rounds 1 to 3 and that solves the system of the paper's
proof in each fold exists, for every `δ` and `s`. So the four statements
`beepSwitch_..._of_isExtractor` above are not empty. -/
theorem exists_isExtractorSwitch (Q J : ℕ) (δ : ℝ) (s : ℕ) :
    ∃ ext : (P.beepSwitch encHat Q J).Extractor P.StateWitSwitch,
      P.IsExtractorSwitch encHat Q J δ s ext :=
  P.exists_isExtractorSwitch_proof encHat Q J δ s

end General

/-- An extractor that is the identity in Rounds 1 and 3 and that solves the system of the paper's
proof in each fold exists, for every `δ` and `s`. So the four statements
`beepBatch_..._of_isExtractor` above are not empty. -/
theorem exists_isExtractorBatch (J : ℕ) (δ : ℝ) (s : ℕ) :
    ∃ ext : (P.beepBatch J).Extractor P.StateWitBatch, P.IsExtractorBatch J δ s ext :=
  P.exists_isExtractorBatch_proof J δ s

/-- An extractor that solves the system of the paper's proof exists, for every `δ` and `s`. So
the four statements `beep_..._of_isExtractor` above are not empty. -/
theorem exists_isExtractor (δ : ℝ) (s : ℕ) :
    ∃ ext : P.beep.Extractor P.StateWit, P.IsExtractor δ s ext :=
  P.exists_isExtractor_proof δ s

end Setup

/-! ### Composition, as in Lemma 2.13 -/

section Append

-- Two protocols: the output types of the first are the input types of the second.
variable {Inp Orc Wit Inp₂ Orc₂ Wit₂ Inp₃ Orc₃ Wit₃ : Type}
variable (I₁ : IOR Inp Orc Wit Inp₂ Orc₂ Wit₂) (I₂ : IOR Inp₂ Orc₂ Wit₂ Inp₃ Orc₃ Wit₃)

/-- **Composition, round-by-round knowledge soundness (as in Lemma 2.13).** If
`verifier oSpec I₁` has ArkLib's round-by-round knowledge soundness from `rel₁` to `rel₂` with
the errors `ε₁`, and `verifier oSpec I₂` has it from `rel₂` to `rel₃` with the errors `ε₂`, then
the verifier that runs the first and then the second on its output (ArkLib's `Verifier.append`)
has it from `rel₁` to `rel₃`, with the errors `ε₁` on the challenges of `I₁` and `ε₂` on those
of `I₂`. The hypotheses are in ArkLib's form, the form of the statements
`..._rbrKnowledgeSoundness` of Theorem 4.6; the relation in the middle, with its type of
witnesses, must be the same for the two protocols. The conclusion is about ArkLib's composed
verifier, which is not of the form `verifier oSpec I`, so the theorems of this folder do not
apply to it. This is ArkLib's theorem on the composition of two verifiers the first of
which is guarded (`Verifier.append_rbrKnowledgeSoundness_of_guarded_first`); the first verifier
is guarded because the two types of its output statement are assumed nonempty. The hypotheses
and the conclusion say that some extractor works (see "The two kinds of statements on
soundness" in the module documentation). ArkLib has the same theorem for named extractors,
`Verifier.append_rbrKnowledgeSoundnessWith_of_guarded_first`, which this file does not use. -/
theorem append_rbrKnowledgeSoundness [Nonempty Inp₂] [Nonempty Orc₂] {WitA WitB WitC : Type}
    {rel₁ : Set ((Inp × Orc) × WitA)} {rel₂ : Set ((Inp₂ × Orc₂) × WitB)}
    {rel₃ : Set ((Inp₃ × Orc₃) × WitC)} {ε₁ : (pSpec I₁).ChallengeIdx → ℝ≥0}
    {ε₂ : (pSpec I₂).ChallengeIdx → ℝ≥0}
    (h₁ : (verifier oSpec I₁).rbrKnowledgeSoundness init impl rel₁ rel₂ ε₁)
    (h₂ : (verifier oSpec I₂).rbrKnowledgeSoundness init impl rel₂ rel₃ ε₂) :
    ((verifier oSpec I₁).append (verifier oSpec I₂)).rbrKnowledgeSoundness init impl rel₁ rel₃
      (Sum.elim ε₁ ε₂ ∘ ChallengeIdx.sumEquiv.symm) :=
  append_rbrKnowledgeSoundness_proof oSpec I₁ I₂ init impl h₁ h₂

end Append

/-! ### Reading aids: the shape of the protocol specification -/

section Shape

-- A protocol: a record `IOR` of `BEEP/IORArkLib/Defs.lean`.
variable {Inp Orc Wit Inp' Orc' Wit' : Type} (I : IOR Inp Orc Wit Inp' Orc' Wit')

/-- In `pSpec I`, the message number `2 * j` is sent by the prover. -/
theorem pSpec_dir_even (j : ℕ) (h : 2 * j < 2 * I.rounds) :
    (pSpec I).dir ⟨2 * j, h⟩ = Direction.P_to_V :=
  pSpec_dir_even_proof I j h

/-- In `pSpec I`, the message number `2 * j + 1` is sent by the verifier. -/
theorem pSpec_dir_odd (j : ℕ) (h : 2 * j + 1 < 2 * I.rounds) :
    (pSpec I).dir ⟨2 * j + 1, h⟩ = Direction.V_to_P :=
  pSpec_dir_odd_proof I j h

/-- In `pSpec I`, the message number `2 * j` has the type `I.Msg j` of the prover's message of
the round `j`. -/
theorem pSpec_type_even (j : ℕ) (h : 2 * j < 2 * I.rounds) :
    (pSpec I).«Type» ⟨2 * j, h⟩ = I.Msg j :=
  pSpec_type_even_proof I j h

/-- In `pSpec I`, the message number `2 * j + 1` has the type `I.Chal j` of the verifier's
message of the round `j`. -/
theorem pSpec_type_odd (j : ℕ) (h : 2 * j + 1 < 2 * I.rounds) :
    (pSpec I).«Type» ⟨2 * j + 1, h⟩ = I.Chal j :=
  pSpec_type_odd_proof I j h

/-- The error that `rbrErrors I κ` gives to the challenge number `i`, the verifier's message of
the round `i / 2`, is the real number `κ (i / 2)`, or `0` if `κ (i / 2)` is negative. -/
theorem coe_rbrErrors (κ : ℕ → ℝ) (i : (pSpec I).ChallengeIdx) :
    ((rbrErrors I κ i : ℝ≥0) : ℝ) = max (κ (i.1.val / 2)) 0 :=
  coe_rbrErrors_proof I κ i

end Shape

/-! ### Reading aids: the protocols and the relations -/

namespace Setup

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

/-- Construction 4.3 has `r + 3 = log k + 3` rounds. -/
theorem beepSwitch_rounds (Q J : ℕ) : (P.beepSwitch encHat Q J).rounds = P.r + 3 :=
  P.beepSwitch_rounds_proof encHat Q J

end General

/-- Construction 4.3 without a new oracle has `r + 2 = log k + 2` rounds. -/
theorem beepBatch_rounds (J : ℕ) : (P.beepBatch J).rounds = P.r + 2 :=
  P.beepBatch_rounds_proof J

/-- The basic form of Construction 4.3 has `r + 1 = log k + 1` rounds. -/
theorem beep_rounds : P.beep.rounds = P.r + 1 :=
  P.beep_rounds_proof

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

end BEEP.IORArkLib
