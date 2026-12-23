-- [AI-drafted (claude-fable-5-2), 2026-12-16, at the author's request, which was to formalize
-- Theorem 4.6 of `paper/main.typ`: the definitions that the statements of
-- `BEEP/Fold/Theorem.lean` use. They are those of Sections 2.4 and 4.1 of the paper as of
-- December 16, 2026 (branch `samples-once-list-free`, commit `4d9a040`), and they build on
-- `BEEP/Scalar/Defs.lean`. Please review the definitions against the paper; the dictionary and
-- the list of differences are in the module documentation.]
-- [AI-revised (claude-fable-5-2), 2026-12-18, at the author's request, which was to update the
-- formalization after the changes to the main results of Section 4. New definitions: Construction
-- 4.3 as an IOR from `R_Ĉ` to `R_C` (`beepSwitch`) and its case without a new oracle
-- (`beepBatch`), the relations for instances with `J` linear constraints (`relJ`,
-- `relJRelaxed`), the linear claims of Round 2 and their batching (`switchClaims`, `encRow`,
-- `batch`), the errors with `κ_pin`, `κ_query` and `κ_batch` (`errorsSwitch`, `errorsBatch`), and
-- the extractors (`IsExtractorSwitch`, `IsExtractorBatch`). The definitions of December 16 are
-- unchanged; `beep` is now the basic form of the construction. The paper is the one of
-- December 18, 2026 (branch `samples-once-list-free`, commit `c77ddc0`). Please review the new
-- definitions against the paper.]
-- [AI-revised (claude-fable-5-2), 2026-12-22, after the author renamed this folder from
-- `BEEP/Fold` to `BEEP/IOR` (commit `452e687`): the namespace is now `BEEP.IOR` (it was
-- `BEEP.Fold`), the comments below have the new names, and a line switches off Mathlib's warning
-- on the repeated `IOR` of `BEEP.IOR.IOR`, the full name of the structure `IOR`. No definition
-- changed. The entries above keep the names of their day; please review]
-- [AI-revised (claude-fable-5-2), 2026-12-22, in the evening, after the author found
-- `claimSwitch` hard to read and asked for a more readable form. Its two cases now take the
-- transcript apart with a pattern, which gives the messages the names of the paper (`f`, `z`,
-- `b₀`, `x`, `γ`, and `tr`, `fm`, `α` in a fold round), in the place of projections such as
-- `tr.1.1.2.2`, and `let` names the pair `(μ_0, v_0)` and the claim of the level before. The
-- function is the same: a Lean proof, which is not kept in the repository, shows that it
-- equals the definition of before on every level and every transcript, and no proof of this
-- folder changed. The reading guide says what such a pattern and `let` are. The same change
-- was made to the copy of the definition in `BEEP/IORArkLib/Defs.lean`; please review]
-- [AI-revised (claude-fable-5-2), 2026-12-22, later in the evening, at the author's request,
-- which was to name the entries of a transcript wherever one is taken apart, as was done for
-- `claimSwitch`: `claim`, `witAt`, `claimBatch`, `witAtBatch`, `proverBatch`, `witAtSwitch`
-- and `proverSwitch` now take the transcript apart with a pattern, in the place of
-- projections such as `tr.2.2`, and `let` names the claim of the level before. The functions
-- are the same: a Lean proof, which is not kept in the repository, shows for each of them
-- that it equals the definition of before on all its arguments. The same was done in
-- `BEEP/IORArkLib`, and to the state functions and three cases of the proofs in
-- `Proof.lean`; please review]
-- [AI-revised (claude-fable-5-2), 2026-12-22, late in the evening, at the author's request,
-- which was to give the relations the treatment of the transcripts: `rel`, `relRelaxed`,
-- `relJ`, `relJRelaxed`, `relIn` and `relInRelaxed` are now written as sets of named triples,
-- `{(inp, f, w) | ...}`, in the place of `{x | ...}` with `x.1`, `x.2.1` and `x.2.2`. The
-- sets are the same: a Lean proof, which is not kept in the repository, shows for each of
-- them that it equals the definition of before. The reading guide says what the notation is.
-- The same was done in `BEEP/IORArkLib`, also to the state of its ArkLib prover; please
-- review]

-- A line starting with `--` is a comment, which Lean ignores. In this file each comment explains
-- the line, or the few lines, directly below it. The reading guide after the module documentation
-- explains the notation that `BEEP/Scalar/Defs.lean` does not already explain.

-- Load the definitions of Section 3 (`BEEP/Scalar/Defs.lean`), and with them Mathlib, Lean's
-- library of formalized mathematics. Every name used below and defined neither in this file nor
-- in `BEEP/Scalar/Defs.lean` (`Finset`, `Fintype.card`, `List.ofFn`, ...) comes from Mathlib.
import BEEP.Scalar.Defs

/-!
# The BEEP IOR: the definitions of Sections 2.4 and 4.1

Theorem 4.6 of the BEEP paper (`paper/main.typ`, Section 4.1, label `t:beep_soundness`,
"Completeness and round-by-round knowledge soundness of Construction 4.3") is formalized in three
files.

* `BEEP/IOR/Defs.lean` (this file): the definitions that the statements use. They are those of
  Section 2.4 (interactive oracle reductions, completeness, knowledge state functions,
  round-by-round knowledge soundness) and of Section 4 (the relation `R_{C'}`, at the start of
  the section, and in Section 4.1 its
  relaxation, the codes `C_j`, chains of zero evaders, Construction 4.3 and its two special
  cases, and the numbers `δ_j`, `ε_j^DEEP`, `κ_pin`, `κ_sample`, `κ_query`, `κ_batch` and
  `κ_fold,i` of Theorem 4.6), and the description of the extractors of the paper's proof
  (`IsExtractor`, `IsExtractorBatch`, `IsExtractorSwitch`). It has no lemma. Its proofs are the
  lines that make
  `Row.cons`, `encAt`, `code` and `cttOf` well defined (an index is in range, the encoding of
  `C_j` is linear and injective, the weights `(1 - α, α)` satisfy the assumption of Section 3,
  the polynomial `h_j` has degree at most `2`), and the instances that say that a type of
  verifier's messages or of knowledge state witnesses is not empty.
* `BEEP/IOR/Theorem.lean`: the statements, namely the completeness of Construction 4.3 and its
  round-by-round knowledge soundness, with the errors of the first and of the second part of
  Theorem 4.6, and the same errors for every extractor that solves the system of the paper's
  proof; each of them for the construction and for the two special cases of the last paragraph
  of the theorem. Every proof in it is one line, which calls a theorem of
  `BEEP/IOR/Proof.lean`.
* `BEEP/IOR/Proof.lean`: the proofs, with the definitions that only the proofs use (the events
  `D_{j,i}` and `G`, the knowledge state functions, extractors defined with the axiom of
  choice).

To know what is proved, read `BEEP/Scalar/Defs.lean` (for the notions of Section 3 that the
theorem uses: the relative distance, list decodability, the error bound of a zero evader, the MCA
error, the number `N`), then this file, and then `BEEP/IOR/Theorem.lean`. There is no need to
read `BEEP/IOR/Proof.lean`: Lean checks the proof of every statement of
`BEEP/IOR/Theorem.lean` when it compiles that file, and `check.sh` verifies that none of these
statements depends on a missing proof or on an axiom other than the three standard ones, and that
they mention only objects defined in this file, in `BEEP/Scalar/Defs.lean` or in Mathlib.

"IOR" is the BEEP IOR, the interactive oracle reduction of Construction 4.3. Until December 22,
2026 the folder was `BEEP/Fold` and the namespace `BEEP.Fold`, after the fold rounds of the
construction. The formalization uses Theorem 3.4 (`BEEP/Scalar`) for each of the codes
`C_1, ..., C_r`.

**The three forms of Construction 4.3.** The construction of the paper is an IOR from `R_Ĉ` to
`R_C` with three rounds before the folds: Round 1 (a new oracle `f` and the out of domain sample
`z`), Round 2 (queries to the input oracle `ĝ`) and Round 3 (the batching of the linear claims).
Rounds 2 and 3 can be skipped, and the last paragraph of Theorem 4.6 is about the two cases in
which they are. This file defines one protocol for each case:

* `P.beepSwitch encHat Q J` is the construction with its three first rounds;
* `P.beepBatch J` is the construction when `Ĉ = C^{≡k}` and the prover sends no new oracle, so
  that Round 2 is skipped;
* `P.beep` is the basic form of the construction (`Ĉ = C^{≡k}`, no new oracle and one linear
  constraint), in which Rounds 2 and 3 are skipped.

The three share the fold rounds: a `Claim`, its `step`, its `output` and the honest prover's
message of a fold (`honestMsg`) are defined once. The basic form comes first in the file,
because the formalization of December 16 was about it; the two other forms are at the end.

The numbers of theorems and definitions are those of the PDF compiled from `paper/main.typ` on
December 18, 2026 (branch `samples-once-list-free`, commit `c77ddc0`): Definition 2.9
(completeness), Definition 2.11 (knowledge state function with relaxation), Definition 2.12
(round-by-round knowledge soundness), Definition 4.1 (chain of zero evaders), Construction 4.3
(BEEP), Definition 4.5 (the relaxed relation), Theorem 4.6.

## Setting

* `F` is a finite field, `ι` is the finite set of positions of a word (`n = |ι|`), `κ` is the
  finite set that indexes a message of the code `C` (`ℓ = |κ|`), and `Z` is the finite nonempty
  set of DEEP sampling points.
* The linear code `C ⊂ F^n` is given by its injective linear encoding map
  `Enc_C : F^ℓ → F^n`, here `P.enc` (`P` collects the data that Section 4.1 fixes, see `Setup`).
* `k = 2^r` is the number of rows of a word of `C^{≡k}` (the input oracle in the two special
  cases, the new oracle `f` in Construction 4.3), and `r` is `P.r`. A *level* is a number
  `j ∈ {0, ..., r}`. The code of level `j` is `C_j = C^{≡ k/2^j}`, which has `2^(r-j)` rows.
* **Rows.** The rows of a word or of a message of level `j` are indexed by the bit strings of
  length `r - j`: `Row r j = Fin (r - j) → Bool`. The paper indexes the entries of a `k × ℓ`
  matrix by `{0,1}^(log k + log ℓ)` "so that the first bit in the index indicates the half of the
  matrix"; the row index is the part of length `log k` of this index. The rows whose first bit is
  `false` form the first half, and the others the second half.
* **Words.** A word of level `j` is a function `u : ι → Row r j → F`: `u x b` is the entry in the
  row `b` and the column `x`. The symbol at the position `x` is the column `u x`, an element of
  `F^(k/2^j)`. So the relative distance `Scalar.relDist` of two words counts the columns in which
  they differ, which is the distance of the interleaved code `C^{≡ k/2^j} ⊂ (F^(k/2^j))^n`.
* **Messages.** A message of level `j` (the paper's `k/2^j × ℓ` matrix) is a function
  `g : Row r j × κ → F`: `g (b, k)` is the entry in the row `b` and the column `k`. Linear
  constraint weights `v` have the same type, and `⟨g, v⟩` is the dot product `g ⬝ᵥ v`. The
  encoding map of `C_j` encodes each row with `Enc_C` (`P.encAt j`).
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
* **Instances.** An instance of the input relation of `P.beepSwitch` and of `P.beepBatch` is a
  tuple of `J` linear constraints, a function `inp : Fin J → F × (Row r 0 × κ → F)`: `inp i` is
  the pair `(μ̂_i, v̂_i)`. An instance of `P.beep` is one pair `(μ, v)`. An instance of the output
  relation is a list of pairs.
* **Interactive oracle reductions** (Section 2.4). The rounds are counted from `0`. In round `j`
  the prover sends a message of type `Msg j` and then the verifier sends a uniformly random
  element of the finite nonempty type `Chal j`. A transcript of the first `j` rounds is an
  element of `Transcript Msg Chal j`.

## Dictionary paper ↔ Lean

| paper (Sections 2.4 and 4.1 of `paper/main.typ`) | Lean |
|---|---|
| an IOR `Π = (P, V)` with `k` rounds | `I : IOR Inp Orc Wit Inp' Orc' Wit'`, with `I.rounds`, `I.prover`, `I.verifier`, `I.proverOut` |
| a transcript `(msg_1, vmsg_1, ..., msg_j, vmsg_j)` of `j` rounds | `tr : Transcript I.Msg I.Chal j` |
| Definition 2.9: `Π` is perfectly complete (from `R` to `R'`) | `I.Complete Rel Rel'` |
| Definition 2.11: a knowledge state function with relaxation `(R̃, R̃')` | `st : KState I W Rel Rel'` |
| `State(x, y, tr, w)` for `tr` where the prover is about to move | `st.atProver j inp orc tr w` |
| `State(x, y, tr, msg, w)` (the verifier is about to send its message) | `st.atVerifier j inp orc tr msg w` |
| Definition 2.12: an extractor `E` | `ext : I.Extractor W` |
| Definition 2.12: the condition on `State`, `E` and the errors `κ_1, ..., κ_k` | `I.RBRErrors st ext κ`, where `κ j` is the error of the round `j`, counted from `0` |
| Definition 2.12: round-by-round knowledge soundness with relaxation `(R̃, R̃')` and errors `κ_1, ..., κ_k` | `I.RBRKnowledgeSound W Rel Rel' κ`: some `st` and `ext` satisfy `I.RBRErrors st ext κ` |
| the relation `R_{C'}`; an instance `(J, (μ_i, v_i)_{i ∈ [J]})` | `rel C'`; a list of pairs `(μ_i, v_i)`, of length `J` |
| Definition 4.5: the relaxed relation `R_{C'}^δ` | `relRelaxed C' δ` |
| `R_{C^{≡k}}` and `R_{C^{≡k}}^δ`, for instances with one linear constraint | `P.relIn`, `P.relInRelaxed δ` |
| `R_{C'}` and `R_{C'}^δ`, for instances `(μ̂_i, v̂_i)_{i ∈ [Ĵ]}` with `Ĵ = J` linear constraints and a code `C'` with the encoding map `enc` | `relJ enc J`, `relJRelaxed enc J δ` |
| `R_Ĉ`, `R_Ĉ^δ̂`; `R_{C^{≡k}}`, `R_{C^{≡k}}^{δ_0}` (instances with `J` linear constraints) | `relJ encHat J`, `relJRelaxed encHat J δh`; `relJ (P.code 0).enc J`, `relJRelaxed (P.code 0).enc J (P.δAt δ s 0)` |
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
| Construction 4.3 when `Ĉ = C^{≡k}` and the prover sends no new oracle | `P.beepBatch J` |
| Construction 4.3 in its basic form | `P.beep` |
| the linear claims (e:codeswitch_lin_claims) of Round 2, for the queries `x_1, ..., x_Q` | `switchClaims encHat inp g x`, indexed by `Fin J ⊕ Fin Q` |
| Round 3: `(μ_0, v_0)`, the combination of the claims `cl` with `γ` | `batch cl γ` |
| the prover's message `(b_{j,1}, b_{j,2}, h_j)`; `h_j ∈ F^{<3}[X]` | `fm : P.FoldMsg j`; `hPoly fm.h`, for the three coefficients `fm.h` |
| `(z, μ_i, v_i, b_i, f_i)` and "the verifier's checks so far pass", after the challenge `α_i` | `c : P.Claim i`, with `c.z`, `c.μ`, `c.v`, `c.b`, `c.f`, `c.ok`; it is `P.claimSwitch encHat Q J inp g i tr`, `P.claimBatch J inp f i tr` or, in the basic form, `P.claim μ v f i tr` |
| one fold round: the two checks and the new `μ`, `v`, `b`, `f` | `c.step bprev fm α` |
| the output `(inp', oracle')` | `c.output`, for the claim `c` after `α_r` |
| the honest prover's `f_i` (a message, the paper's bold `f_i`) | `P.witAtSwitch Q J wit i tr`, `P.witAtBatch J wit i tr`, `P.witAt wit i tr` |
| `δ_j = δ + (r - j) s/n` | `P.δAt δ s j` |
| `N_j = max(2, 1 + δ_j n/(s + 1))` | `Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s` |
| `ε_j^DEEP`, first part; second part | `P.epsDeep δ s (fun _ => |F|) L ε t j`; `P.epsDeep δ s (fun j => εM j * |F|) L ε t j` |
| `κ_sample`; `κ_fold,i` (first part) | `P.errors η t p 0`; `P.errors η t p i`, for `η = ε^DEEP` |
| `κ_fold,i` of the second part | `P.errors η (fun j => t j + 2 * L (j - 1)) p i` |
| the errors of Construction 4.3: `κ_pin + κ_sample`, `κ_query`, `κ_batch`, `κ_fold,i` | `P.errorsSwitch (L 0) (ε 0) δh Q η t p` at `0`, `1`, `2` and `i + 2` |
| the errors without a new oracle: `κ_pin + κ_sample`, `κ_batch`, `κ_fold,i` | `P.errorsBatch (L 0) (ε 0) η t p` at `0`, `1` and `i + 1` |
| the errors of the basic form: `κ_sample`, `κ_fold,i` | `P.errors η t p` at `0` and `i` |
| the proof of Theorem 4.6: the constraint `ctt` of the fold to level `i + 1` (Definition 3.2 for `C_{i+1}`) | `P.cttOf i c fm` |
| the set `S_α` of the positions on which `Enc(w)` and `f_{i+1}` agree | `agreeSet (P.code (i + 1)) (foldW α c.f) w` |
| "the output `w'` solves the system (e:beep_system)" (without its second line) | `P.FoldExtracts δ s i c fm α w w'` |
| an extractor that is the identity before the folds and solves the system in every fold | `ext` with `P.IsExtractorSwitch encHat Q J δ s ext`, `P.IsExtractorBatch J δ s ext` or, in the basic form, `P.IsExtractor δ s ext` |

## Differences from the paper

1. **Rounds are counted from `0`, and the protocols are the modified ones of the paper's
   proof.** A round of an IOR starts with a message of the prover. The paper's proof modifies
   Construction 4.3 accordingly ("we modify `Π` so that the prover then sends an empty message
   `msg_1` at the beginning of that round, and so that it always sends its reply `b_0` to `z` as
   part of its message of the next round that takes place"), and these are the protocols here:
   * `P.beepSwitch`: round `0` is the paper's Round 1 (the prover sends `f`, the verifier sends
     `z`); round `1` is Round 2 (the prover sends `b_0`, the verifier sends the queries); round
     `2` is Round 3 (the prover's message is empty, the verifier sends `γ`); round `i + 3` is the
     paper's Round `i + 4`, the fold to level `i + 1`.
   * `P.beepBatch`: round `0` is Round 1 (the prover's message is empty, the verifier sends
     `z`); round `1` is Round 3 (the prover sends `b_0`, the verifier sends `γ`); round `i + 2`
     is the fold to level `i + 1`.
   * `P.beep`: round `0` is Round 1 (the prover's message is empty, the verifier sends `z`);
     round `i + 1` is the fold to level `i + 1`, and `b_0` is sent as part of the message of
     round `1`.
2. **The case `k = 1`.** With `r = 0` there is no round `1` in `P.beep` in which `b_0` could be
   sent, and `P.beep` is not the protocol of the paper (its output has `b_0 = 0`). The theorems
   on the completeness and on the soundness of `P.beep` assume `1 ≤ P.r`. The two other
   protocols have a round for `b_0` for every `r`, and the theorems about them do not assume
   `1 ≤ P.r`.
3. **The knowledge state function is two functions:** `atProver` on the transcripts of whole
   rounds, where the prover is about to move, and `atVerifier` on such a transcript followed by a
   message of the prover.
4. **Knowledge state witnesses are typed.** The witness of a transcript of `j` rounds has the
   type `W j`. The paper leaves the witness untyped and puts its type in the state ("`w ∈
   F^(ℓ_i)`" in the state of the proof of Theorem 4.6).
5. **The errors are numbers.** The paper writes `κ_j(x, y)`; the errors of Theorem 4.6 do not
   depend on the instance. In this folder the fold is to level `i` and the sums are over `j`
   (`κ_fold,i`, as in the definition `errors`); the paper of December 18, 2026 has the two
   letters exchanged (`κ_fold,j`, with sums over `i`).
6. **No query model and no running times.** The verifier is a function of the instance, of the
   oracle and of the whole transcript. That it only queries the oracles, that `oracle'` is
   "specified implicitly", and the sentence of Theorem 4.6 on the running time of the extractor
   are not formalized. The prover and the verifier are functions, and the only randomness is in
   the verifier's messages. See item 13 for what replaces the sentence on the extractor.
7. **The polynomial `h_j` is sent as its three coefficients** (`F^{<3}[X]`). The honest prover
   computes it as the inner product `⟨(1 - X) f_{j-1,1*} + X f_{j-1,2*},
   (1 - X) v_{j-1,1*} + X v_{j-1,2*}⟩`, the second expression of the paper. The first one, a
   sum over the Boolean cube of a product of multilinear extensions, is not formalized, and `ℓ`
   is any natural number (that expression needs a power of two).
8. **An instance of `R_{C'}` is a list** of pairs `(μ_i, v_i)`; the number `J` is its length.
   This is the output relation of the three protocols. For the input relations of
   `P.beepSwitch` and `P.beepBatch`, **the number `J` of linear constraints is a parameter** and
   an instance is a tuple of `J` pairs (`relJ`, `relJRelaxed`): the verifier's message `γ` of
   Round 3 is in `F^(Ĵ + Q)`, and the types of the verifier's messages of an IOR do not depend
   on the instance. The two relations are those of the paper for the list of the `J` pairs
   (`relJ_iff` and `relJRelaxed_iff` in `BEEP/IOR/Theorem.lean`; these two statements are for
   a code of Section 3, such as `C^{≡k}`, for which `rel` is defined, and for the code `Ĉ`,
   which is given by the map `encHat` alone, `relJ encHat J` and `relJRelaxed encHat J δ̂` are
   `R_Ĉ` and `R_Ĉ^δ̂` by their definitions). The paper asks for `Ĵ ≥ 1`
   and `Q ≥ 1`; here `J` and `Q` are any natural numbers.
9. **The output code is `C_r = C^{≡1}`,** whose words have one row (`Row r r` has one element).
   It is `C` up to this identification. The composition of two executions is not formalized
   (nor is Lemma 2.13): it would also need to read the list of the output as a tuple, and the
   output code as a code `Ĉ` with its symbols in `F`.
10. **Types.** `F`, `ι`, `κ`, `Z` and the types of an IOR are in Lean's lowest universe
    (`Type`). `P.m`, `P.φ` and `P.ψ` are given for every natural number `j`; only the levels
    `0, ..., r` matter.
11. **The verifier's messages** of an IOR are uniform in any finite nonempty type. Section 2.4
    takes them in `{0,1}^(r_j)`; Construction 4.3 samples them from `Z`, from `[n̂]^Q` and from
    powers of `F`.
12. **The relations of interleaved codes.** The paper defines `R_{C'}` and `R_{C'}^δ` for a code
    `C' ⊂ F^(n')` and uses them for `C' = C^{≡k}`. Here `rel` and `relRelaxed` take a code of
    Section 3 with any alphabet, and for `C^{≡k}` the distance of `relRelaxed` counts the columns
    in which two `k × n` matrices differ, as in the paper's proof.
13. **The extractor.** In Definition 2.12 the extractor is any function, and so it is in
    `IOR.RBRKnowledgeSound`. Then the definition says no more than its form without an extractor
    (`IOR.rbrKnowledgeSound_iff` in `BEEP/IOR/Theorem.lean`). Theorem 4.6 adds that the
    extractor is efficient, which is not formalized. In its place, `IsExtractor` describes the
    extractors that output a solution of the system (e:beep_system) of the paper's proof
    whenever there is one, and the theorems hold for every such extractor. `IsExtractor` differs
    from the paper's description in three points: the system has no second line
    (`(1 - α_i) w_{1*} + α_i w_{2*} = w`, which follows from the first line when `δ_0 < Δ(C)`);
    the sets `S' ⊆ S_α` have at least `|S_α| - s` elements (the paper takes exactly that many);
    and an extractor has no failure symbol `⊥`, so where the paper's extractor may fail its
    output is not constrained. `IsExtractorBatch` and `IsExtractorSwitch` say the same of the
    folds, and that the extractor is the identity in the rounds before the folds, as in the
    paper's proof.
14. **A chain of zero evaders carries no error bounds.** `P.φ j z` is any family of linear maps.
    That `ε_j` is an error bound of the zero evader of level `j` is a hypothesis of the theorems
    (`(P.code j).IsErrorBound (ε j)`), for the levels `1, ..., r` in the basic form and
    `0, ..., r` in the two other forms.
15. **The code `Ĉ` is any linear map** `encHat` from `F^(k ℓ)` to `F^(n̂)`. The paper takes a
    linear code of dimension `k ℓ`, that is, an injective encoding map; injectivity is not
    used. The symbols of `Ĉ` are in `F`, as in the paper (`Ĉ ⊂ F^(n̂)`), and the distance of
    `R_Ĉ^δ̂` counts positions of `ιh`; for the input code `C^{≡k}` of `P.beepBatch` and of
    `P.beep`, whose symbols are the columns in `F^k`, the distance counts columns. So
    `P.beepSwitch` with `Ĉ = C^{≡k}` takes `C^{≡k}` as a code with `k n` positions and its
    symbols in `F`: a query reads one entry of the `k × n` matrix `ĝ`, and `δ̂` is a fraction of
    the entries (the paper does not say which of the two it means in this case).
16. **The two special cases are protocols of their own.** `P.beepBatch J` is not defined as
    `P.beepSwitch` with `Q = 0`, and `P.beep` is not `P.beepBatch 1`: each is defined without
    the rounds that are skipped. So `P.beepBatch 1` has the round of `γ`, which the paper skips
    when `Ĵ + Q = 1`. That the prover "can opt to not send `f`" is the choice between
    `P.beepSwitch` and `P.beepBatch`.
17. **The encoding matrix `M_Ĉ` is read off the encoding map:** its row `x` is `encRow encHat x`,
    whose entry at `k` is entry `x` of the codeword of the `k`-th unit vector, so that
    `(M_Ĉ)_x · g` is entry `x` of `Enc_Ĉ(g)`.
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
The verifier returns `some (inp', oracle')`, or `none` when it rejects.

**Lists.** `List A` is the type of finite lists of elements of `A`: `[a]` is the list with the
one entry `a`, `a :: l` is the list `l` with `a` in front, `List.ofFn f` is the list
`[f 0, ..., f (m - 1)]` of the values of `f : Fin m → A`, and `c ∈ l` says that `c` is an entry
of `l`.

**Bits and indices.** `Bool` has the two elements `false` and `true`. `Fin m` is the type of the
natural numbers below `m`; an element `i` has the value `i.val` and a proof `i.isLt` that
`i.val < m`, and `⟨a, h⟩` is the element with the value `a`, where `h` proves `a < m`.

**Conditionals.** `if c then a else b` is `a` when the statement `c` holds and `b` otherwise;
`if h : c then a else b` also gives the name `h` to the proof of `c` (or of `¬ c`) in each branch.

**Statements as fields.** A structure may have a field of type `Prop`: `c.ok` is a statement (it
holds or not), not a proof.

**Instances.** `[Fintype X]` in the arguments of a structure or of a definition says that `X` is
a finite type; Lean finds such *instances* by itself. `instance` declares one, and
`attribute [instance]` tells Lean to use two fields of the structure `IOR` as instances.
`abbrev` is a definition that Lean unfolds automatically.

**Tuples and disjoint unions.** A tuple of `J` elements of `A` is a function `Fin J → A`.
`A ⊕ B` is the disjoint union of the types `A` and `B`: its elements are `Sum.inl a` for `a : A`
and `Sum.inr b` for `b : B`, and `Sum.elim f g` is the function on `A ⊕ B` that is `f` on the
first part and `g` on the second. So a function `Fin J ⊕ Fin Q → F` is a vector of `F^(J + Q)`.

**Other notation.** `Icc a b` is the finite set `{a, a + 1, ..., b}` of natural numbers (empty
when `b < a`). `Pi.single k 1` is the vector with the entry `1` at `k` and `0` elsewhere.
`{x | P x}` is the set of the `x` with the property `P`, and `{(a, b, c) | P}` is the set of the
triples `(a, b, c)` with the property `P`, which may mention `a`, `b` and `c`. In a structure,
`where` starts the list of its fields, and to define an element of a structure one writes
`where` followed by the values of the fields.

**Plan.** The first part has Section 2.4: `Transcript`, `IOR`, `IOR.honest`, `IOR.Complete`
(Definition 2.9), `KState` (Definition 2.11), and `IOR.Extractor`, `IOR.RBRErrors` and
`IOR.RBRKnowledgeSound` (Definition 2.12). The second part has the codes `C_j` of Section 4.1:
`Row`, `Row.cons`, the halves and the folds, `Setup` (the code `C`, the number `r` and a chain
of zero evaders, Definition 4.1), `encAt`, `code` and `LtMinDist`. The third part has the
relations: `rel`, `relRelaxed` (Definition 4.5), `relIn`, `relInRelaxed`, and the set
`agreeSet`. The fourth part is Construction 4.3: the messages (`FoldMsg`, `hPoly`, `Msg`,
`Chal`), what a transcript determines (`Claim`, `foldMsg`, `prevB`, `Claim.step`, `claim`), the
output (`evaderRow`, `Claim.output`), the verifier, the honest prover (`witAt`, `honestMsg`,
`prover`) and the IOR itself (`beep`). The fifth part has the parameters of Theorem 4.6:
`StateWit`, `δAt`, `epsDeep`, `errors`. The sixth part has the extractors of the paper's proof:
`cttOf`, `FoldExtracts`, `IsExtractor`. The last three parts have the two other forms of
Construction 4.3: the linear claims of Round 2 and their batching (`batch`, `encRow`,
`switchClaims`); the form without a new oracle (`MsgBatch`, `ChalBatch`, `claimBatch`,
`verifierBatch`, `witAtBatch`, `proverBatch`, `beepBatch`) and the construction itself
(`MsgSwitch`, `ChalSwitch`, `claimSwitch`, `verifierSwitch`, `witAtSwitch`, `proverSwitch`,
`beepSwitch`); and their parameters and extractors (`StateWitBatch`, `StateWitSwitch`,
`errorsBatch`, `errorsSwitch`, `IsExtractorBatch`, `IsExtractorSwitch`). The relations `relJ` and
`relJRelaxed` are in the third part.
-/

-- `open Finset` lets us write `univ`, `filter`, `card`, `Icc`, ... instead of `Finset.univ`, ...,
-- and `open Polynomial` lets us write `F[X]`, `X` and `C` for polynomials.
open Finset Polynomial

-- From here to the end of the file, definitions may use non-constructive ingredients (classical
-- logic, real numbers), so Lean does not try to compile them into executable code.
noncomputable section

-- All names defined below get the prefix `BEEP.IOR.` (e.g. `BEEP.IOR.Setup.beep`), so that they
-- cannot clash with names in Mathlib, in `BEEP/Scalar` or in `BEEP/Affine`.
namespace BEEP.IOR

-- The structure `IOR` below has the name of the last part of this prefix, so its full name is
-- `BEEP.IOR.IOR`, and the full name of `IOR.Complete` is `BEEP.IOR.IOR.Complete`. Mathlib warns
-- when a part of a name is repeated like this. Here the repetition is intended, and this line
-- switches the warning off from here to the end of the file. It has no effect on the
-- definitions.
set_option linter.dupNamespace false

-- Classical logic: every statement may be treated as decidable (true or false). Lean needs this
-- to form `U.filter P` and `if P then _ else _` when no algorithm deciding `P` is provided.
open Classical

/-! ## Section 2.4: interactive oracle reductions -/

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
  /-- the number `k` of rounds -/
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

section IORDefs

-- The six types of an IOR, for the definitions of this section.
variable {Inp Orc Wit Inp' Orc' Wit' : Type}

/-- The transcript of the first `j` rounds of the interaction of the honest prover, on
`(inp, oracle, wit)`, with the verifier's messages `c 0, c 1, ...`. -/
def IOR.honest (I : IOR Inp Orc Wit Inp' Orc' Wit') (inp : Inp) (orc : Orc) (wit : Wit)
    (c : (j : ℕ) → I.Chal j) : (j : ℕ) → Transcript I.Msg I.Chal j
  | 0 => PUnit.unit
  -- In round `j` the prover computes its message from the transcript so far, and the verifier
  -- sends `c j`.
  | j + 1 => (I.honest inp orc wit c j, I.prover j inp orc wit (I.honest inp orc wit c j), c j)

/-- **Perfect completeness (Definition 2.9).** For every `(inp, oracle, wit)` in the relation
`Rel` and for all the verifier's messages, the verifier outputs a pair `(inp', oracle')` which,
with the witness `wit'` that the prover outputs, is in the relation `Rel'`. The verifier's
messages are uniform in finite sets, so this says that the probability of Definition 2.9 is `1`. -/
def IOR.Complete (I : IOR Inp Orc Wit Inp' Orc' Wit') (Rel : Set (Inp × Orc × Wit))
    (Rel' : Set (Inp' × Orc' × Wit')) : Prop :=
  -- `c` gives a message of the verifier for every `j`; only those with `j < I.rounds` are used.
  ∀ inp orc wit, (inp, orc, wit) ∈ Rel → ∀ c : (j : ℕ) → I.Chal j,
    ∃ out : Inp' × Orc', I.verifier inp orc (I.honest inp orc wit c I.rounds) = some out ∧
      (out.1, out.2, I.proverOut inp orc wit (I.honest inp orc wit c I.rounds)) ∈ Rel'

/-- **A knowledge state function with relaxation `(Rel, Rel')` (Definition 2.11).** `W j` is the
type of the knowledge state witnesses of a transcript of `j` rounds. The function is given on the
transcripts of `j` whole rounds, where the prover is about to move (`atProver`), and on such a
transcript followed by a message of the prover (`atVerifier`). The three fields `empty`,
`prover_moves` and `full` are the three conditions of the definition. -/
structure KState (I : IOR Inp Orc Wit Inp' Orc' Wit') (W : ℕ → Type)
    (Rel : Set (Inp × Orc × W 0)) (Rel' : Set (Inp' × Orc' × W I.rounds)) where
  /-- the state on a transcript of `j` whole rounds -/
  atProver : (j : ℕ) → Inp → Orc → Transcript I.Msg I.Chal j → W j → Prop
  /-- the state on a transcript of `j` whole rounds and the prover's message of round `j` -/
  atVerifier : (j : ℕ) → Inp → Orc → Transcript I.Msg I.Chal j → I.Msg j → W j → Prop
  /-- Condition 1, the empty transcript: the state is `1` exactly when `(inp, oracle; w)` is in
  the relation `Rel` -/
  empty : ∀ inp orc w, atProver 0 inp orc PUnit.unit w ↔ (inp, orc, w) ∈ Rel
  /-- Condition 2, the prover moves: if the state is `0`, it is `0` after every message of the
  prover -/
  prover_moves : ∀ j, j < I.rounds → ∀ inp orc tr msg w,
    ¬ atProver j inp orc tr w → ¬ atVerifier j inp orc tr msg w
  /-- Condition 3, the full transcript: the state is `1` exactly when the verifier outputs a pair
  `(inp', oracle')` with `(inp', oracle'; w)` in the relation `Rel'` -/
  full : ∀ inp orc tr w, atProver I.rounds inp orc tr w ↔
    ∃ out : Inp' × Orc', I.verifier inp orc tr = some out ∧ (out.1, out.2, w) ∈ Rel'

/-- The extractors of an IOR (Definition 2.12). An extractor computes, from `(inp, oracle)`, a
transcript `tr` of `j` rounds, the prover's message `msg` and the verifier's message `c` of round
`j`, and a knowledge state witness of the transcript `(tr, msg, c)`, a knowledge state witness of
the transcript `tr`. It is any function: nothing here bounds its running time. -/
abbrev IOR.Extractor (I : IOR Inp Orc Wit Inp' Orc' Wit') (W : ℕ → Type) : Type :=
  (j : ℕ) → Inp → Orc → Transcript I.Msg I.Chal j → I.Msg j → I.Chal j → W (j + 1) → W j

/-- **The condition of Definition 2.12,** for a knowledge state function `st`, an extractor `ext`
and errors `κ`. For every `(inp, oracle)`, every round `j` and every transcript `(tr, msg)` in
which the verifier is about to send its message `c` of round `j`: the probability over `c` that
some witness `w` has state `1` after `c`, while the extracted witness
`ext(inp, oracle, tr, msg, c, w)` has state `0` before `c`, is at most `κ j`. The rounds are
counted from `0`, and `κ j` is the error of round `j`. -/
def IOR.RBRErrors (I : IOR Inp Orc Wit Inp' Orc' Wit') {W : ℕ → Type}
    {Rel : Set (Inp × Orc × W 0)} {Rel' : Set (Inp' × Orc' × W I.rounds)}
    (st : KState I W Rel Rel') (ext : I.Extractor W) (κ : ℕ → ℝ) : Prop :=
  ∀ j, j < I.rounds → ∀ (inp : Inp) (orc : Orc) (tr : Transcript I.Msg I.Chal j)
    (msg : I.Msg j),
    -- The probability over `c`: the number of the `c` in the event, divided by the number of
    -- all the verifier's messages of round `j`.
    ((univ.filter fun c : I.Chal j => ∃ w : W (j + 1),
        ¬ st.atVerifier j inp orc tr msg (ext j inp orc tr msg c w) ∧
          st.atProver (j + 1) inp orc (tr, msg, c) w).card : ℝ) /
      Fintype.card (I.Chal j) ≤ κ j

/-- **Round-by-round knowledge soundness with relaxation `(Rel, Rel')` and errors `κ`
(Definition 2.12):** there are a knowledge state function and an extractor that satisfy the
condition above. The definition does not bound the extractor, so it says no more than the
following (`rbrKnowledgeSound_iff` in `BEEP/IOR/Theorem.lean`): for some knowledge state
function, in every round the probability that some witness has state `1` after the verifier's
message, while no witness has state `1` before it, is at most the error of the round. -/
def IOR.RBRKnowledgeSound (I : IOR Inp Orc Wit Inp' Orc' Wit') (W : ℕ → Type)
    (Rel : Set (Inp × Orc × W 0)) (Rel' : Set (Inp' × Orc' × W I.rounds)) (κ : ℕ → ℝ) : Prop :=
  ∃ (st : KState I W Rel Rel') (ext : I.Extractor W), I.RBRErrors st ext κ

end IORDefs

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
-- explicit argument, written with a dot: `P.code j`, `P.beep`, ...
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
and `⟨w, v_i⟩ = μ_i` for every `i`. The forms of Construction 4.3 with Round 3 use it for
`C' = C^{≡k}` (`enc = (P.code 0).enc`) and for `C' = Ĉ` (`enc = encHat`). When `enc` is the
encoding map of a code of Section 3, such as `C^{≡k}`, it is `rel` for the list of the `J` pairs
(`relJ_iff` in `BEEP/IOR/Theorem.lean`). -/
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

/-- The set of the positions on which the word `u` agrees with the codeword of the message `w`.
For the fold `u = (1 - α) f_{1*} + α f_{2*}` of a word `f` it is the set `S_α` of the proof of
Theorem 4.6. -/
def agreeSet (C : Scalar.Setup F A K ι Z) (u : ι → A) (w : K → F) : Finset ι :=
  univ.filter fun x => u x = C.enc w x

end Relations

namespace Setup

-- From here on `F`, `κ`, `ι` and `Z` are finite, and `Z` is not empty.
variable [Fintype F] [Fintype κ] [Fintype ι] [Fintype Z] [Nonempty Z]

-- `P` is again the data of Section 4.1.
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

/-! ## Construction 4.3: the fold rounds, and the basic form

The definitions of the fold rounds (`FoldMsg`, `hPoly`, `Claim`, `Claim.step`, `evaderRow`,
`Claim.output`, `honestMsg`) are used by the three forms of the construction. The others
(`Msg`, `Chal`, `foldMsg`, `prevB`, `claim`, `verifier`, `witAt`, `prover`, `beep`) are the basic
form: the input code is `C^{≡k}`, the prover sends no new oracle, and the instance has one linear
constraint, so that Rounds 2 and 3 are skipped. -/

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

/-- What the instance, the oracle and the transcript determine after the challenge `α_i` (for
`i = 0`: after `z` in the basic form, and after `γ` in the two other forms): the sample `z`, the
value `μ_i`, the weights `v_i`, the vector `b_i`, the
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
  /-- the vector `b_i ∈ F^(m_i)` (in the basic form, for `i = 0`, the claim after `z` does not
  have `b_0` yet, see `claim` and `prevB`; in the two other forms the claim after `γ` has the
  reply `b_0` of the prover) -/
  b : Fin (P.m i) → F
  /-- the oracle `f_i`, a word of level `i` -/
  f : ι → Row P.r i → F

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

/-- **One fold round** (the paper's Round `j + 3` with `j = i + 1`): from the claim `c` after
`α_i`, the vector `b_i` of the link check, the prover's message `fm = (b_{i+1,1}, b_{i+1,2},
h_{i+1})` and the challenge `α = α_{i+1}`, the claim after `α_{i+1}`. -/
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

/-! ## Theorem 4.6: the parameters -/

/-- The types of the knowledge state witnesses, in the basic form: a message of level `0` for the
empty transcript,
and a message of level `i` for a transcript of the rounds `0, ..., i` (after `z`, for `i = 0`,
and after the challenge `α_i` otherwise). -/
def StateWit (P : Setup F κ ι Z) : ℕ → Type
  | 0 => Row P.r 0 × κ → F
  | i + 1 => Row P.r i × κ → F

-- None of these types is empty: each contains the zero message. Lean needs to know this to
-- apply `IOR.rbrKnowledgeSound_iff` (in `BEEP/IOR/Theorem.lean`) to `P.beep`.
instance instNonemptyStateWit (P : Setup F κ ι Z) : (j : ℕ) → Nonempty (P.StateWit j)
  | 0 => ⟨fun _ => 0⟩
  | _ + 1 => ⟨fun _ => 0⟩

/-- The proximity parameter `δ_j = δ + (r - j) · s/n` of level `j`. -/
def δAt (δ : ℝ) (s : ℕ) (j : ℕ) : ℝ := δ + ((P.r - j : ℕ) : ℝ) * s / Fintype.card ι

/-- The number `ε_j^DEEP = (M_j · L_j)³ · ε_j / (t_j (t_j - 1)(t_j - N_j))` of Theorem 4.6, where
`N_j = max(2, 1 + δ_j n/(s + 1))`. In the first part of the theorem `M_j = |F|`, and in the
second part `M_j = ε_MCA,j · |F|`. -/
def epsDeep (δ : ℝ) (s : ℕ) (M : ℕ → ℝ) (L : ℕ → ℕ) (ε : ℕ → ℝ) (t : ℕ → ℕ) (j : ℕ) : ℝ :=
  (M j * L j) ^ 3 * ε j /
    (t j * (t j - 1) * (t j - Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s))

/-- **The errors of Theorem 4.6 in the basic form,** by round (counted from `0`), for the numbers
`η_j` in the
place of `ε_j^DEEP`, the thresholds `T_j` and the parameters `p_j`. The error of round `0` is
`κ_sample = ∑_{j ∈ [r]} η_j / p_j^(j-1)`. The error of round `i + 1`, the fold to level `i + 1`,
is `κ_fold,i+1 = (T_{i+1} - 1)/|F| + ∑_{j=i+2}^r (⌈p_j |F|⌉ - 1)/|F|`. In the first part of the
theorem `T_j = t_j`, and in the second part `T_j = t_j + 2 L_{j-1}`. -/
def errors (η : ℕ → ℝ) (T : ℕ → ℕ) (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => ∑ j ∈ Icc 1 P.r, η j / p j ^ (j - 1)
  | i + 1 => ((T (i + 1) : ℝ) - 1) / Fintype.card F +
      ∑ j ∈ Icc (i + 2) P.r, ((⌈p j * Fintype.card F⌉₊ : ℝ) - 1) / Fintype.card F

/-! ## Theorem 4.6: the extractors

The paper's proof of Theorem 4.6 describes an extractor. In the fold to a level it computes the
set `S_α` of the positions on which the codeword of its input agrees with the folded oracle, it
goes through the subsets `S' ⊆ S_α` that miss `s` positions, and for each of them it solves a
system of linear equations (e:beep_system); it outputs the first solution that it finds. The
definitions below say what it means for an extractor of Construction 4.3 to solve that system,
without its second line (`FoldExtracts`, for the three forms, and `IsExtractor`, for the basic
form). The theorems `beep_rbr_of_isExtractor` and `beep_rbr_mca_of_isExtractor`
hold for every such extractor, and `foldM_eq_of_caUpTo` says that the second line of the system
follows from the others when `δ_0 < Δ(C)`. -/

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

/-! ## Construction 4.3 with Rounds 2 and 3: the linear claims and their batching

The definitions above are Construction 4.3 in its basic form: the input code is `C^{≡k}`, the
instance has one linear constraint, and Rounds 2 and 3 are skipped. The rest of the file has the
two other forms of the construction: the form without a new oracle (`beepBatch`: the input code
is `C^{≡k}`, the prover sends no new oracle, Round 2 is skipped, and Round 3 batches the linear
constraints of the instance), and the general form (`beepSwitch`). Both use the next three
definitions. -/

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

/-! ## Construction 4.3, the general form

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
of level `0`. The outputs are as in `beep`. -/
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

/-! ## Theorem 4.6 for the two other forms: the parameters and the extractors -/

/-- The types of the knowledge state witnesses, in the form without a new oracle: a message of
level `0` for the transcripts of at most two rounds (the empty one, after `z`, after `γ`), and a
message of level `i` for a transcript of the rounds `0, ..., i + 1` (after the challenge
`α_i`). -/
def StateWitBatch (P : Setup F κ ι Z) : ℕ → Type
  | 0 => Row P.r 0 × κ → F
  | 1 => Row P.r 0 × κ → F
  | i + 2 => Row P.r i × κ → F

-- None of these types is empty: each contains the zero message.
instance instNonemptyStateWitBatch (P : Setup F κ ι Z) : (j : ℕ) → Nonempty (P.StateWitBatch j)
  | 0 => ⟨fun _ => 0⟩
  | 1 => ⟨fun _ => 0⟩
  | _ + 2 => ⟨fun _ => 0⟩

/-- The types of the knowledge state witnesses, in the general form: a message of level `0` for
the transcripts of at most three rounds (the empty one, after `z`, after the queries, after
`γ`), and a message of level `i` for a transcript of the rounds `0, ..., i + 2` (after the
challenge `α_i`). -/
def StateWitSwitch (P : Setup F κ ι Z) : ℕ → Type
  | 0 => Row P.r 0 × κ → F
  | 1 => Row P.r 0 × κ → F
  | 2 => Row P.r 0 × κ → F
  | i + 3 => Row P.r i × κ → F

-- None of these types is empty: each contains the zero message.
instance instNonemptyStateWitSwitch (P : Setup F κ ι Z) :
    (j : ℕ) → Nonempty (P.StateWitSwitch j)
  | 0 => ⟨fun _ => 0⟩
  | 1 => ⟨fun _ => 0⟩
  | 2 => ⟨fun _ => 0⟩
  | _ + 3 => ⟨fun _ => 0⟩

/-- **The errors of Theorem 4.6 in the form without a new oracle,** by round (counted from `0`),
for the list size `L₀ = L_0`, the error bound `ε₀ = ε_0`, and `η`, `T`, `p` as in `errors`. The
error of round `0` is `κ_pin + κ_sample`, with `κ_pin = L_0² ε_0 / 2`; the error of round `1` is
`κ_batch = 1/|F|`; and the error of round `i + 2`, the fold to level `i + 1`, is
`κ_fold,i+1`. -/
def errorsBatch (L₀ : ℕ) (ε₀ : ℝ) (η : ℕ → ℝ) (T : ℕ → ℕ) (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => (L₀ : ℝ) ^ 2 * ε₀ / 2 + P.errors η T p 0
  | 1 => 1 / Fintype.card F
  | i + 2 => P.errors η T p (i + 1)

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

end BEEP.IOR
