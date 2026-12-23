-- [AI-drafted (claude-fable-5-2), 2026-12-16, at the author's request, which was to formalize
-- Theorem 4.6 of `paper/main.typ`: the proofs of the statements of `BEEP/Fold/Theorem.lean`. They
-- follow the proof of Theorem 4.6 in the paper as of December 16, 2026 (branch
-- `samples-once-list-free`, commit `4d9a040`), and they use Theorem 3.4 (`BEEP/Scalar`) for each
-- of the codes `C_1, ..., C_r`. The differences from the paper's proof are listed in the module
-- documentation. Please review.]
-- [AI-revised (claude-fable-5-2), 2026-12-18, at the author's request, which was to update the
-- formalization after the changes to the main results of Section 4: the proofs of the new
-- statements, for Construction 4.3 as an IOR from `R_Ĉ` to `R_C` (`beepSwitch_*`) and for its
-- case without a new oracle (`beepBatch_*`). New: the event `G` and the bound `κ_pin`, the
-- errors of Rounds 2 and 3, the knowledge state functions and the completeness of the two
-- protocols. Changed: `good_extr` and `fold_round_le` take the vector of the link check and the
-- condition before the round as arguments, so that the three protocols share them;
-- `stateAt_full` goes through `goodPin_last_iff`; the bounds on the events `E_j` are now the
-- lemmas `prob_EvE_le` and `prob_EvE_mca_le`; the union bounds of the part on probabilities are
-- stated for any index type. The proofs follow the paper of December 18, 2026 (branch
-- `samples-once-list-free`, commit `c77ddc0`). Please review.]
-- [AI-revised (claude-fable-5-2), 2026-12-22, after the author renamed this folder from
-- `BEEP/Fold` to `BEEP/IOR` (commit `452e687`): the namespace is now `BEEP.IOR` (it was
-- `BEEP.Fold`), the import and the comments below have the new names, and a line switches off
-- Mathlib's warning on the repeated `IOR` of `BEEP.IOR.IOR.rbrKnowledgeSound_iff_proof`. No
-- statement and no proof changed. The entries above keep the names of their day; please review]
-- [AI-revised (claude-fable-5-2), 2026-12-22, later in the evening, at the author's request,
-- which was to name the entries of a transcript wherever one is taken apart, as was done for
-- `claimSwitch`. In the files of definitions, seven definitions now take the transcript apart
-- with a pattern. In this file the state functions `stateBatch` and `stateSwitch` do the same,
-- and in `rbrBatch_core` (the round of `γ`) and `rbrSwitch_core` (the rounds of the queries
-- and of `γ`) the transcript is taken apart at the start of the case, so that the steps name
-- `z`, `f`, `b₀` and `x` in the place of `tr.2.2`, `tr.1.2.1` and the like. No statement
-- changed, and no other proof needed a change; please review]

-- A line starting with `--` is a comment, which Lean ignores. In this file each comment explains
-- the line, or the few lines, directly below it. The reading guide after the module documentation
-- explains the tactics that the guide of `BEEP/Scalar/Proof.lean` does not already explain.

-- Load the definitions of `BEEP/IOR/Defs.lean` and the theorems of Section 3
-- (`BEEP/Scalar/Theorem.lean`), and with them Mathlib, Lean's library of formalized mathematics.
import BEEP.IOR.Defs
import BEEP.Scalar.Theorem

/-!
# The BEEP IOR: the proof of Theorem 4.6

The proof of Theorem 4.6 of the BEEP paper (`paper/main.typ`, label `t:beep_soundness`; the
theorem is in Section 4.1 and its proof in Section 4.2): completeness and round-by-round
knowledge soundness of Construction 4.3, with the errors of the first and of the second part of
the theorem, for the construction (`P.beepSwitch`) and for the two special cases of the last
paragraph of the theorem (`P.beepBatch`: no new oracle; `P.beep`: the basic form). The objects of
the statements are defined in `BEEP/IOR/Defs.lean` and `BEEP/Scalar/Defs.lean`.

There is no need to read this file to know what is proved: for that, read `BEEP/IOR/Defs.lean`
and `BEEP/IOR/Theorem.lean`. This file is for following the proof. It declares definitions and
theorems only (no notation and no instance), so it cannot change how a statement of
`BEEP/IOR/Theorem.lean` is read.

## How the file is organized

1. **Rows.** A row of level `j` is a bit followed by a row of level `j + 1`, so a word or a
   message of level `j < r` is the pair of its halves: `Row.cons_head_tail`, `sum_rows`,
   `dot_halves` (`⟨g, v⟩ = ⟨g_{1*}, v_{1*}⟩ + ⟨g_{2*}, v_{2*}⟩`), `joinM` and `joinW` (the message
   and the word with given halves), `relDist_halves`.
2. **The fold round for a code of Section 3.** These statements are about any code of
   Section 3 (`Scalar.Setup`), with any alphabet. In the namespace `BEEP.Scalar`: two bounds on
   distances, and the pair of messages that an extractor defined with the axiom of choice
   outputs (`extractPair`, `extractPair_mem`). Then, for the set `S_α` (`agreeSet`, defined in
   `BEEP/IOR/Defs.lean`): the claim of the paper's proof that the system of the extractor has a
   solution (`caUpTo_of_not_deepMCABad`: if `α` is not DEEP-MCA-bad with respect to a constraint
   `ctt`, and `Enc(w)` is `δ`-close to the fold `u_α` and consistent with `ctt`, then some pair
   of the constrained code of `ctt` agrees with `(u₁, u₂)` on a subset of `S_α` that misses at
   most `s` positions), and that a solution is `(δ + s/n)`-close to `(u₁, u₂)`
   (`relDist_le_of_caUpTo`). The part ends with the two statements on the relations for
   instances with `J` linear constraints (`relJ_iff_proof`, `relJRelaxed_iff_proof`).
3. **The codes `C_j`.** Encoding commutes with taking halves and with folding (`halfW_enc`,
   `foldW_enc`), and the folds of Construction 4.3 are the folds of Section 3 for the weights
   `(1 - α, α)` (`foldW_eq`, `foldM_eq`).
4. **Probabilities.** `prob Q` is the probability of an event under the uniform distribution on
   a finite type; Markov's inequality in the form that the proof uses (`prob_markov_swap`) and
   union bounds (`prob_exists_le`, `prob_or_le`).
5. **The event `G` for a code of Section 3** (`prob_pin_le`): for a `(δ, L)`-list decodable code
   and a zero evader with error `ε`, the probability over `z` that two distinct messages whose
   codewords are `δ`-close to a word take the same value under `φ_z` is at most `L² ε / 2`. This
   is the bound (e:beep_pin).
6. **The events `E_j` and `D_{j,i}`** (`EvE`, `Dev`, `Bad`) **and `G`** (`Pin`), the bound
   (e:beep_markov) of the paper (`prob_Dev_le`), the bound `κ_sample` on the probability that
   some `D_{j,0}(z)` holds (`prob_Bad_zero_le`), the bound (e:beep_few) (`card_Bad_next_le`), the
   bound `κ_pin` (`prob_Pin_le`), and that there is no event `D_{j,r}` (`not_Bad_last`).
7. **The fold rounds, and the knowledge state function and the extractors of the basic form.**
   `extr` is the extractor of a fold round, defined with the axiom of choice. `Good` and
   `GoodPin` are the conditions in the parenthesis of (e:beep_state), in the basic form (where
   the claim after `z` has no vector `b_0`) and in the two other forms. `good_extr` is the claim
   "if `α_i ∉ B₁ ∪ B₂` and the state after `α_i` is `1`, then the state of the extracted witness
   is `1`", for every output that solves the system of the round (`FoldExtracts`);
   `fold_round_le` is the error of a fold round, for any condition before the round that the
   conclusions of `good_extr` imply, and `foldPin_round_le` is its case with `GoodPin` before and
   after the round. `output_iff` and `goodPin_last_iff` say that the conditions after the last
   challenge are Condition 3 of Definition 2.11. Then, for the basic form: `stateAt`, `extAt`,
   `stateAt_full`, `kstate`, and `rbr_core`, the condition of Definition 2.12 for any thresholds
   `T_j`, any bounds `η_j` on the probabilities of the events `E_j`, and every extractor that
   solves the system (`IsExtractor`); `isExtractor_extAt` says that `extAt` is one.
8. **Rounds 2 and 3: the batching of linear claims and the queries.** For any family of linear
   claims: a message that satisfies the claims satisfies their combination (`dot_batch`), and a
   message that does not satisfy one of them satisfies the combination with probability at most
   `1/|F|` over `γ` (`prob_batch_le`). For a code `Ĉ` given by a linear encoding map:
   `⟨g, row x of M_Ĉ⟩` is entry `x` of the codeword of `g` (`dot_encRow`), and two words at
   distance more than `δ̂` agree at `Q` uniform positions with probability at most `(1 - δ̂)^Q`
   (`prob_forall_mem`, `prob_query_le`).
9. **The rounds before the folds, and the two protocols with Round 3.** `sample_round_le`,
   `query_round_le` and `batch_round_le` are the errors `κ_pin + κ_sample`, `κ_query` and
   `κ_batch` of Rounds 1, 2 and 3, for a word `f`, a sample `z` and a vector `b_0`. Then, for
   `P.beepBatch`: the state function (`stateBatch`, `stateBatch_full`, `kstateBatch`), the
   extractor (`extAtBatch`, `isExtractorBatch_extAtBatch`) and the condition of Definition 2.12
   (`rbrBatch_core`); and the same for `P.beepSwitch` (`stateSwitch`, `stateSwitch_full`,
   `kstateSwitch`, `extAtSwitch`, `isExtractorSwitch_extAtSwitch`, `rbrSwitch_core`).
10. **Completeness.** For the basic form: `Honest`, `honest_step`, `honest_all`,
    `beep_complete_proof`. For the two other protocols: `HonestPin`, `honestPin_step`,
    `complete_of_honestPin`, and `honestBatch_all`, `beepBatch_complete_proof`,
    `honestSwitch_all`, `beepSwitch_complete_proof`.
11. **The two parts of the theorem.** `prob_EvE_le` is the bound (e:beep_Ej) on the events
    `E_j`, from the first part of Theorem 3.4 for the code `C_j`, and `prob_EvE_mca_le` is the
    same bound from its second part. `beep_rbr_of_isExtractor_proof` and
    `beep_rbr_mca_of_isExtractor_proof` are `rbr_core` with these bounds, and `beep_rbr_proof`
    and `beep_rbr_mca_proof` are these two for the extractor `extAt`. The second part needs that
    `C_j` has the minimum distance of `C` (`ltMinDist_code`) and that a list of
    `C_{j-1} = C_j^{≡2}` is a list of pairs of codewords of `C_j` (`listDecodable₂_code`).
    `foldM_eq_of_caUpTo_proof` is the second line of the system of the extractor, which follows
    from the first when `δ_0 < Δ(C)`. The part ends with the same theorems for `P.beepBatch`
    and for `P.beepSwitch`, from `rbrBatch_core` and `rbrSwitch_core`.
12. **Definition 2.12 with an extractor that is not bounded**
    (`IOR.rbrKnowledgeSound_iff_proof`), for any IOR.

The theorem `x` of `BEEP/IOR/Theorem.lean` is proved here under the name `x_proof`.

## Differences from the paper's proof

1. **The events are functions of the current oracle.** The paper's `D_{j,i}(z, α_1, ..., α_i)`
   depends on the challenges only through the oracle `f_i`, which they determine. Here
   `P.Dev δ s T p j gap i z g` is the event `D_{j,i}` for a word `g` of level `i` in the place
   of `f_i`, where `gap = j - 1 - i`.
2. **The bound (e:beep_markov).** The paper compares the probabilities `q_i` over
   `(z, α_1, ..., α_i)`. Here `Pr_z[D_{j,i}] ≤ η_j / p_j^(j-1-i)` is proved for every word of
   level `i`, by induction on `j - 1 - i`; one step is Markov's inequality, as a double count
   (`prob_markov_swap`).
3. **The system (e:beep_system) without its second line.** The paper's extractor outputs a
   solution of the system. Here the error of a fold round is proved for every extractor whose
   output, when the system has a solution, satisfies its first, third and fourth line: the two
   halves of the output are a pair of the constrained code of `ctt` that agrees with the halves
   of `f_{i-1}` on a subset of `S_α` that misses at most `s` positions (`FoldExtracts`). The
   second line, `(1 - α_i) w₁ + α_i w₂ = w`, is not imposed, and the proof does not need it. The
   paper uses the hypothesis `δ_0 < Δ(C)` only to show that a pair with the other three lines
   also satisfies the second one (here `foldM_eq_of_caUpTo_proof`). So **the first part of the
   theorem is proved without the hypothesis `δ_0 < Δ(C)`**. The second part uses it, through the
   second part of Theorem 3.4. The extractor `extAt` chooses such a pair with the axiom of
   choice when there is one, and outputs `(0, 0)` otherwise.
4. **The state on a full transcript** is given by the formula (e:beep_state) of the other
   transcripts, and `stateAt_full` proves that this is Condition 3 of Definition 2.11 (the paper
   remarks that the two agree).
5. **The thresholds are parameters.** `rbr_core` is stated for any thresholds `T_j ≥ 1` of the
   events `E_j` and any bounds `η_j` on their probabilities, so that the two parts of the theorem
   are two uses of it. It needs `p_j > 0` (the paper takes `p_j ∈ [1/|F|, 1]`), and `p_1` does
   not appear in it. The same holds for `rbrBatch_core` and `rbrSwitch_core`.
6. **The paper's proof is one proof for the three cases; here each protocol has its state
   function.** The three state functions are those of the paper: (e:beep_state_sample) after
   `z`, (e:beep_state_query) after the queries, (e:codeswitch_state) after `γ`, and
   (e:beep_state) after the folds. The fold rounds are proved once (`fold_round_le`): the basic
   form uses it with the condition `Good` before the round, in which `φ^(0)_z(w) = b_0` is not
   asked after `z`, and the two other protocols with `GoodPin` (`foldPin_round_le`).
7. **The event `G` and the unique close message.** The paper says "at most one message `w̃` is
   close to `f` and satisfies `φ^(0)_z(w̃) = b_0`". Here `batch_round_le` and `query_round_le`
   argue by cases on whether a message that is close to `f`, has the value `b_0` and can change
   the state exists; if one does, every message of the event is equal to it because `G(z)` does
   not hold.
8. **The errors of Rounds 2 and 3 are proved with `≤`.** The paper says that the claims of the
   queries hold "with probability less than `(1 - δ̂)^Q`"; `prob_query_le` proves at most
   `(1 - δ̂)^Q`, which is what the theorem needs (and the strict inequality fails for `Q = 0`).
   For `δ̂ ≤ 1` the bound holds also when no message can change the state (`(1 - δ̂)^Q ≥ 0`);
   this is the only use of `δ̂ ≤ 1`.

## Dictionary paper ↔ Lean, for the objects of the proof

The dictionary of `BEEP/IOR/Defs.lean` has the objects of the statements.

| paper (the proof of Theorem 4.6) | Lean |
|---|---|
| the event `E_j(z, α_1, ..., α_{j-1})`: `|A^(j)_z| ≥ t_j` | `P.EvE δ s T (j - 1) z g`, for `g = f_{j-1}` and `T j = t_j` |
| the event `D_{j,i}(z, α_1, ..., α_i)` (the paper writes `D_{i,j}`, with the two letters exchanged) | `P.Dev δ s T p j (j - 1 - i) i z g`, for `g = f_i` |
| the event `G(z)`, for the word `f` | `P.Pin (P.δAt δ s 0) z f` |
| "`D_{j,i}` holds for some `j ∈ {i+1, ..., r}`" | `P.Bad δ s T p i z g`, for `g = f_i` |
| the conditions in the parenthesis of (e:beep_state) | `P.GoodPin δ s i c w`, for the claim `c` after `α_i`; in the basic form `P.Good δ s i c w` |
| the conditions in the parenthesis of (e:codeswitch_state) | `P.GoodPin δ s 0 c w`, for the claim `c` after `γ` |
| the knowledge state function | `P.stateSwitch encHat Q J δ s δh T p` and `P.kstateSwitch δ s T p encHat Q J δh`; `P.stateBatch J δ s T p` and `P.kstateBatch δ s T p J`; in the basic form `P.stateAt δ s T p` and `P.kstate δ s T p hr` |
| the vector `d` of the differences of the linear claims, and `⟨w̃, v_0⟩ - μ_0 = γ · d` | `dot_batch_sub` |
| the constraint `ctt = (z, v_{i,1*}, v_{i,2*}, b_{i+1,1}, b_{i+1,2}, h_{i+1})` of the fold to level `i + 1` | `P.cttOf i c fm` (in `BEEP/IOR/Defs.lean`) |
| the set `S_α` of the fold to level `i + 1` | `agreeSet (P.code (i + 1)) (foldW α c.f) w` (in `BEEP/IOR/Defs.lean`) |
| "the system has a solution for some `S'`" | `(P.code (i + 1)).CAUpTo (halfW false c.f) (halfW true c.f) ((P.code (i + 1)).constrainedCode (P.cttOf i c fm)) s S_α` |
| an extractor that solves the system | `ext` with `P.IsExtractorSwitch encHat Q J δ s ext`, `P.IsExtractorBatch J δ s ext` or `P.IsExtractor δ s ext` |
| the extractor defined with the axiom of choice; its output in a fold round | `P.extAtSwitch encHat Q J s`, `P.extAtBatch J s`, `P.extAt s`; `P.extr s i c fm α w` |
| the sets `B₁`, `B₂` | `B₁`, `B₂` in the proof of `fold_round_le` |
| the thresholds `t_j` (first part) and `t_j + 2 L_{j-1}` (second part) | `T j` |
| the bound `ε_j^DEEP` on `Pr_z[E_j]` | `η j` |
| what holds for the honest prover after `α_i` | `P.HonestPin i c w`; in the basic form `P.Honest i c w` |
-/

/-!
## Reading guide for newcomers to Lean: what is new in this file

The reading guide of `BEEP/Scalar/Proof.lean` explains how to read a proof and the tactics
`intro`, `rintro`, `exact`, `apply`, `refine`, `have`, `set`, `unfold`, `show`, `constructor`,
`obtain`, `subst`, `rcases`, `by_contra`, `rw`, `simp only`, `calc`, `omega`, `linarith`,
`positivity`, `ring`, `abel`, `push_cast`, `exact_mod_cast` and `gcongr`. This file also uses the
following.

* `funext x`: to prove that two functions are equal, prove that their values at an arbitrary `x`
  are equal;
* `by_cases h : P`: argue by cases, first with `h : P` and then with `h : ¬ P`;
* `induction n with` and `cases n with`: a proof by induction on the natural number `n`, or by
  cases (`n = 0` or `n = i + 1`). The branch `| zero => ...` is the case `0`, and
  `| succ i ih => ...` is the case `i + 1`, with the induction hypothesis `ih`;
* `rintro ⟨w, h, h₁ | h₂⟩`: like `intro`, and it also splits pairs (`⟨ , ⟩`) and argues by cases
  on an "or" (`|`). A `-` in such a pattern (also in `obtain`) discards that component;
* `dite_eq_left h`: an `if` whose condition `h` holds is equal to its first branch;
* `Classical.epsilon Q`: an element with the property `Q`, if there is one (the axiom of
  choice), and `Classical.epsilon_spec` says that it has the property;
* `rwa [e] at h`: `rw [e] at h` and then `exact h`;
* `simp [e₁, ...]`: simplify with the listed facts and with Mathlib's standard simplification
  lemmas, until the goal is closed or no lemma applies; `simpa [e₁, ...] using h`: simplify the
  goal and `h` in the same way, and close the goal with `h`;
* `conv_rhs => rw [e]`: rewrite with `e` in the right-hand side of the goal only;
* `congr`: to prove `f a = f b`, prove `a = b` (it also closes the goals that say that two ways
  of deciding the same statement give the same result);
* `absurd h h'`: from `h : P` and `h' : ¬ P`, anything follows;
* `le_trans h h'`, `lt_of_lt_of_le h h'`, `lt_of_le_of_lt h h'`: chain two inequalities;
* `fun x hx => ...` and `fun ⟨a, b⟩ => ...`: a proof of "for all `x`, if `hx` then ..." written as
  a function.

**The two options.** `set_option linter.unusedSectionVars false`, at the top of the file,
switches off a warning. So does `set_option linter.dupNamespace false in`, before the last
theorem: its full name, `BEEP.IOR.IOR.rbrKnowledgeSound_iff_proof`, has `IOR` twice (the
namespace of this folder, and the structure `IOR`). They have no effect on the mathematics.

**Plan.** The parts of the file are those of the list "How the file is organized" above, in that
order: the rows; the fold round for a code of Section 3; the codes `C_j`; probabilities; the
event `G` for a code of Section 3; the events; the polynomial `h_j` and a few facts on the
numbers `δ_j`; the fold rounds, and the state function, the extractors and the condition of
Definition 2.12 for general thresholds in the basic form; Rounds 2 and 3; the rounds before the
folds and the two protocols with Round 3; completeness; the two parts of Theorem 4.6; and the
statement on Definition 2.12.
-/

-- `open Finset` lets us write `univ`, `filter`, `card`, `mem_filter`, ... instead of
-- `Finset.univ`, ..., and `open Polynomial` does the same for polynomials.
open Finset Polynomial

-- Switch off a warning (a "linter") that complains when a theorem does not use every `variable`
-- of its section. It has no effect on the mathematics.
set_option linter.unusedSectionVars false

-- Definitions may use non-constructive ingredients, so Lean does not compile them into code.
noncomputable section

-- All names defined below get the prefix `BEEP.IOR.`, as in `BEEP/IOR/Defs.lean`.
namespace BEEP.IOR

-- Classical logic: every statement may be treated as decidable (true or false).
open Classical

/-! ### Rows: the first bit, the other bits, and the two halves -/

section Rows

-- `r` is the number of folds and `j` is a level, for the statements of this section.
variable {r j : ℕ}

/-- The first bit of a row (`false` for the row of length `0`). -/
def Row.head (b : Row r j) : Bool := if h : 0 < r - j then b ⟨0, h⟩ else false

/-- A row without its first bit. -/
def Row.tail (b : Row r j) : Row r (j + 1) :=
  -- Bit `i` of the tail is bit `i + 1` of `b` (the last part proves that `i + 1` is an index of
  -- `b`).
  fun i => b ⟨i.val + 1, by have := i.isLt; omega⟩

/-- A row is its first bit followed by its other bits. -/
theorem Row.cons_head_tail (b : Row r j) : Row.cons b.head b.tail = b := by
  -- Compare the two rows bit by bit, and argue by cases: `i` is the first bit, or another one.
  funext i
  by_cases hi : i.val = 0
  · -- The first bit: it is `b.head`, and the row is not empty since it has the bit `i`.
    have h0 : 0 < r - j := by have := i.isLt; omega
    -- `Fin.ext`: two elements of `Fin m` with the same value are equal.
    have hi' : i = ⟨0, h0⟩ := Fin.ext hi
    -- Unfold the definitions and simplify with these facts.
    simp [Row.cons, Row.head, h0, hi']
  · -- Another bit: bit `i - 1` of the tail is bit `(i - 1) + 1 = i` of `b`.
    have hi' : (⟨i.val - 1 + 1, by have := i.isLt; omega⟩ : Fin (r - j)) = i :=
      Fin.ext (by simp only; omega)
    simp [Row.cons, Row.tail, hi, hi']

/-- The other bits of the row `(c, b)` are those of `b`. -/
theorem Row.tail_cons (c : Bool) (b : Row r (j + 1)) : (Row.cons c b : Row r j).tail = b := by
  -- Bit by bit: bit `i` of the tail is bit `i + 1` of `(c, b)`, which is bit `i` of `b`.
  funext i
  simp [Row.tail, Row.cons]

/-- The first bit of the row `(c, b)` is `c`, when level `j` is not the last one. -/
theorem Row.head_cons (h : j < r) (c : Bool) (b : Row r (j + 1)) :
    (Row.cons c b : Row r j).head = c := by
  -- A row of level `j < r` has at least one bit, and bit `0` of `(c, b)` is `c`.
  have h0 : 0 < r - j := by omega
  simp [Row.head, Row.cons, h0]

/-- The rows of level `j < r` are the pairs of a bit and a row of level `j + 1`; here with the
second index `κ` of a message carried along. -/
def Row.splitEquiv (h : j < r) (κ : Type) : Bool × (Row r (j + 1) × κ) ≃ Row r j × κ where
  -- From a bit `c` and an entry `(b, k)` of level `j + 1` to the entry `((c, b), k)` of level `j`,
  toFun x := (Row.cons x.1 x.2.1, x.2.2)
  -- and back: the first bit of the row, and the entry with the other bits.
  invFun p := (p.1.head, (p.1.tail, p.2))
  -- The two maps are inverse to each other, by the three theorems above.
  left_inv x := by simp [Row.head_cons h, Row.tail_cons]
  right_inv p := by simp [Row.cons_head_tail]

/-- A sum over the entries of a message of level `j < r` is the sum over its two halves. -/
theorem sum_rows {κ M : Type} [Fintype κ] [AddCommMonoid M] (h : j < r) (G : Row r j × κ → M) :
    ∑ p : Row r j × κ, G p =
      ∑ p : Row r (j + 1) × κ, (G (Row.cons false p.1, p.2) + G (Row.cons true p.1, p.2)) := by
  -- Reindex by the pairs (bit, entry of level `j + 1`) (`Equiv.sum_comp`), write the sum over
  -- the pairs as a double sum (`Fintype.sum_prod_type`) and the sum over the bit as a sum of two
  -- terms (`Fintype.sum_bool`), put the term of `false` first, and merge the two sums.
  rw [← (Row.splitEquiv h κ).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, add_comm,
    ← Finset.sum_add_distrib]
  -- The two sides are now the same by definition.
  rfl

/-- A word of `C_j` has `2^(r-j)` rows. -/
theorem card_row_proof (r j : ℕ) : Fintype.card (Row r j) = 2 ^ (r - j) := by
  -- There are `2^m` functions from a set with `m` elements to the two bits.
  simp

-- `F` is a field, `κ` indexes the messages of `C` and `ι` is the set of positions.
variable {F κ ι : Type} [Field F]

/-- `⟨g, v⟩ = ⟨g_{1*}, v_{1*}⟩ + ⟨g_{2*}, v_{2*}⟩` for a message and weights of level `j < r`. -/
theorem dot_halves [Fintype κ] (h : j < r) (g v : Row r j × κ → F) :
    g ⬝ᵥ v = halfM false g ⬝ᵥ halfM false v + halfM true g ⬝ᵥ halfM true v := by
  -- The dot product is the sum of the products of the entries. Split it into the two halves
  -- (`sum_rows`) and into two sums (`Finset.sum_add_distrib`).
  unfold dotProduct
  rw [sum_rows h, Finset.sum_add_distrib]
  rfl

/-- The message of level `j` whose halves are `g₁` and `g₂`. -/
def joinM (g₁ g₂ : Row r (j + 1) × κ → F) : Row r j × κ → F :=
  -- The entry in a row with the first bit `true` is taken from `g₂`, and otherwise from `g₁`.
  fun p => if p.1.head then g₂ (p.1.tail, p.2) else g₁ (p.1.tail, p.2)

/-- The first half of the message with halves `g₁, g₂` is `g₁`. -/
theorem halfM_false_joinM (h : j < r) (g₁ g₂ : Row r (j + 1) × κ → F) :
    halfM false (joinM g₁ g₂ : Row r j × κ → F) = g₁ := by
  -- Entry by entry: the row `(false, b)` has the first bit `false` and the other bits `b`.
  funext p
  simp [halfM, joinM, Row.head_cons h, Row.tail_cons]

/-- The second half of the message with halves `g₁, g₂` is `g₂`. -/
theorem halfM_true_joinM (h : j < r) (g₁ g₂ : Row r (j + 1) × κ → F) :
    halfM true (joinM g₁ g₂ : Row r j × κ → F) = g₂ := by
  -- Entry by entry: the row `(true, b)` has the first bit `true` and the other bits `b`.
  funext p
  simp [halfM, joinM, Row.head_cons h, Row.tail_cons]

/-- The word of level `j` whose halves are `u₁` and `u₂`. -/
def joinW (u₁ u₂ : ι → Row r (j + 1) → F) : ι → Row r j → F :=
  -- As for messages, in each column `x`.
  fun x b => if b.head then u₂ x b.tail else u₁ x b.tail

/-- The first half of the word with halves `u₁, u₂` is `u₁`. -/
theorem halfW_false_joinW (h : j < r) (u₁ u₂ : ι → Row r (j + 1) → F) :
    halfW false (joinW u₁ u₂ : ι → Row r j → F) = u₁ := by
  -- Entry by entry, as for messages.
  funext x b
  simp [halfW, joinW, Row.head_cons h, Row.tail_cons]

/-- The second half of the word with halves `u₁, u₂` is `u₂`. -/
theorem halfW_true_joinW (h : j < r) (u₁ u₂ : ι → Row r (j + 1) → F) :
    halfW true (joinW u₁ u₂ : ι → Row r j → F) = u₂ := by
  -- Entry by entry, as for messages.
  funext x b
  simp [halfW, joinW, Row.head_cons h, Row.tail_cons]

/-- Two symbols of level `j` are equal exactly when their two halves are. -/
theorem symbol_eq_iff (a a' : Row r j → F) :
    a = a' ↔ ((fun b => a (Row.cons false b)), fun b => a (Row.cons true b)) =
      ((fun b => a' (Row.cons false b)), fun b => a' (Row.cons true b)) := by
  constructor
  · -- Equal symbols have equal halves.
    intro h
    rw [h]
  · -- Conversely, let the two halves be equal (`h0` and `h1`), and let `b` be a row.
    intro h
    obtain ⟨h0, h1⟩ := Prod.mk.inj h
    funext b
    -- `b` is its first bit followed by its other bits. Argue by cases on the first bit.
    have hb := Row.cons_head_tail b
    cases hc : b.head
    · -- The first bit is `false`: use the equality of the first halves at the other bits.
      rw [← hb, hc]
      exact congrFun h0 b.tail
    · -- The first bit is `true`: use the equality of the second halves.
      rw [← hb, hc]
      exact congrFun h1 b.tail

/-- The distance of two words of level `j` is the distance of the pairs of their halves, as words
with symbols in the pairs. -/
theorem relDist_halves [Fintype ι] (u u' : ι → Row r j → F) :
    Scalar.relDist u u' = Scalar.relDist (fun x => (halfW false u x, halfW true u x))
      (fun x => (halfW false u' x, halfW true u' x)) := by
  -- The relative distance is the number of positions where the words differ, over `n`.
  unfold Scalar.relDist
  -- The two words differ at the same positions as the pairs of their halves (`symbol_eq_iff`),
  have h : ∀ x, (u x ≠ u' x) ↔
      (halfW false u x, halfW true u x) ≠ (halfW false u' x, halfW true u' x) := fun x =>
    not_congr (symbol_eq_iff (u x) (u' x))
  -- so the two sets of positions are the same.
  simp only [h]

end Rows

end BEEP.IOR

/-! ### The fold round for a code of Section 3

The statements of this part are about a code `R` of Section 3 (`Scalar.Setup`) with any alphabet,
and they are in the namespace `BEEP.Scalar`. They are stated at this generality because the sets
of positions of Section 3 are formed with classical logic, and Lean identifies them most easily
when the alphabet and the index sets are variables. The other parts use them for `R = P.code j`.
-/

namespace BEEP.Scalar

-- Classical logic, as in `BEEP/Scalar/Defs.lean`.
open Classical

-- The setting of Section 3: a finite field `F`, the positions `ι`, the alphabet `A` (a vector
-- space over `F`), the index set `κ` of the messages and the set `Z` of DEEP sampling points.
variable {F : Type*} [Field F] [Fintype F]
variable {ι : Type*} [Fintype ι]
variable {A : Type*} [AddCommGroup A] [Module F A]
variable {κ : Type*} [Fintype κ]
variable {Z : Type*} [Fintype Z]

/-- Two words that agree on a set `S'` with `|S'| + s ≥ (1 - δ) n` are at relative distance at
most `δ + s/n`. -/
theorem relDist_le_of_agree {B : Type*} {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) (w w' : ι → B)
    (S' : Finset ι) (hS' : (1 - δ) * Fintype.card ι ≤ (S'.card : ℝ) + s)
    (hag : ∀ i ∈ S', w i = w' i) : relDist w w' ≤ δ + s / Fintype.card ι := by
  unfold relDist
  -- The positions where the words differ are outside `S'`: a position `i` of `S'` where they
  -- differ would contradict the agreement on `S'`.
  have hsub : (univ.filter fun i => w i ≠ w' i) ⊆ S'ᶜ := by
    intro i hi
    rw [mem_compl]
    intro hiS
    exact (mem_filter.mp hi).2 (hag i hiS)
  -- So there are at most `n - |S'|` of them.
  have hc : ((univ.filter fun i => w i ≠ w' i).card : ℝ) ≤ Fintype.card ι - S'.card := by
    -- A subset has at most as many elements, and the complement of `S'` has `n - |S'|`.
    have h1 := card_le_card hsub
    rw [card_compl] at h1
    -- Move the inequality to `ℝ`; the subtraction is the same there because `|S'| ≤ n`.
    have h2 : S'.card ≤ Fintype.card ι := card_le_univ S'
    have h3 : ((univ.filter fun i => w i ≠ w' i).card : ℝ) ≤
        ((Fintype.card ι - S'.card : ℕ) : ℝ) := by exact_mod_cast h1
    rwa [Nat.cast_sub h2] at h3
  -- Argue by cases: there are no positions, or `n > 0`.
  by_cases hn : Fintype.card ι = 0
  · -- With no positions, the distance is `0 ≤ δ + s/0` (Lean's `x/0` is `0`).
    simp [hn, hδ]
  · -- Otherwise multiply by `n > 0`: it remains to see `n - |S'| ≤ δ n + s`.
    have hnpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Nat.pos_of_ne_zero hn
    rw [div_le_iff₀ hnpos, add_mul, div_mul_cancel₀ _ hnpos.ne']
    -- This follows from `(1 - δ) n ≤ |S'| + s`.
    linarith

/-- If a second pair of words differs wherever a first pair differs, then the first pair is at
most as far apart as the second. -/
theorem relDist_le_relDist {B B' : Type*} (w w' : ι → B) (u u' : ι → B')
    (h : ∀ i, w i ≠ w' i → u i ≠ u' i) : relDist w w' ≤ relDist u u' := by
  unfold relDist
  -- The denominators are the same, and the set of positions of the first pair is contained in
  -- the one of the second pair.
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun x hx => ?_))
    (Nat.cast_nonneg _)
  -- A position `x` where the first pair differs is one where the second pair differs.
  rw [mem_filter] at hx ⊢
  exact ⟨mem_univ x, h x hx.2⟩

/-- The relative distance is symmetric. -/
theorem relDist_comm {B : Type*} (w w' : ι → B) : relDist w w' = relDist w' w := by
  unfold relDist
  -- The two words differ at the same positions, whichever of them is written first.
  simp only [ne_comm]

namespace Setup

-- `R` is a code in the setting of Section 3.
variable (R : Setup F A κ ι Z)

/-- **From lists of a code to lists of pairs of another code.** Let `J` be an injective map from
the pairs of messages of `R'` to the messages of `R`, and `W` a map from the pairs of words of
`R'` to the words of `R`, such that the distance from `Enc_R(J(c₁, c₂))` to `W(w₁, w₂)` is the
distance from the pair `(Enc_{R'}(c₁), Enc_{R'}(c₂))` to the pair `(w₁, w₂)`. Then a list-decoding
bound for `R` bounds the lists of pairs of codewords of `R'`. -/
theorem listDecodable₂_of_listDecodable {A' : Type*} [AddCommGroup A'] [Module F A']
    {κ' : Type*} [Fintype κ'] (R' : Setup F A' κ' ι Z)
    (J : (κ' → F) × (κ' → F) → (κ → F)) (hJ : Function.Injective J)
    (W : (ι → A') → (ι → A') → (ι → A))
    (hd : ∀ c w₁ w₂, relDist (R.enc (J c)) (W w₁ w₂) =
      relDist (fun i => (R'.enc c.1 i, R'.enc c.2 i)) (fun i => (w₁ i, w₂ i)))
    {δ : ℝ} {L : ℕ} (h : R.ListDecodable δ L) : R'.ListDecodable₂ δ L := by
  -- Let `(w₁, w₂)` be a pair of words of `R'`.
  intro w₁ w₂
  -- `J` maps the list of the pair `(w₁, w₂)` into the list of `W(w₁, w₂)`, injectively
  -- (`card_le_card_of_injOn`), and the latter has at most `L` elements.
  refine le_trans (card_le_card_of_injOn J ?_ hJ.injOn) (h (W w₁ w₂))
  -- A pair `c` of the first list is mapped into the second list: the two distances are equal.
  intro c hc
  rw [mem_coe, mem_filter] at hc ⊢
  refine ⟨mem_univ _, ?_⟩
  rw [hd]
  exact hc.2

/-- **The extractor of a fold round** (the proof of Theorem 4.6), for a set `S` of positions. If
`u₁, u₂` have correlated agreement with the constrained code of `ctt` over `S` up to `s`
positions, the output is a pair of that code that agrees with `(u₁, u₂)` on a subset of `S` that
misses at most `s` positions; otherwise it is `(0, 0)`. -/
def extractPair (u₁ u₂ : ι → A) (s : ℕ) (ctt : R.Constraint) (S : Finset ι) :
    (κ → F) × (κ → F) :=
  -- `h` says that there are a set `S' ⊆ S` with `|S| ≤ |S'| + s` and a pair `(c₁, c₂)` of the
  -- constrained code that agrees with `(u₁, u₂)` on `S'`. `h.choose` is such a set, and the two
  -- entries below are such a pair `c₁`, `c₂` for it (the axiom of choice).
  if h : R.CAUpTo u₁ u₂ (R.constrainedCode ctt) s S then
    (h.choose_spec.2.2.choose, h.choose_spec.2.2.choose_spec.choose)
  else (0, 0)

/-- The pair that `extractPair` outputs is as its description says: if `u₁, u₂` have correlated
agreement with the constrained code of `ctt` over `S` up to `s` positions, then the pair is in
that code, and it agrees with `(u₁, u₂)` on a subset of `S` that misses at most `s` positions. -/
theorem extractPair_mem (u₁ u₂ : ι → A) (s : ℕ) (ctt : R.Constraint) (S : Finset ι)
    (h : R.CAUpTo u₁ u₂ (R.constrainedCode ctt) s S) :
    R.extractPair u₁ u₂ s ctt S ∈ R.constrainedCode ctt ∧
      R.CAUpTo u₁ u₂ {R.extractPair u₁ u₂ s ctt S} s S := by
  -- The extractor outputs the pair that `h` provides, with its set `S' ⊆ S` (`dite_eq_left`: an
  -- `if` whose condition holds is its first branch).
  have hpair : R.extractPair u₁ u₂ s ctt S =
      (h.choose_spec.2.2.choose, h.choose_spec.2.2.choose_spec.choose) := by
    unfold extractPair
    exact dite_eq_left h
  -- The pair is in the constrained code (`hD`) and agrees with `(u₁, u₂)` on `S'` (`hag`).
  obtain ⟨hD, hag⟩ := h.choose_spec.2.2.choose_spec.choose_spec
  rw [hpair]
  -- The set `S'`, with `S' ⊆ S` and `|S| ≤ |S'| + s`, and the pair itself.
  exact ⟨hD, h.choose, h.choose_spec.1, h.choose_spec.2.1, _, _, Set.mem_singleton _, hag⟩

/-- With the weights `(1 - α, α)` of Section 4, a pair of the constrained code of `ctt` satisfies
`⟨c₁, v₁⟩ + ⟨c₂, v₂⟩ = h(0) + h(1)`, the linear claim of the round before. -/
theorem sum_claim_of_mem (hw : R.a₁ = 1 ∧ R.d₁ = -1 ∧ R.a₂ = 0 ∧ R.d₂ = 1) (ctt : R.Constraint)
    {c₁ c₂ : κ → F} (hD : (c₁, c₂) ∈ R.constrainedCode ctt) :
    c₁ ⬝ᵥ ctt.v₁ + c₂ ⬝ᵥ ctt.v₂ = ctt.h.eval 0 + ctt.h.eval 1 := by
  -- The third condition of the constrained code: `h` is the polynomial of the pair,
  -- `h(X) = ⟨(1 - X) c₁ + X c₂, (1 - X) v₁ + X v₂⟩`.
  obtain ⟨-, -, hh⟩ := hD
  rw [← hh]
  -- Evaluate it at `0` and at `1`.
  simp [pairPoly, θX₁, θX₂, hw.1, hw.2.1, hw.2.2.1, hw.2.2.2]

end Setup

end BEEP.Scalar

-- Back to the names with the prefix `BEEP.IOR.`.
namespace BEEP.IOR

open Classical

/-! ### The set `S_α` and the system of the extractor

As in the part above, the statements are for a code `C` of Section 3 with any alphabet. -/

section AgreeSet

-- A code `C` in the setting of Section 3, with symbols in `A` and messages indexed by `K`.
variable {F A K ι Z : Type} [Field F] [Fintype F] [AddCommGroup A] [Module F A] [Fintype K]
  [Fintype ι] [Fintype Z] (C : Scalar.Setup F A K ι Z)

/-- The positions of the set `S_α` are those on which the word `u` and `Enc(w)` agree. -/
theorem mem_agreeSet (u : ι → A) (w : K → F) (x : ι) :
    x ∈ agreeSet C u w ↔ u x = C.enc w x := by
  -- By definition, the set is the set of all the positions with this property.
  unfold agreeSet
  rw [mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ x, h⟩⟩

/-- If `Enc(w)` is `δ`-close to the word `u`, the two agree on at least `(1 - δ) n` positions. -/
theorem card_agreeSet_ge (u : ι → A) (w : K → F) {δ : ℝ}
    (hclose : Scalar.relDist u (C.enc w) ≤ δ) :
    (1 - δ) * Fintype.card ι ≤ ((agreeSet C u w).card : ℝ) := by
  -- The number of positions where the two words agree and the number of those where they differ
  -- add up to `n` (`card_filter_add_card_filter_not`).
  have hsum : (agreeSet C u w).card + (univ.filter fun i => ¬ u i = C.enc w i).card =
      Fintype.card ι := by
    unfold agreeSet
    rw [card_filter_add_card_filter_not]
    rfl
  -- Argue by cases: there are no positions (then both sides are `0`), or `n > 0`.
  by_cases hn : Fintype.card ι = 0
  · simp [hn]
  · have hnpos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Nat.pos_of_ne_zero hn
    -- The two words differ in at most `δ n` positions: the hypothesis `hclose`, times `n`.
    have h1 : ((univ.filter fun i => u i ≠ C.enc w i).card : ℝ) ≤ δ * Fintype.card ι := by
      have h := hclose
      unfold Scalar.relDist at h
      rwa [div_le_iff₀ hnpos] at h
    -- Move `hsum` to `ℝ` and conclude.
    have h2 : ((agreeSet C u w).card : ℝ) + (univ.filter fun i => ¬ u i = C.enc w i).card =
        Fintype.card ι := by exact_mod_cast hsum
    linarith

/-- **The system of the extractor has a solution** (the claim in the paper's proof of
Theorem 4.6). Let `α` be a challenge that is not DEEP-MCA-bad with respect to the constraint
`ctt`, and let `w` be a message such that `Enc(w)` is `δ`-close to the fold `u_α` and
`(α, Enc(w))` is consistent with `ctt`. Then `u₁, u₂` have correlated agreement with the
constrained code of `ctt` over `S_α`, up to `s` positions. -/
theorem caUpTo_of_not_deepMCABad (u₁ u₂ : ι → A) {δ : ℝ} (s : ℕ) (ctt : C.Constraint) (α : F)
    (hα : ¬ C.DeepMCABad u₁ u₂ δ s ctt α) (w : K → F)
    (hclose : Scalar.relDist (C.fold u₁ u₂ α) (C.enc w) ≤ δ) (hcons : C.Consistent ctt α w) :
    C.CAUpTo u₁ u₂ (C.constrainedCode ctt) s (agreeSet C (C.fold u₁ u₂ α) w) := by
  -- Otherwise `w` is a pretender: `Enc(w)` agrees with the fold on `S_α`, which has at least
  -- `(1 - δ) n` positions, and there is no correlated agreement over `S_α`.
  by_contra hno
  have hSmem : ∀ i ∈ agreeSet C (C.fold u₁ u₂ α) w, C.enc w i = C.fold u₁ u₂ α i :=
    fun i hi => ((mem_agreeSet C _ w i).mp hi).symm
  have hp : C.IsPretender u₁ u₂ (C.constrainedCode ctt) δ s α w :=
    ⟨agreeSet C (C.fold u₁ u₂ α) w, card_agreeSet_ge C _ w hclose, hSmem, hno⟩
  -- It is a consistent pretender, so `α` is MCA-bad with respect to the constrained code and
  -- DEEP-MCA-bad, against the hypothesis.
  exact hα ⟨⟨w, hp⟩, w, hp, hcons⟩

/-- **A solution of the system is close.** Let `Enc(w)` be `δ`-close to a word `u`, and let the
pair `pr = (w₁, w₂)` agree with `(u₁, u₂)` on a subset of the agreement set of `Enc(w)` and `u`
that misses at most `s` positions. Then `(Enc(w₁), Enc(w₂))` is `(δ + s/n)`-close to
`(u₁, u₂)`. -/
theorem relDist_le_of_caUpTo (u₁ u₂ : ι → A) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) (u : ι → A)
    (w : K → F) (hclose : Scalar.relDist u (C.enc w) ≤ δ) (pr : (K → F) × (K → F))
    (h : C.CAUpTo u₁ u₂ {pr} s (agreeSet C u w)) :
    Scalar.relDist (fun i => (u₁ i, u₂ i)) (fun i => (C.enc pr.1 i, C.enc pr.2 i)) ≤
      δ + s / Fintype.card ι := by
  -- The subset `S'`, with `|S_α| ≤ |S'| + s`, and the pair of the set `{pr}`, which is `pr`.
  obtain ⟨S', hsub, hcard, c₁, c₂, hmem, hag⟩ := h
  have hpr : (c₁, c₂) = pr := Set.mem_singleton_iff.mp hmem
  subst hpr
  -- The two pairs of words agree on `S'`, and `|S'| + s ≥ |S_α| ≥ (1 - δ) n`: use
  -- `relDist_le_of_agree` for the words whose symbols are the pairs.
  refine Scalar.relDist_le_of_agree hδ s _ _ S' ?_
    (fun i hi => Prod.ext (hag i hi).1 (hag i hi).2)
  have h0 := card_agreeSet_ge C u w hclose
  have h1 : ((agreeSet C u w).card : ℝ) ≤ (S'.card : ℝ) + s := by exact_mod_cast hcard
  linarith

/-- The relation for the instances with `J` linear constraints is the relation `R_{C'}` for the
list of the `J` constraints. -/
theorem relJ_iff_proof (J : ℕ) (inp : Fin J → F × (K → F)) (f : ι → A) (w : K → F) :
    (inp, f, w) ∈ relJ C.enc J ↔ (List.ofFn inp, f, w) ∈ rel C := by
  -- Both sides say `f = Enc(w)` and that `w` satisfies the constraints; an entry of the list
  -- `List.ofFn inp` is `inp i` for some `i` (`List.mem_ofFn`).
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun c hc => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    exact h2 i
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i => h2 (inp i) (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩

/-- The relaxed relation for the instances with `J` linear constraints is the relaxed relation
`R_{C'}^δ` for the list of the `J` constraints. -/
theorem relJRelaxed_iff_proof (J : ℕ) (δ : ℝ) (inp : Fin J → F × (K → F)) (f : ι → A)
    (w : K → F) :
    (inp, f, w) ∈ relJRelaxed C.enc J δ ↔ (List.ofFn inp, f, w) ∈ relRelaxed C δ := by
  -- As above, with the distance in the place of the equality.
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun c hc => ?_⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hc
    exact h2 i
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i => h2 (inp i) (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩

end AgreeSet

/-! ### The codes `C_j` -/

namespace Setup

-- The setting of Section 4.1: `F`, `κ`, `ι`, `Z` are finite and `Z` is not empty.
variable {F κ ι Z : Type} [Field F] [Fintype F] [Fintype κ] [Fintype ι] [Fintype Z] [Nonempty Z]

-- `P` is the data of Section 4.1 (the code `C`, the number `r`, the chain of zero evaders).
variable (P : Setup F κ ι Z)

/-- The encoding of `C_j` encodes each row with `Enc_C`. -/
theorem code_enc_apply_proof (j : ℕ) (g : Row P.r j × κ → F) (x : ι) (b : Row P.r j) :
    -- This is the definition of `P.encAt`.
    (P.code j).enc g x b = P.enc (fun k => g (b, k)) x := rfl

/-- A half of the codeword of `g` in `C_j` is the codeword in `C_{j+1}` of that half of `g`. -/
theorem halfW_enc (c : Bool) (j : ℕ) (g : Row P.r j × κ → F) :
    -- Both sides have, in the row `b` and the column `x`, the entry `x` of the codeword of the
    -- row `(c, b)` of `g`.
    halfW c ((P.code j).enc g) = (P.code (j + 1)).enc (halfM c g) := rfl

/-- The fold of Section 3 with the weights of `C_j` is `(1 - α) y₁ + α y₂`. -/
theorem code_fold_proof {V : Type} [AddCommGroup V] [Module F V] (j : ℕ) (y₁ y₂ : V) (α : F) :
    (P.code j).fold y₁ y₂ α = (1 - α) • y₁ + α • y₂ := by
  -- `θ₁(α) = 1 + α · (-1) = 1 - α` and `θ₂(α) = 0 + α · 1 = α`.
  simp [Scalar.Setup.fold, Scalar.Setup.θ₁, Scalar.Setup.θ₂, code, ← sub_eq_add_neg]

/-- The weights of `C_j` are those that `sum_claim_of_mem` asks for. -/
theorem code_weights (j : ℕ) :
    (P.code j).a₁ = 1 ∧ (P.code j).d₁ = -1 ∧ (P.code j).a₂ = 0 ∧ (P.code j).d₂ = 1 :=
  -- Each of the four equalities holds by the definition of `P.code`.
  ⟨rfl, rfl, rfl, rfl⟩

/-- The fold of a word of level `j` is the fold of Section 3 of its two halves, for `C_{j+1}`. -/
theorem foldW_eq (j : ℕ) (α : F) (u : ι → Row P.r j → F) :
    foldW α u = (P.code (j + 1)).fold (halfW false u) (halfW true u) α :=
  -- `foldW α u` is `(1 - α) u_{1*} + α u_{2*}` by definition; use `code_fold_proof`.
  (P.code_fold_proof (j + 1) (halfW false u) (halfW true u) α).symm

/-- The fold of a message of level `j` is the fold of Section 3 of its two halves. -/
theorem foldM_eq (j : ℕ) (α : F) (g : Row P.r j × κ → F) :
    foldM α g = (P.code (j + 1)).fold (halfM false g) (halfM true g) α :=
  -- As for words.
  (P.code_fold_proof (j + 1) (halfM false g) (halfM true g) α).symm

/-- Folding commutes with encoding. -/
theorem foldW_enc (j : ℕ) (α : F) (g : Row P.r j × κ → F) :
    foldW α ((P.code j).enc g) = (P.code (j + 1)).enc (foldM α g) := by
  -- The encoding map of `C_{j+1}` is linear (`map_add`, `map_smul`), and the halves of a
  -- codeword are the codewords of the halves (`halfW_enc`).
  unfold foldW foldM
  rw [map_add, map_smul, map_smul, P.halfW_enc, P.halfW_enc]

/-- The distance from a word of level `i` to the codeword of a message `w` is the distance from
the pair of its halves to the pair of the codewords of the halves of `w`. -/
theorem relDist_enc_halves (i : ℕ) (u : ι → Row P.r i → F) (w : Row P.r i × κ → F) :
    Scalar.relDist u ((P.code i).enc w) =
      Scalar.relDist (fun x => (halfW false u x, halfW true u x))
        (fun x => ((P.code (i + 1)).enc (halfM false w) x,
          (P.code (i + 1)).enc (halfM true w) x)) := by
  -- The distance of two words is the distance of the pairs of their halves (`relDist_halves`),
  -- and the halves of a codeword are the codewords of the halves of the message (`halfW_enc`).
  rw [relDist_halves, P.halfW_enc, P.halfW_enc]

end Setup

end BEEP.IOR

namespace BEEP.IOR

open Classical

/-! ### Probabilities of events -/

section Prob

/-- The probability of an event under the uniform distribution on a finite type. -/
def prob {α : Type} [Fintype α] (Q : α → Prop) : ℝ :=
  -- The number of the elements with the property `Q`, over the number of all the elements.
  ((univ.filter Q).card : ℝ) / Fintype.card α

/-- An event that implies another one is at most as likely. -/
theorem prob_mono {α : Type} [Fintype α] {Q Q' : α → Prop} (h : ∀ a, Q a → Q' a) :
    prob Q ≤ prob Q' := by
  unfold prob
  -- The denominator is the same (`div_le_div_of_nonneg_right`), and the set of the first event
  -- is contained in the one of the second, so it has at most as many elements.
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun a ha => mem_filter.mpr ⟨mem_univ a, h a (mem_filter.mp ha).2⟩

/-- An event that only the elements of a finite set `B` satisfy has probability at most
`|B| / |α|`. -/
theorem prob_le_of_subset {α : Type} [Fintype α] {Q : α → Prop} (B : Finset α)
    (h : ∀ a, Q a → a ∈ B) : prob Q ≤ (B.card : ℝ) / Fintype.card α := by
  unfold prob
  -- As above: the set of the event is contained in `B`.
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  exact_mod_cast card_le_card fun a ha => h a (mem_filter.mp ha).2

/-- The union bound, for events indexed by a finite set `I`. The statement holds for every way of
deciding the events (the arguments in square brackets), so that it applies to the sets as Lean
writes them in different places. -/
theorem card_filter_exists_le {α β : Type} [Fintype α] (I : Finset β) (Q : β → α → Prop)
    [DecidablePred fun a => ∃ g ∈ I, Q g a] [∀ g, DecidablePred (Q g)] :
    (univ.filter fun a => ∃ g ∈ I, Q g a).card ≤ ∑ g ∈ I, (univ.filter (Q g)).card := by
  -- The set is the union of the sets of the events: the two have the same elements.
  have h : (univ.filter fun a => ∃ g ∈ I, Q g a) = I.biUnion fun g => univ.filter (Q g) := by
    ext a
    simp
  -- A union has at most as many elements as the sum of the sizes (`card_biUnion_le`).
  rw [h]
  exact card_biUnion_le

/-- The union bound, for probabilities. -/
theorem prob_exists_le {α β : Type} [Fintype α] (I : Finset β) (Q : β → α → Prop) :
    prob (fun a => ∃ g ∈ I, Q g a) ≤ ∑ g ∈ I, prob (Q g) := by
  unfold prob
  -- Put the sum of the fractions over the common denominator, and compare the numerators.
  rw [← Finset.sum_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  -- `prob` decides its events with `Classical.propDecidable`; use the union bound for it.
  exact_mod_cast @card_filter_exists_le α β _ I Q (fun _ => Classical.propDecidable _)
    (fun _ _ => Classical.propDecidable _)

/-- The union bound, for two events. -/
theorem prob_or_le {α : Type} [Fintype α] (Q Q' : α → Prop) :
    prob (fun a => Q a ∨ Q' a) ≤ prob Q + prob Q' := by
  -- The event is contained in the union of the sets of the two events,
  refine (prob_le_of_subset (univ.filter Q ∪ univ.filter Q') fun a ha => ?_).trans ?_
  · rw [mem_union, mem_filter, mem_filter]
    exact ha.elim (fun h => Or.inl ⟨mem_univ a, h⟩) fun h => Or.inr ⟨mem_univ a, h⟩
  · -- and a union has at most as many elements as the sum of the sizes (`card_union_le`): put
    -- the two fractions over the common denominator, and compare the numerators.
    unfold prob
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact_mod_cast card_union_le _ _

/-- The probability of an event is the number of its elements over the number of all elements,
however the event is decided (the argument in square brackets). -/
theorem prob_eq_card {α : Type} [Fintype α] (Q : α → Prop) [DecidablePred Q] :
    prob Q = ((univ.filter Q).card : ℝ) / Fintype.card α := by
  -- The two sides differ only in how the event is decided, which does not change the set.
  unfold prob
  congr

/-- **Markov's inequality, as the proof of Theorem 4.6 uses it** (the step from `q_{i+1}` to
`q_i`). If the event `Q(z, a)` has probability at most `c` over `z` for every `a`, then the
probability over `z` that `Q(z, a)` has probability at least `p` over `a` is at most `c / p`. -/
theorem prob_markov_swap {Z F : Type} [Fintype Z] [Fintype F] [Nonempty Z] [Nonempty F]
    {p c : ℝ} (hp : 0 < p) (Q : Z → F → Prop) (h : ∀ a, prob (fun z => Q z a) ≤ c) :
    prob (fun z => p ≤ prob (fun a => Q z a)) ≤ c / p := by
  -- `|F| > 0` and `|Z| > 0`, in `ℝ`.
  have hqF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hqZ : (0 : ℝ) < Fintype.card Z := by exact_mod_cast Fintype.card_pos
  -- `N` is the number of `z` in the event of the statement.
  set N : ℝ := ((univ.filter fun z => p ≤ prob (fun a => Q z a)).card : ℝ) with hN
  -- Count the pairs `(z, a)` with `Q(z, a)` by rows and by columns: write each number of
  -- elements as a sum of zeros and ones (`card_filter`), and exchange the two sums
  -- (`Finset.sum_comm`).
  have hswap : ∑ z : Z, ((univ.filter fun a => Q z a).card : ℝ) =
      ∑ a : F, ((univ.filter fun z => Q z a).card : ℝ) := by
    simp only [card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.sum_comm
  -- By columns: each `a` has at most `c |Z|` values of `z`.
  have hup : ∑ a : F, ((univ.filter fun z => Q z a).card : ℝ) ≤
      Fintype.card F * (c * Fintype.card Z) := by
    calc ∑ a : F, ((univ.filter fun z => Q z a).card : ℝ)
        ≤ ∑ _a : F, c * Fintype.card Z := by
          -- Term by term: the hypothesis `h a`, times `|Z|`.
          refine sum_le_sum fun a _ => ?_
          have h' := h a
          unfold prob at h'
          rwa [div_le_iff₀ hqZ] at h'
      _ = Fintype.card F * (c * Fintype.card Z) := by
          -- A sum of `|F|` equal terms.
          rw [sum_const, nsmul_eq_mul, card_univ]
  -- By rows: each `z` of the event has at least `p |F|` values of `a`.
  have hlow : p * Fintype.card F * N ≤ ∑ z : Z, ((univ.filter fun a => Q z a).card : ℝ) := by
    calc p * Fintype.card F * N
        = ∑ _z ∈ univ.filter (fun z => p ≤ prob (fun a => Q z a)), p * Fintype.card F := by
          -- A sum of `N` equal terms.
          rw [sum_const, nsmul_eq_mul, hN]
          ring
      _ ≤ ∑ z ∈ univ.filter (fun z => p ≤ prob (fun a => Q z a)),
            ((univ.filter fun a => Q z a).card : ℝ) := by
          -- Term by term: the definition of the event, times `|F|`.
          refine sum_le_sum fun z hz => ?_
          have h' : p ≤ prob (fun a => Q z a) := (mem_filter.mp hz).2
          unfold prob at h'
          rwa [le_div_iff₀ hqF] at h'
      _ ≤ ∑ z : Z, ((univ.filter fun a => Q z a).card : ℝ) :=
          -- The sum over a subset of nonnegative terms is at most the sum over all `z`.
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
  -- Together: `p |F| N ≤ |F| c |Z|`. Divide by `|F| > 0`.
  have h3 : (Fintype.card F : ℝ) * (N * p) ≤ Fintype.card F * (c * Fintype.card Z) := by
    linarith
  have h4 : N * p ≤ c * Fintype.card Z := le_of_mul_le_mul_left h3 hqF
  -- The goal `N / |Z| ≤ c / p` is the same inequality (`div_le_div_iff₀`, since `|Z|, p > 0`).
  show N / Fintype.card Z ≤ c / p
  rwa [div_le_div_iff₀ hqZ hp]

/-- A number of elements below the real number `x` is at most `⌈x⌉ - 1`. -/
theorem cast_le_ceil_sub_one {c : ℕ} {x : ℝ} (h : (c : ℝ) < x) : (c : ℝ) ≤ (⌈x⌉₊ : ℝ) - 1 := by
  -- `c < x` gives `c < ⌈x⌉` (`Nat.lt_ceil`), that is, `c + 1 ≤ ⌈x⌉`.
  have h1 : c < ⌈x⌉₊ := Nat.lt_ceil.mpr h
  have h2 : (c : ℝ) + 1 ≤ ⌈x⌉₊ := by exact_mod_cast h1
  linarith

end Prob

/-! ### The event `G` for a code of Section 3

As the part on the set `S_α`, this statement is for a code `C` of Section 3 with any alphabet and
any index sets, so that Lean identifies the list of the definition of list decodability with the
one that the proof forms. -/

section Pinning

-- A code `C` in the setting of Section 3, with symbols in `A` and messages indexed by `K`.
variable {F A K ι Z : Type} [Field F] [Fintype F] [AddCommGroup A] [Module F A] [Fintype K]
  [Fintype ι] [Fintype Z] (C : Scalar.Setup F A K ι Z)

/-- **The bound (e:beep_pin) of the proof,** for a code `C` of Section 3: if `C` is
`(δ₀, L₀)`-list decodable and `ε₀` is an error bound of its zero evader, then for every word `f`
the probability over `z` that two distinct messages whose codewords are `δ₀`-close to `f` take
the same value under `φ_z` is at most `L₀² ε₀ / 2`. -/
theorem prob_pin_le {δ₀ : ℝ} {L₀ : ℕ} {ε₀ : ℝ} (hL₀ : C.ListDecodable δ₀ L₀)
    (hε₀ : C.IsErrorBound ε₀) (f : ι → A) :
    prob (fun z : Z => ∃ w₁ w₂ : K → F, w₁ ≠ w₂ ∧ Scalar.relDist f (C.enc w₁) ≤ δ₀ ∧
      Scalar.relDist f (C.enc w₂) ≤ δ₀ ∧ C.φ z w₁ = C.φ z w₂) ≤ (L₀ : ℝ) ^ 2 * ε₀ / 2 := by
  -- The set `S` of the messages that are close to `f`. It has at most `L₀` elements.
  set S := univ.filter fun w : K → F =>
    Scalar.relDist (C.enc w) f ≤ δ₀ with hS
  have hScard : S.card ≤ L₀ := hL₀ f
  -- The event is the union, over the sets `t ⊆ S` of two messages (`powersetCard 2 S`), of the
  -- events "two distinct messages of `t` take the same value under `φ_z`".
  have hsub : ∀ z, (∃ w₁ w₂ : K → F, w₁ ≠ w₂ ∧ Scalar.relDist f (C.enc w₁) ≤ δ₀ ∧
      Scalar.relDist f (C.enc w₂) ≤ δ₀ ∧ C.φ z w₁ = C.φ z w₂) → ∃ t ∈ S.powersetCard 2,
      ∃ w₁ ∈ t, ∃ w₂ ∈ t, w₁ ≠ w₂ ∧ C.φ z w₁ = C.φ z w₂ := by
    -- Let `w₁ ≠ w₂` be close to `f`, with the same value: take `t = {w₁, w₂}`, which has two
    -- elements (`card_pair`).
    rintro z ⟨w₁, w₂, hne, h1, h2, hφ⟩
    refine ⟨{w₁, w₂}, mem_powersetCard.mpr ⟨fun w hw => ?_, card_pair hne⟩, w₁,
      mem_insert_self _ _, w₂, mem_insert_of_mem (mem_singleton_self _), hne, hφ⟩
    -- Its two elements are in `S`: the distance is symmetric (`relDist_comm`).
    rw [mem_insert, mem_singleton] at hw
    rw [hS, mem_filter, Scalar.relDist_comm]
    rcases hw with hw | hw
    · rw [hw]
      exact ⟨mem_univ _, h1⟩
    · rw [hw]
      exact ⟨mem_univ _, h2⟩
  -- Each of these events has probability at most `ε₀`.
  have hone : ∀ t ∈ S.powersetCard 2,
      prob (fun z => ∃ w₁ ∈ t, ∃ w₂ ∈ t, w₁ ≠ w₂ ∧ C.φ z w₁ = C.φ z w₂) ≤ ε₀ := by
    intro t ht
    -- The set `t` is `{a, b}` with `a ≠ b` (`card_eq_two`), and `a - b ≠ 0`.
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp (mem_powersetCard.mp ht).2
    have hv : a - b ≠ 0 := sub_ne_zero.mpr hab
    -- `φ_z(a - b) = 0` has probability at most `ε₀`, by the definition of an error bound;
    -- its left-hand side is the probability of an event.
    have h := hε₀.2 (a - b) hv
    rw [← prob_eq_card] at h
    -- The event of `t` implies this one: `φ_z` is linear (`map_sub`).
    refine le_trans (prob_mono fun z hz => ?_) h
    obtain ⟨w₁, hw₁, w₂, hw₂, hne, hφ⟩ := hz
    rw [mem_insert, mem_singleton] at hw₁ hw₂
    show C.φ z (a - b) = 0
    rw [map_sub, sub_eq_zero]
    -- The two distinct messages of `{a, b}` are `a` and `b`, in one order or the other.
    rcases hw₁ with h1 | h1
    · rcases hw₂ with h2 | h2
      · exact absurd (h1.trans h2.symm) hne
      · rw [h1, h2] at hφ
        exact hφ
    · rcases hw₂ with h2 | h2
      · rw [h1, h2] at hφ
        exact hφ.symm
      · exact absurd (h1.trans h2.symm) hne
  -- The union bound, and then the bound of each event.
  refine (prob_mono hsub).trans ((prob_exists_le _ _).trans ?_)
  calc ∑ t ∈ S.powersetCard 2,
        prob (fun z => ∃ w₁ ∈ t, ∃ w₂ ∈ t, w₁ ≠ w₂ ∧ C.φ z w₁ = C.φ z w₂)
      ≤ ∑ _t ∈ S.powersetCard 2, ε₀ := sum_le_sum hone
    _ = (S.card.choose 2 : ℝ) * ε₀ := by
        -- A sum of equal terms; there are `binom(|S|, 2)` sets of two elements of `S`.
        rw [sum_const, card_powersetCard, nsmul_eq_mul]
    _ ≤ (L₀ : ℝ) ^ 2 / 2 * ε₀ := by
        -- `binom(|S|, 2) = |S| (|S| - 1) / 2 ≤ L₀² / 2`, because `|S| ≤ L₀`; and `ε₀ ≥ 0`.
        refine mul_le_mul_of_nonneg_right ?_ hε₀.1
        rw [Nat.cast_choose_two]
        have h1 : (S.card : ℝ) ≤ L₀ := by exact_mod_cast hScard
        have h0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
        nlinarith [mul_le_mul h1 h1 h0 (h0.trans h1)]
    _ = (L₀ : ℝ) ^ 2 * ε₀ / 2 := by ring

end Pinning

/-! ### The events `E_j`, `D_{j,i}` and `G` of the proof -/

namespace Setup

-- The setting of Section 4.1.
variable {F κ ι Z : Type} [Field F] [Fintype F] [Fintype κ] [Fintype ι] [Fintype Z] [Nonempty Z]

/-- **The event `E_{i+1}`,** for a word `g` of level `i`, which stands for `f_i`: in the fold of
`g` to level `i + 1`, some constraint with the sample `z` has at least `T (i + 1)` DEEP-MCA-bad
challenges. The definitions of Section 3 are used for the code `C_{i+1}`, the proximity parameter
`δ_{i+1}`, the agreement loss `s` and the two halves of `g`. -/
def EvE (P : Setup F κ ι Z) (δ : ℝ) (s : ℕ) (T : ℕ → ℕ) (i : ℕ) (z : Z)
    (g : ι → Row P.r i → F) : Prop :=
  -- `maxDeepBad ... z` is the paper's `|A_z|`: the largest number of DEEP-MCA-bad challenges of
  -- a constraint whose first entry is `z`.
  T (i + 1) ≤ (P.code (i + 1)).maxDeepBad (halfW false g) (halfW true g) (P.δAt δ s (i + 1)) s z

/-- **The event `D_{j,i}`,** for a word `g` of level `i`, which stands for `f_i` (the paper writes
it with the challenges `α_1, …, α_i`, which determine `f_i`). The number `gap` is `j - 1 - i`:
with `gap = 0` the event is `E_j`, and with `gap + 1` it says that the event `D_{j,i+1}` for the
fold of `g` has probability at least `p_j` over the challenge. -/
def Dev (P : Setup F κ ι Z) (δ : ℝ) (s : ℕ) (T : ℕ → ℕ) (p : ℕ → ℝ) (j : ℕ) :
    (gap : ℕ) → (i : ℕ) → Z → (ι → Row P.r i → F) → Prop
  -- `D_{j,j-1}` is `E_j`.
  | 0, i, z, g => P.EvE δ s T i z g
  -- `D_{j,i}` is `Pr_α[D_{j,i+1}(z, α)] ≥ p_j`.
  | gap + 1, i, z, g => p j ≤ prob (fun α : F => Dev P δ s T p j gap (i + 1) z (foldW α g))

/-- "`D_{j,i}` holds for some `j ∈ {i+1, …, r}`", for a word `g` of level `i`. -/
def Bad (P : Setup F κ ι Z) (δ : ℝ) (s : ℕ) (T : ℕ → ℕ) (p : ℕ → ℝ) (i : ℕ) (z : Z)
    (g : ι → Row P.r i → F) : Prop :=
  ∃ j gap, j = i + gap + 1 ∧ j ≤ P.r ∧ P.Dev δ s T p j gap i z g

/-- **The event `G(z)`,** for a word `f` of level `0` and a proximity parameter `δ₀`: two distinct
messages whose codewords in `C_0` are `δ₀`-close to `f` take the same value under `φ^(0)_z`. -/
def Pin (P : Setup F κ ι Z) (δ₀ : ℝ) (z : Z) (f : ι → Row P.r 0 → F) : Prop :=
  ∃ w₁ w₂ : Row P.r 0 × κ → F, w₁ ≠ w₂ ∧ Scalar.relDist f ((P.code 0).enc w₁) ≤ δ₀ ∧
    Scalar.relDist f ((P.code 0).enc w₂) ≤ δ₀ ∧ P.φ 0 z w₁ = P.φ 0 z w₂

-- The data of Section 4.1 and the parameters of the proof: `δ`, the agreement loss `s`, the
-- thresholds `T_j` of the events `E_j`, the numbers `p_j`, and bounds `η_j` on `Pr_z[E_j]`.
variable (P : Setup F κ ι Z) (δ : ℝ) (s : ℕ) (T : ℕ → ℕ) (p η : ℕ → ℝ)

/-- **The bound (e:beep_markov) of the proof:** `Pr_z[D_{j,i}] ≤ η_j / p_j^(j-1-i)` for every word
of level `i`, if `Pr_z[E_j] ≤ η_j` for every word of level `j - 1`. -/
theorem prob_Dev_le (j : ℕ) (hp : 2 ≤ j → 0 < p j)
    (hE : ∀ i, j = i + 1 → ∀ g : ι → Row P.r i → F, prob (fun z => P.EvE δ s T i z g) ≤ η j) :
    ∀ (gap i : ℕ) (g : ι → Row P.r i → F), j = i + gap + 1 →
      prob (fun z => P.Dev δ s T p j gap i z g) ≤ η j / p j ^ gap := by
  -- By induction on `gap = j - 1 - i`.
  intro gap
  induction gap with
  | zero =>
    -- `D_{j,j-1}` is `E_j`, and the bound is `η_j / p_j^0 = η_j`.
    intro i g hj
    rw [pow_zero, div_one]
    exact hE i (by omega) g
  | succ gap ih =>
    intro i g hj
    -- For every challenge, the event one step later has probability at most `η_j / p_j^gap`
    -- (the induction hypothesis, for the fold of `g`).
    have h1 : ∀ α : F, prob (fun z => P.Dev δ s T p j gap (i + 1) z (foldW α g)) ≤
        η j / p j ^ gap := fun α => ih (i + 1) (foldW α g) (by omega)
    -- Markov's inequality (`p_j > 0` because `j ≥ 2` here).
    have h2 := prob_markov_swap (hp (by omega))
      (fun z α => P.Dev δ s T p j gap (i + 1) z (foldW α g)) h1
    -- The event `D_{j,i}` is the one of Markov's inequality, and
    -- `(η_j / p_j^gap) / p_j = η_j / p_j^(gap+1)`.
    calc prob (fun z => P.Dev δ s T p j (gap + 1) i z g)
        = prob (fun z => p j ≤ prob fun α => P.Dev δ s T p j gap (i + 1) z (foldW α g)) := rfl
      _ ≤ η j / p j ^ gap / p j := h2
      _ = η j / p j ^ (gap + 1) := by rw [pow_succ, div_div]

/-- **The error of Round 1:** the probability over `z` that some `D_{j,0}(z)` holds is at most
`κ_sample`. -/
theorem prob_Bad_zero_le (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j)
    (hE : ∀ i, i < P.r → ∀ g : ι → Row P.r i → F,
      prob (fun z => P.EvE δ s T i z g) ≤ η (i + 1))
    (g : ι → Row P.r 0 → F) :
    prob (fun z => P.Bad δ s T p 0 z g) ≤ ∑ j ∈ Icc 1 P.r, η j / p j ^ (j - 1) := by
  -- The event is the union over `j ∈ {1, …, r}` of the events `D_{j,0}`, whose `gap` is `j - 1`.
  have hsub : ∀ z, P.Bad δ s T p 0 z g → ∃ j ∈ Icc 1 P.r, P.Dev δ s T p j (j - 1) 0 z g := by
    rintro z ⟨j, gap, hj, hjr, hD⟩
    refine ⟨j, mem_Icc.mpr ⟨by omega, hjr⟩, ?_⟩
    have hgap : gap = j - 1 := by omega
    rw [← hgap]
    exact hD
  -- The union bound, and then the bound of each event.
  refine (prob_mono hsub).trans ((prob_exists_le _ _).trans (sum_le_sum fun j hj => ?_))
  -- For `j ∈ {1, …, r}`: the bound (e:beep_markov), with `i = 0` and `gap = j - 1`.
  obtain ⟨hj1, hjr⟩ := mem_Icc.mp hj
  refine P.prob_Dev_le δ s T p η j (fun h2 => hp j h2 hjr) ?_ (j - 1) 0 g (by omega)
  -- Its hypothesis on `E_j` is the hypothesis `hE` at `i = j - 1`.
  intro i hi g'
  rw [hi]
  exact hE i (by omega) g'

/-- **The bound (e:beep_few) of the proof, summed over `j`:** if no event `D_{j,i}` holds for
the word `g` of level `i`, then at most `∑_{j=i+2}^r (⌈p_j |F|⌉ - 1)` challenges `α` are such that
some event `D_{j,i+1}` holds for the fold of `g` with `α`. -/
theorem card_Bad_next_le (i : ℕ) (z : Z)
    (g : ι → Row P.r i → F) (hnot : ¬ P.Bad δ s T p i z g) :
    ((univ.filter fun α : F => P.Bad δ s T p (i + 1) z (foldW α g)).card : ℝ) ≤
      ∑ j ∈ Icc (i + 2) P.r, ((⌈p j * Fintype.card F⌉₊ : ℝ) - 1) := by
  have hqF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  -- The set is contained in the union over `j ∈ {i+2, …, r}` of the sets of the `α` for which
  -- `D_{j,i+1}` holds, whose `gap` is `j - (i + 2)`.
  have hsub : (univ.filter fun α : F => P.Bad δ s T p (i + 1) z (foldW α g)) ⊆
      univ.filter fun α : F => ∃ j ∈ Icc (i + 2) P.r,
        P.Dev δ s T p j (j - (i + 2)) (i + 1) z (foldW α g) := by
    intro α hα
    obtain ⟨j, gap, hj, hjr, hD⟩ := (mem_filter.mp hα).2
    refine mem_filter.mpr ⟨mem_univ α, j, mem_Icc.mpr ⟨by omega, hjr⟩, ?_⟩
    have hgap : gap = j - (i + 2) := by omega
    rw [← hgap]
    exact hD
  -- So its size is at most the sum of the sizes of these sets (the union bound).
  have h1 : ((univ.filter fun α : F => P.Bad δ s T p (i + 1) z (foldW α g)).card : ℝ) ≤
      ∑ j ∈ Icc (i + 2) P.r, ((univ.filter fun α : F =>
        P.Dev δ s T p j (j - (i + 2)) (i + 1) z (foldW α g)).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_filter_exists_le _ _)
  -- Each of these sets has fewer than `p_j |F|` elements, since `D_{j,i}` does not hold.
  refine h1.trans (sum_le_sum fun j hj => ?_)
  obtain ⟨hj1, hjr⟩ := mem_Icc.mp hj
  -- `D_{j,i}` does not hold, because no event `D_{j',i}` does.
  have hD : ¬ P.Dev δ s T p j (j - (i + 2) + 1) i z g := fun hD =>
    hnot ⟨j, j - (i + 2) + 1, by omega, hjr, hD⟩
  -- By the definition of `D_{j,i}`, this says `Pr_α[D_{j,i+1}] < p_j`.
  have hlt : prob (fun α : F => P.Dev δ s T p j (j - (i + 2)) (i + 1) z (foldW α g)) < p j :=
    not_le.mp hD
  -- So the number of such `α` is below `p_j |F|`, and hence at most `⌈p_j |F|⌉ - 1`.
  unfold prob at hlt
  rw [div_lt_iff₀ hqF] at hlt
  exact cast_le_ceil_sub_one hlt

/-- There is no event `D_{j,r}`: it would have `r < j ≤ r`. -/
theorem not_Bad_last (z : Z) (g : ι → Row P.r P.r → F) : ¬ P.Bad δ s T p P.r z g := by
  rintro ⟨j, gap, hj, hjr, -⟩
  omega

/-- **The bound (e:beep_pin) of the proof:** if `C_0` is `(δ₀, L₀)`-list decodable and `ε₀` is an
error bound of the zero evader of level `0`, then the event `G(z)` has probability at most
`κ_pin = L₀² ε₀ / 2` over `z`, for every word `f` of level `0`. -/
theorem prob_Pin_le {δ₀ : ℝ} {L₀ : ℕ} {ε₀ : ℝ} (hL₀ : (P.code 0).ListDecodable δ₀ L₀)
    (hε₀ : (P.code 0).IsErrorBound ε₀) (f : ι → Row P.r 0 → F) :
    prob (fun z => P.Pin δ₀ z f) ≤ (L₀ : ℝ) ^ 2 * ε₀ / 2 :=
  -- This is the statement for a code of Section 3 (`prob_pin_le`), for the code `C_0`.
  prob_pin_le (P.code 0) hL₀ hε₀ f

end Setup

end BEEP.IOR

namespace BEEP.IOR

open Classical

namespace Setup

/-! ### The polynomial `h_j` -/

section Poly

-- `F` is a field, for the statement on polynomials.
variable {F : Type} [Field F]

/-- A polynomial of degree at most `2` is the polynomial with its coefficients of `1, X, X²`. -/
theorem hPoly_coeff (q : F[X]) (hq : q.natDegree ≤ 2) :
    hPoly (fun n : Fin 3 => q.coeff n) = q := by
  -- On the right-hand side, write `q` as the sum of its terms of degree below `3`
  -- (`as_sum_range_C_mul_X_pow'`, which needs `q.natDegree < 3`).
  conv_rhs => rw [q.as_sum_range_C_mul_X_pow' (n := 3) (by omega)]
  -- The sum has the three terms of `hPoly`.
  simp [hPoly, Finset.sum_range_succ]

end Poly

-- The setting of Section 4.1.
variable {F κ ι Z : Type} [Field F] [Fintype F] [Fintype κ] [Fintype ι] [Fintype Z] [Nonempty Z]

section Facts

-- `P` is the data of Section 4.1.
variable (P : Setup F κ ι Z)

/-- With the weights `(1 - α, α)`, the polynomial of a pair takes at `0` and `1` the values
`⟨c₁, v₁⟩` and `⟨c₂, v₂⟩`. -/
theorem eval_pairPoly_zero_add_one (j : ℕ) (c₁ c₂ v₁ v₂ : Row P.r j × κ → F) :
    ((P.code j).pairPoly c₁ c₂ v₁ v₂).eval 0 + ((P.code j).pairPoly c₁ c₂ v₁ v₂).eval 1 =
      c₁ ⬝ᵥ v₁ + c₂ ⬝ᵥ v₂ := by
  -- The polynomial is `∑_k ((1 - X) c₁(k) + X c₂(k)) ((1 - X) v₁(k) + X v₂(k))`; evaluate it.
  simp [Scalar.Setup.pairPoly, Scalar.Setup.θX₁, Scalar.Setup.θX₂, code]

/-- Entry `n` of `φ^(j)_z(w)` is the inner product of `w` with row `n` of the matrix of
`φ^(j)_z`. -/
theorem dot_evaderRow (j : ℕ) (z : Z) (w : Row P.r j × κ → F) (n : Fin (P.m j)) :
    w ⬝ᵥ P.evaderRow j z n = P.φ j z w n := by
  -- The unit vectors, in the form in which Mathlib's statement below has them.
  have hsingle : ∀ k : Row P.r j × κ,
      (Pi.single k (1 : F) : Row P.r j × κ → F) = fun k' => if k = k' then 1 else 0 := by
    intro k
    funext k'
    simp [Pi.single_apply, eq_comm]
  -- A linear map is determined by its values on the unit vectors
  -- (`LinearMap.pi_apply_eq_sum_univ : f w = ∑ k, w k • f (unit vector k)`); take entry `n`.
  unfold dotProduct evaderRow
  rw [LinearMap.pi_apply_eq_sum_univ (P.φ j z) w, Finset.sum_apply]
  -- The two sums are equal term by term.
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hsingle k]
  rfl

/-- `δ_j ≥ 0`. -/
theorem δAt_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (s j : ℕ) : 0 ≤ P.δAt δ s j := by
  -- `δ_j = δ + (r - j) s/n`, and the second term is not negative.
  unfold δAt
  have h : (0 : ℝ) ≤ ((P.r - j : ℕ) : ℝ) * s / Fintype.card ι := by positivity
  linarith

/-- `δ_i = δ_{i+1} + s/n`. -/
theorem δAt_eq_succ (δ : ℝ) (s : ℕ) {i : ℕ} (hi : i < P.r) :
    P.δAt δ s i = P.δAt δ s (i + 1) + s / Fintype.card ι := by
  unfold δAt
  -- `r - i = (r - (i + 1)) + 1` for natural numbers, because `i < r`.
  have h : P.r - i = P.r - (i + 1) + 1 := by omega
  rw [h]
  -- Move the sum to `ℝ` and compute.
  push_cast
  ring

/-- `δ_r = δ`. -/
theorem δAt_last (δ : ℝ) (s : ℕ) : P.δAt δ s P.r = δ := by
  -- `r - r = 0`.
  simp [δAt]

/-- The vector `b_i` of the link check is the one of the claim, when `i ≠ 0`. -/
theorem prevB_of_ne_zero (i : ℕ) (hi : i ≠ 0) (c : P.Claim i) (msg : P.Msg (i + 1)) :
    P.prevB i c msg = c.b := by
  -- By cases: `i = 0` is excluded, and for `i + 1` this is the definition of `prevB`.
  cases i with
  | zero => exact absurd rfl hi
  | succ i => rfl

end Facts

/-! ### The fold rounds, and the knowledge state function and the extractor of the basic form -/

/-- **An extractor for the fold to level `i + 1`,** defined with the axiom of choice: from a
message `w` of level `i + 1`, the message of level `i` whose halves are the pair that
`extractPair` outputs for the halves of `f_i`, the constraint of the round and the set `S_α`. -/
def extr (P : Setup F κ ι Z) (s : ℕ) (i : ℕ) (c : P.Claim i) (fm : P.FoldMsg (i + 1)) (α : F)
    (w : Row P.r (i + 1) × κ → F) : Row P.r i × κ → F :=
  joinM
    ((P.code (i + 1)).extractPair (halfW false c.f) (halfW true c.f) s (P.cttOf i c fm)
      (agreeSet (P.code (i + 1)) (foldW α c.f) w)).1
    ((P.code (i + 1)).extractPair (halfW false c.f) (halfW true c.f) s (P.cttOf i c fm)
      (agreeSet (P.code (i + 1)) (foldW α c.f) w)).2

/-- **The second part of the state (e:beep_state)** after the challenge `α_i`: the checks so far
pass, `⟨w, v_i⟩ = μ_i`, `φ^(i)_z(w) = b_i` (for `i ≥ 1`; there is no `b_0` in the claim after
`z`), and `Δ(f_i, Enc_i(w)) ≤ δ_i`. -/
def Good (P : Setup F κ ι Z) (δ : ℝ) (s : ℕ) (i : ℕ) (c : P.Claim i) (w : Row P.r i × κ → F) :
    Prop :=
  c.ok ∧ w ⬝ᵥ c.v = c.μ ∧ (i ≠ 0 → P.φ i c.z w = c.b) ∧
    Scalar.relDist c.f ((P.code i).enc w) ≤ P.δAt δ s i

/-- The second part of the state when the claim has the vector `b_i` at every level, as in the
forms of Construction 4.3 with Round 3: the conditions of `Good`, with `φ^(i)_z(w) = b_i` also
for `i = 0`. -/
def GoodPin (P : Setup F κ ι Z) (δ : ℝ) (s : ℕ) (i : ℕ) (c : P.Claim i)
    (w : Row P.r i × κ → F) : Prop :=
  c.ok ∧ w ⬝ᵥ c.v = c.μ ∧ P.φ i c.z w = c.b ∧
    Scalar.relDist c.f ((P.code i).enc w) ≤ P.δAt δ s i

/-- **The knowledge state function** on the transcripts of whole rounds. Before the first round
it is the relation `R^{δ_0}`. After `z` and the challenges `α_1, …, α_i` it is "`D_{j,i}` for
some `j`, or the second part of the state". -/
def stateAt (P : Setup F κ ι Z) (δ : ℝ) (s : ℕ) (T : ℕ → ℕ) (p : ℕ → ℝ) :
    (j : ℕ) → F × (Row P.r 0 × κ → F) → (ι → Row P.r 0 → F) →
      Transcript P.Msg (Chal F Z) j → P.StateWit j → Prop
  -- The empty transcript.
  | 0, inp, f, _, w => (inp, f, w) ∈ P.relInRelaxed (P.δAt δ s 0)
  -- A transcript of the rounds `0, ..., i`, with its claim after `α_i` (after `z`, for `i = 0`).
  | i + 1, inp, f, tr, w =>
    P.Bad δ s T p i (P.claim inp.1 inp.2 f i tr).z (P.claim inp.1 inp.2 f i tr).f ∨
      P.Good δ s i (P.claim inp.1 inp.2 f i tr) w

/-- **The extractor:** the identity in the round of `z`, and `extr` in the fold rounds. -/
def extAt (P : Setup F κ ι Z) (s : ℕ) :
    (j : ℕ) → F × (Row P.r 0 × κ → F) → (ι → Row P.r 0 → F) →
      Transcript P.Msg (Chal F Z) j → P.Msg j → Chal F Z j → P.StateWit (j + 1) → P.StateWit j
  | 0, _, _, _, _, _, w => w
  | i + 1, inp, f, tr, msg, α, w =>
    P.extr s i (P.claim inp.1 inp.2 f i tr) (P.foldMsg i msg) α w

-- The data of Section 4.1 and the parameters of the proof, as in the part on the events.
variable (P : Setup F κ ι Z) (δ : ℝ) (s : ℕ) (T : ℕ → ℕ) (p η : ℕ → ℝ)

/-- The extractor `extr` solves the system of the fold round (`FoldExtracts`). -/
theorem foldExtracts_extr (i : ℕ) (hi : i < P.r) (c : P.Claim i) (fm : P.FoldMsg (i + 1))
    (α : F) (w : Row P.r (i + 1) × κ → F) :
    P.FoldExtracts δ s i c fm α w (P.extr s i c fm α w) := by
  -- Let the system have a solution. Then the pair of `extractPair` is one (`extractPair_mem`),
  intro _ hca
  have h := (P.code (i + 1)).extractPair_mem (halfW false c.f) (halfW true c.f) s
    (P.cttOf i c fm) _ hca
  -- and the halves of the output of `extr` are this pair.
  unfold extr
  rw [halfM_false_joinM hi, halfM_true_joinM hi]
  exact h

/-- **An output that solves the system has state `1`, when the challenge is not DEEP-MCA-bad.**
Here `bprev` is the vector of the link check of the round and `fm` is the prover's message. If
`α` is not DEEP-MCA-bad for the constraint of the round, `w` satisfies the second part of the
state after `α`, and `w'` is as `FoldExtracts` says, then `w'` satisfies the conditions of the
state before the round: the checks so far pass, `⟨w', v_i⟩ = μ_i`, `φ^(i)_z(w')` is the vector of
the link check, and `Δ(f_i, Enc_i(w')) ≤ δ_i`. -/
theorem good_extr (hδ : 0 ≤ δ) (i : ℕ) (hi : i < P.r) (c : P.Claim i) (bprev : Fin (P.m i) → F)
    (fm : P.FoldMsg (i + 1)) (α : F) (w : Row P.r (i + 1) × κ → F) (w' : Row P.r i × κ → F)
    (hw' : P.FoldExtracts δ s i c fm α w w')
    (hα : ¬ (P.code (i + 1)).DeepMCABad (halfW false c.f) (halfW true c.f) (P.δAt δ s (i + 1)) s
      (P.cttOf i c fm) α)
    (hg : P.Good δ s (i + 1) (c.step bprev fm α) w) :
    c.ok ∧ w' ⬝ᵥ c.v = c.μ ∧ P.φ i c.z w' = bprev ∧
      Scalar.relDist c.f ((P.code i).enc w') ≤ P.δAt δ s i := by
  -- The state after `α`: the checks so far (`hok`) and the two checks of this round (`hsum`,
  -- `hlink`), the linear claim (`hdot`), the evader claim (`hφ`) and the distance (`hdist`).
  obtain ⟨⟨hok, hsum, hlink⟩, hdot, hφ, hdist⟩ := hg
  -- `Enc(w)` is `δ_{i+1}`-close to the fold of the halves of `f_i`: the new oracle `f_{i+1}` is
  -- this fold (`foldW_eq`).
  have hclose : Scalar.relDist ((P.code (i + 1)).fold (halfW false c.f) (halfW true c.f) α)
      ((P.code (i + 1)).enc w) ≤ P.δAt δ s (i + 1) := by
    rw [← P.foldW_eq]
    exact hdist
  -- `(α, Enc(w))` is consistent with the constraint of the round.
  have hcons : (P.code (i + 1)).Consistent (P.cttOf i c fm) α w := by
    constructor
    · -- `φ^(i+1)_z(w) = (1 - α) b_{i+1,1} + α b_{i+1,2}`, which is `b_{i+1}`.
      show P.φ (i + 1) c.z w = (P.code (i + 1)).fold fm.b₁ fm.b₂ α
      rw [P.code_fold_proof]
      exact hφ (Nat.succ_ne_zero i)
    · -- `⟨w, (1 - α) v_{i,1*} + α v_{i,2*}⟩ = h_{i+1}(α)`, which is `⟨w, v_{i+1}⟩ = μ_{i+1}`.
      show w ⬝ᵥ (P.code (i + 1)).fold (halfM false c.v) (halfM true c.v) α =
        (hPoly fm.h).eval α
      rw [← P.foldM_eq]
      exact hdot
  -- So the system of the round has a solution (`caUpTo_of_not_deepMCABad`), over the set `S_α`
  -- of the positions where `Enc(w)` agrees with `f_{i+1}`.
  have hca := caUpTo_of_not_deepMCABad (P.code (i + 1)) (halfW false c.f) (halfW true c.f) s
    (P.cttOf i c fm) α hα w hclose hcons
  rw [← P.foldW_eq] at hca
  -- Hence the pair of the halves of `w'` is in the constrained code (`hD`) and agrees with the
  -- halves of `f_i` on a subset of `S_α` that misses at most `s` positions (`hag`),
  obtain ⟨hD, hag⟩ := hw' hdist hca
  -- and so it is `(δ_{i+1} + s/n)`-close to the pair of the halves of `f_i`.
  have hd := relDist_le_of_caUpTo (P.code (i + 1)) (halfW false c.f) (halfW true c.f)
    (P.δAt_nonneg hδ s (i + 1)) s (foldW α c.f) w hdist _ hag
  -- The four conditions before the round; the checks so far pass by `hok`.
  refine ⟨hok, ?_, ?_, ?_⟩
  · -- `⟨w', v_i⟩ = ⟨w'_{1*}, v_{i,1*}⟩ + ⟨w'_{2*}, v_{i,2*}⟩ = h(0) + h(1) = μ_i`.
    rw [dot_halves hi, ← hsum]
    exact (P.code (i + 1)).sum_claim_of_mem (P.code_weights (i + 1)) (P.cttOf i c fm) hD
  · -- `φ^(i)_z(w') = ψ(φ^(i+1)_z(w'_{1*}), φ^(i+1)_z(w'_{2*})) = ψ(b_{i+1,1}, b_{i+1,2})`, which
    -- is the vector of the link check: the equality of Definition 4.1, the constrained code,
    -- and the link check.
    have h1 : P.φ (i + 1) c.z (halfM false w') = fm.b₁ := hD.1
    have h2 : P.φ (i + 1) c.z (halfM true w') = fm.b₂ := hD.2.1
    rw [P.link i hi, h1, h2, hlink]
  · -- `Δ(f_i, Enc_i(w')) ≤ δ_{i+1} + s/n = δ_i`: the distance of two words of level `i` is the
    -- distance of the pairs of their halves.
    rw [P.relDist_enc_halves i, P.δAt_eq_succ δ s hi]
    exact hd

/-- The errors of the fold rounds are not negative. -/
theorem errors_succ_nonneg (hT : ∀ j, 1 ≤ j → j ≤ P.r → 1 ≤ T j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) (i : ℕ) (hi : i < P.r) :
    0 ≤ P.errors η T p (i + 1) := by
  have hqF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  -- The error of round `i + 1`, by the definition of `errors`.
  show 0 ≤ ((T (i + 1) : ℝ) - 1) / Fintype.card F +
    ∑ j ∈ Icc (i + 2) P.r, ((⌈p j * Fintype.card F⌉₊ : ℝ) - 1) / Fintype.card F
  -- The first term: `T (i + 1) ≥ 1`. Then it remains to see that each other term is `≥ 0`.
  have h1 : (1 : ℝ) ≤ T (i + 1) := by exact_mod_cast hT (i + 1) (by omega) (by omega)
  refine add_nonneg (div_nonneg (by linarith) hqF.le) (Finset.sum_nonneg fun j hj => ?_)
  -- The other terms: `⌈p_j |F|⌉ ≥ 1` because `p_j > 0`.
  obtain ⟨hj1, hjr⟩ := mem_Icc.mp hj
  have h2 : 0 < ⌈p j * Fintype.card F⌉₊ := Nat.ceil_pos.mpr (mul_pos (hp j (by omega) hjr) hqF)
  have h3 : (1 : ℝ) ≤ ⌈p j * Fintype.card F⌉₊ := by exact_mod_cast h2
  exact div_nonneg (by linarith) hqF.le

/-- **The error of the fold rounds.** Fix the transcript up to the prover's message `fm` of the
fold to level `i + 1`, with the claim `c` after `α_i` and the vector `bprev` of the link check,
and let `e` be the extractor in this round: `e α w` is as `FoldExtracts` says. The second part
of the state before the round is a condition `G₀` that the four conditions of `good_extr` imply
(`hG₀`): the three forms of Construction 4.3 differ in it. The probability over `α` that some
`w` has state `1` after `α` while the extracted message `e α w` has state `0` before the round
is at most `κ_fold,i+1`. -/
theorem fold_round_le (hδ : 0 ≤ δ) (hT : ∀ j, 1 ≤ j → j ≤ P.r → 1 ≤ T j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) (i : ℕ) (hi : i < P.r) (c : P.Claim i)
    (bprev : Fin (P.m i) → F) (fm : P.FoldMsg (i + 1))
    (e : F → (Row P.r (i + 1) × κ → F) → (Row P.r i × κ → F))
    (he : ∀ α w, P.FoldExtracts δ s i c fm α w (e α w))
    (G₀ : (Row P.r i × κ → F) → Prop)
    (hG₀ : ∀ w', c.ok → w' ⬝ᵥ c.v = c.μ → P.φ i c.z w' = bprev →
      Scalar.relDist c.f ((P.code i).enc w') ≤ P.δAt δ s i → G₀ w') :
    prob (fun α : F => ∃ w : Row P.r (i + 1) × κ → F,
        ¬ (P.Bad δ s T p i c.z c.f ∨ G₀ (e α w)) ∧
          (P.Bad δ s T p (i + 1) c.z (foldW α c.f) ∨
            P.Good δ s (i + 1) (c.step bprev fm α) w)) ≤
      P.errors η T p (i + 1) := by
  have hqF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  -- Argue by cases: some event `D_{j,i}` holds, or none does.
  by_cases hbad : P.Bad δ s T p i c.z c.f
  · -- Some `D_{j,i}` holds: the state before the round is `1`, and the event is empty.
    refine (prob_le_of_subset ∅ fun α hα => ?_).trans ?_
    · -- An `α` in the event would have a `w` whose extracted message has state `0`.
      obtain ⟨w, hw, -⟩ := hα
      exact absurd (Or.inl hbad) hw
    · -- The probability `0` is at most the error, which is not negative.
      rw [card_empty, Nat.cast_zero, zero_div]
      exact P.errors_succ_nonneg T p η hT hp i hi
  · -- No `D_{j,i}` holds. The set `B₁` of the DEEP-MCA-bad challenges of the constraint of the
    -- round, and the set `B₂` of the challenges after which some `D_{j,i+1}` holds.
    set B₁ := (P.code (i + 1)).deepBadChallenges (halfW false c.f) (halfW true c.f)
      (P.δAt δ s (i + 1)) s (P.cttOf i c fm) with hB₁
    set B₂ := univ.filter fun α : F => P.Bad δ s T p (i + 1) c.z (foldW α c.f) with hB₂
    -- The event is contained in `B₁ ∪ B₂`.
    refine (prob_le_of_subset (B₁ ∪ B₂) fun α hα => ?_).trans ?_
    · -- Let `α` be in the event, with `w`: the state after `α` is `1` in one of two ways.
      obtain ⟨w, hw, hb | hg⟩ := hα
      · -- Some `D_{j,i+1}` holds after `α`: then `α ∈ B₂`.
        exact mem_union_right _ (mem_filter.mpr ⟨mem_univ α, hb⟩)
      · -- The second part of the state holds for `w`: then `α ∈ B₁`.
        refine mem_union_left _ (mem_filter.mpr ⟨mem_univ α, ?_⟩)
        -- Otherwise the extracted message would have state `1` before the round (`good_extr`,
        -- and then `hG₀`).
        by_contra hnd
        obtain ⟨h1, h2, h3, h4⟩ :=
          P.good_extr δ s hδ i hi c bprev fm α w (e α w) (he α w) hnd hg
        exact hw (Or.inr (hG₀ _ h1 h2 h3 h4))
    · -- `|B₁| ≤ T (i + 1) - 1`, because the event `E_{i+1} = D_{i+1,i}` does not hold:
      have hE : ¬ P.EvE δ s T i c.z c.f := fun hE => hbad ⟨i + 1, 0, rfl, hi, hE⟩
      -- if `|B₁| ≥ T (i + 1)`, the constraint of the round would witness the event
      -- (`le_maxDeepBad_iff`: `t ≤ |A_z|` exactly when some constraint with the sample `z` has
      -- at least `t` DEEP-MCA-bad challenges).
      have hlt : B₁.card < T (i + 1) := by
        by_contra hge
        exact hE (((P.code (i + 1)).le_maxDeepBad_iff (halfW false c.f) (halfW true c.f)
          (P.δAt δ s (i + 1)) s c.z (T (i + 1))).mpr
            ⟨P.cttOf i c fm, rfl, not_lt.mp hge⟩)
      have hc1 : (B₁.card : ℝ) + 1 ≤ T (i + 1) := by exact_mod_cast hlt
      -- `|B₂| ≤ ∑_j (⌈p_j |F|⌉ - 1)`, because no `D_{j,i}` holds (the bound (e:beep_few)).
      have hc2 : (B₂.card : ℝ) ≤ ∑ j ∈ Icc (i + 2) P.r, ((⌈p j * Fintype.card F⌉₊ : ℝ) - 1) :=
        P.card_Bad_next_le δ s T p i c.z c.f hbad
      -- The union bound: `|B₁ ∪ B₂| ≤ |B₁| + |B₂|`.
      have hc3 : ((B₁ ∪ B₂).card : ℝ) ≤ B₁.card + B₂.card := by
        exact_mod_cast card_union_le B₁ B₂
      -- The goal, with the error of round `i + 1` written out; put it over the denominator
      -- `|F|` and compare the numerators.
      show ((B₁ ∪ B₂).card : ℝ) / Fintype.card F ≤ ((T (i + 1) : ℝ) - 1) / Fintype.card F +
        ∑ j ∈ Icc (i + 2) P.r, ((⌈p j * Fintype.card F⌉₊ : ℝ) - 1) / Fintype.card F
      rw [← Finset.sum_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ hqF.le
      linarith

/-- **The error of the fold rounds, when the claim has the vector `b_i` at every level:**
`fold_round_le` with the conditions `GoodPin` before and after the round and the vector `b_i` of
the claim in the link check. -/
theorem foldPin_round_le (hδ : 0 ≤ δ) (hT : ∀ j, 1 ≤ j → j ≤ P.r → 1 ≤ T j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) (i : ℕ) (hi : i < P.r) (c : P.Claim i)
    (fm : P.FoldMsg (i + 1)) (e : F → (Row P.r (i + 1) × κ → F) → (Row P.r i × κ → F))
    (he : ∀ α w, P.FoldExtracts δ s i c fm α w (e α w)) :
    prob (fun α : F => ∃ w : Row P.r (i + 1) × κ → F,
        ¬ (P.Bad δ s T p i c.z c.f ∨ P.GoodPin δ s i c (e α w)) ∧
          (P.Bad δ s T p (i + 1) c.z (foldW α c.f) ∨
            P.GoodPin δ s (i + 1) (c.step c.b fm α) w)) ≤
      P.errors η T p (i + 1) := by
  -- The four conditions of `good_extr` are `GoodPin` before the round, and `GoodPin` after the
  -- round implies `Good`: the event is contained in the one of `fold_round_le`.
  refine le_trans (prob_mono ?_) (P.fold_round_le δ s T p η hδ hT hp i hi c c.b fm e he
    (P.GoodPin δ s i c) fun w' h1 h2 h3 h4 => ⟨h1, h2, h3, h4⟩)
  rintro α ⟨w, hnot, hb | hg⟩
  · exact ⟨w, hnot, Or.inl hb⟩
  · exact ⟨w, hnot, Or.inr ⟨hg.1, hg.2.1, fun _ => hg.2.2.1, hg.2.2.2⟩⟩

/-- The linear constraints of the output of a claim say `⟨w, v_i⟩ = μ_i` and
`φ^(i)_z(w) = b_i`. -/
theorem output_iff (i : ℕ) (c : P.Claim i) (w : Row P.r i × κ → F) :
    (∀ cc ∈ c.output.1, w ⬝ᵥ cc.2 = cc.1) ↔ (w ⬝ᵥ c.v = c.μ ∧ P.φ i c.z w = c.b) := by
  constructor
  · -- If `w` satisfies every constraint of the list: the first one is `⟨w, v_i⟩ = μ_i`,
    intro h
    refine ⟨h (c.μ, c.v) List.mem_cons_self, ?_⟩
    -- and the constraint of the row `n` is entry `n` of `φ^(i)_z(w) = b_i` (`dot_evaderRow`).
    funext n
    rw [← P.dot_evaderRow]
    exact h (c.b n, P.evaderRow i c.z n)
      (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨n, rfl⟩))
  · -- Conversely, a constraint `cc` of the list is the first one or the one of some row `n`.
    rintro ⟨h1, h2⟩ cc hcc
    rcases List.mem_cons.mp hcc with rfl | hcc
    · exact h1
    · obtain ⟨n, rfl⟩ := List.mem_ofFn.mp hcc
      rw [P.dot_evaderRow, h2]

/-- **The conditions after the last challenge are Condition 3 of Definition 2.11.** For a claim
`c` of level `r`, the conditions `GoodPin` hold for `w` exactly when the verifier, which outputs
the output of `c` if the checks pass and rejects otherwise, accepts and its output, with `w`, is
in the relation `R^δ_C`. -/
theorem goodPin_last_iff (c : P.Claim P.r) (w : Row P.r P.r × κ → F) :
    P.GoodPin δ s P.r c w ↔
      ∃ out : List (F × (Row P.r P.r × κ → F)) × (ι → Row P.r P.r → F),
        (if c.ok then some c.output else none) = some out ∧
          (out.1, out.2, w) ∈ relRelaxed (P.code P.r) δ := by
  -- The linear constraints of the output say `⟨w, v_r⟩ = μ_r` and `φ^(r)_z(w) = b_r`.
  have hout := P.output_iff P.r c w
  constructor
  · -- From the conditions to the verifier's output: the output of the claim is the verifier's
    -- output, and `w` satisfies its linear constraints.
    rintro ⟨hok, hdot, hφ, hdist⟩
    refine ⟨c.output, ?_, ?_, hout.mpr ⟨hdot, hφ⟩⟩
    · -- The checks pass, so the verifier outputs the output of the claim.
      exact ite_eq_left hok
    · -- `δ_r = δ`.
      rw [P.δAt_last] at hdist
      exact hdist
  · -- From the verifier's output to the conditions.
    rintro ⟨out, hv', hd, hcs⟩
    -- The verifier accepted, so the checks pass (otherwise it outputs `none`),
    have hok : c.ok := by
      by_contra hno
      rw [ite_eq_right hno] at hv'
      exact Option.some_ne_none out hv'.symm
    -- and its output is the output of the claim.
    rw [ite_eq_left hok] at hv'
    have hout' : c.output = out := Option.some.inj hv'
    subst hout'
    -- So `w` satisfies the linear claim and the evader claim, and the conditions hold, with
    -- `δ_r = δ`.
    obtain ⟨h1, h2⟩ := hout.mp hcs
    refine ⟨hok, h1, h2, ?_⟩
    rw [P.δAt_last]
    exact hd

/-- **Condition 3 of Definition 2.11** for the state function: on a full transcript the state is
`1` exactly when the verifier accepts and its output, with `w`, is in the relation `R^δ_C`. -/
theorem stateAt_full (hr : 1 ≤ P.r) (inp : F × (Row P.r 0 × κ → F)) (f : ι → Row P.r 0 → F)
    (tr : Transcript P.Msg (Chal F Z) (P.r + 1)) (w : Row P.r P.r × κ → F) :
    P.stateAt δ s T p (P.r + 1) inp f tr w ↔
      ∃ out : List (F × (Row P.r P.r × κ → F)) × (ι → Row P.r P.r → F),
        P.verifier inp f tr = some out ∧ (out.1, out.2, w) ∈ relRelaxed (P.code P.r) δ := by
  -- The claim after the last challenge. The verifier outputs the output of this claim if the
  -- checks pass, so the right-hand side is the one of `goodPin_last_iff`.
  set c := P.claim inp.1 inp.2 f P.r tr with hc
  refine Iff.trans ?_ (P.goodPin_last_iff δ s c w)
  constructor
  · -- The state is `1` in one of two ways.
    rintro (hb | ⟨hok, hdot, hφ, hdist⟩)
    · -- Not through an event `D_{j,r}`: there is none.
      exact absurd hb (P.not_Bad_last δ s T p c.z c.f)
    · -- Through its second part, which has the evader claim because `r ≠ 0`.
      exact ⟨hok, hdot, hφ (by omega), hdist⟩
  · -- Conversely, the conditions `GoodPin` are the second part of the state.
    rintro ⟨hok, hdot, hφ, hdist⟩
    exact Or.inr ⟨hok, hdot, fun _ => hφ, hdist⟩

/-- **The knowledge state function of the proof** (Definition 2.11). A message of the prover does
not change the state. -/
def kstate (hr : 1 ≤ P.r) : KState P.beep P.StateWit (P.relInRelaxed (P.δAt δ s 0))
    (relRelaxed (P.code P.r) δ) where
  atProver := P.stateAt δ s T p
  -- After a message of the prover, the state is the state of the transcript before it.
  atVerifier := fun j inp f tr _ w => P.stateAt δ s T p j inp f tr w
  -- Condition 1 holds by the definition of `stateAt` at `0`,
  empty := fun _ _ _ => Iff.rfl
  -- Condition 2 because the state does not change,
  prover_moves := fun _ _ _ _ _ _ _ h => h
  -- and Condition 3 is `stateAt_full`.
  full := fun inp f tr w => P.stateAt_full δ s T p hr inp f tr w

/-- The extractor `extAt` solves the system of the paper's proof (`IsExtractor`). -/
theorem isExtractor_extAt : P.IsExtractor δ s (P.extAt s) :=
  -- In the round of `z` it is the identity, and in the fold rounds it is `extr`.
  ⟨fun _ _ _ _ _ _ => rfl, fun i hi inp f tr msg α w =>
    P.foldExtracts_extr δ s i hi (P.claim inp.1 inp.2 f i tr) (P.foldMsg i msg) α w⟩

/-- **The condition of Definition 2.12, for thresholds `T_j` and bounds `η_j` on the events
`E_j`,** for the state function of the proof and for every extractor that solves the system of
the proof. The two parts of Theorem 4.6 are the cases in which Theorem 3.4 gives the bounds. -/
theorem rbr_core (hr : 1 ≤ P.r) (hδ : 0 ≤ δ) (hT : ∀ j, 1 ≤ j → j ≤ P.r → 1 ≤ T j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j)
    (hE : ∀ i, i < P.r → ∀ g : ι → Row P.r i → F,
      prob (fun z => P.EvE δ s T i z g) ≤ η (i + 1))
    (ext : P.beep.Extractor P.StateWit) (hext : P.IsExtractor δ s ext) :
    P.beep.RBRErrors (P.kstate δ s T p hr) ext (P.errors η T p) := by
  -- The error of each round `j`, for every instance, oracle, transcript `tr` and message `msg`
  -- of the prover. By cases: round `0`, or a round `i + 1`.
  intro j hj inp f tr msg
  cases j with
  | zero =>
    -- Round 1, in which the verifier sends `z`.
    show prob (fun z : Z => ∃ w : Row P.r 0 × κ → F,
      ¬ P.stateAt δ s T p 0 inp f tr (ext 0 inp f tr msg z w) ∧
        P.stateAt δ s T p 1 inp f (tr, msg, z) w) ≤ _
    -- The event implies that some `D_{j,0}(z)` holds, which has probability at most `κ_sample`.
    refine le_trans (prob_mono ?_) (P.prob_Bad_zero_le δ s T p η hp hE f)
    rintro z ⟨w, hnot, hb | hg⟩
    · -- Some `D_{j,0}(z)` holds.
      exact hb
    · -- Otherwise the extractor returns `w`, which is a witness for the relation `R^{δ_0}`, and
      -- the state was already `1`: the instance has the one linear constraint `(μ, v)`, which
      -- `w` satisfies.
      have hw0 : ext 0 inp f tr msg z w = w := hext.1 inp f tr msg z w
      refine absurd ((congrArg (P.stateAt δ s T p 0 inp f tr) hw0).mpr
        ⟨hg.2.2.2, fun cc hcc => ?_⟩) hnot
      rw [List.mem_singleton.mp hcc]
      exact hg.2.1
  | succ i =>
    -- The fold to level `i + 1`, where `i < r` because the round `i + 1` is below `r + 1`.
    have hi : i < P.r := by
      have h : i + 1 < P.r + 1 := hj
      omega
    -- This is `fold_round_le` for the claim of the transcript, the vector of the link check and
    -- the fold part of the message, and the extractor in this round. The second part of the
    -- state before the round is `Good`, whose evader claim is asked for `i ≠ 0` only; then the
    -- vector of the link check is the `b_i` of the claim (`prevB_of_ne_zero`).
    exact P.fold_round_le δ s T p η hδ hT hp i hi (P.claim inp.1 inp.2 f i tr)
      (P.prevB i (P.claim inp.1 inp.2 f i tr) msg) (P.foldMsg i msg)
      (fun α w => ext (i + 1) inp f tr msg α w) (fun α w => hext.2 i hi inp f tr msg α w)
      (P.Good δ s i (P.claim inp.1 inp.2 f i tr))
      (fun w' h1 h2 h3 h4 =>
        ⟨h1, h2, fun hi0 => h3.trans (P.prevB_of_ne_zero i hi0 _ msg), h4⟩)

end Setup

end BEEP.IOR

namespace BEEP.IOR

open Classical

/-! ### Rounds 2 and 3: the batching of linear claims and the queries

The statements of this part are about a family of linear claims on a message, indexed by any
finite type `β`, and about a code `Ĉ` given by a linear encoding map. In `prob_batch_le` the way
of deciding whether two indices of `β` are equal is an argument (`[DecidableEq β]`), so that the
statement applies to the verifier's messages as `BEEP/IOR/Defs.lean` forms them. -/

section Batching

-- `F` is a finite field, `K` indexes a message, `β` indexes a family of linear claims, and `ιh`
-- is the set of the positions of the code `Ĉ`.
variable {F K β ιh : Type} [Field F] [Fintype F] [Fintype K] [Fintype β]

/-- For a combination of linear claims, the difference of the two sides is the combination of the
differences: `⟨w, v_0⟩ - μ_0 = ∑_b γ_b (⟨w, v_b⟩ - μ_b)`. -/
theorem dot_batch_sub (cl : β → F × (K → F)) (γ : β → F) (w : K → F) :
    w ⬝ᵥ (batch cl γ).2 - (batch cl γ).1 = ∑ b, γ b * (w ⬝ᵥ (cl b).2 - (cl b).1) := by
  -- The inner product is linear in its second argument (`dotProduct_sum`, `dotProduct_smul`);
  -- then distribute the products and the sums.
  unfold batch
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]

/-- A message that satisfies every linear claim satisfies their combination. -/
theorem dot_batch (cl : β → F × (K → F)) (γ : β → F) (w : K → F)
    (h : ∀ b, w ⬝ᵥ (cl b).2 = (cl b).1) : w ⬝ᵥ (batch cl γ).2 = (batch cl γ).1 := by
  -- Every difference is `0`, so their combination is `0`.
  rw [← sub_eq_zero, dot_batch_sub]
  exact Finset.sum_eq_zero fun b _ => by rw [h b, sub_self, mul_zero]

/-- **The error of the batching:** a message that does not satisfy one of the linear claims
satisfies their combination with probability at most `1/|F|` over the coefficients `γ`. -/
theorem prob_batch_le [DecidableEq β] (cl : β → F × (K → F)) (w : K → F)
    (h : ∃ b, w ⬝ᵥ (cl b).2 ≠ (cl b).1) :
    prob (fun γ : β → F => w ⬝ᵥ (batch cl γ).2 = (batch cl γ).1) ≤ 1 / Fintype.card F := by
  obtain ⟨b₀, hb₀⟩ := h
  have hqF : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  -- `d b` is the difference of the two sides of the claim `b` (the paper's vector `d`), and
  -- `d b₀ ≠ 0`.
  set d : β → F := fun b => w ⬝ᵥ (cl b).2 - (cl b).1 with hd
  have hd₀ : d b₀ ≠ 0 := sub_ne_zero.mpr hb₀
  -- The set `S` of the `γ` of the event. They satisfy `∑_b γ_b d_b = 0` (`dot_batch_sub`).
  set S := univ.filter fun γ : β → F => w ⬝ᵥ (batch cl γ).2 = (batch cl γ).1 with hS
  have hSmem : ∀ γ ∈ S, ∑ b, γ b * d b = 0 := by
    intro γ hγ
    rw [← dot_batch_sub, sub_eq_zero]
    exact (mem_filter.mp hγ).2
  -- Adding `c` to the coefficient of `b₀` adds `c · d b₀` to the sum.
  have hshift : ∀ (γ : β → F) (c : F),
      ∑ b, (γ + c • Pi.single b₀ (1 : F) : β → F) b * d b = ∑ b, γ b * d b + c * d b₀ := by
    intro γ c
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
    congr 1
    -- Only the term of `b₀` is not zero in the second sum (`Finset.sum_eq_single`).
    rw [Finset.sum_eq_single b₀]
    · simp
    · intro b _ hb
      simp [hb]
    · intro hb
      exact absurd (mem_univ b₀) hb
  -- So the map `(γ, c) ↦ γ + c · e_{b₀}` is injective on `S × F`: the sum of the image is
  -- `c · d b₀`, which gives `c` back because `d b₀ ≠ 0`, and then `γ`. Hence
  -- `|S| · |F| ≤ |F^β|` (`card_le_card_of_injOn`).
  have hinj : (S ×ˢ (univ : Finset F)).card ≤ (univ : Finset (β → F)).card := by
    refine card_le_card_of_injOn (fun x => x.1 + x.2 • Pi.single b₀ (1 : F))
      (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
    rintro ⟨γ, c⟩ hx ⟨γ', c'⟩ hx' heq
    have hγ : γ ∈ S := (mem_product.mp (mem_coe.mp hx)).1
    have hγ' : γ' ∈ S := (mem_product.mp (mem_coe.mp hx')).1
    have heq' : γ + c • Pi.single b₀ (1 : F) = γ' + c' • Pi.single b₀ (1 : F) := heq
    -- Take the sum `∑_b (·)_b d_b` of both sides.
    have h1 : ∑ b, (γ + c • Pi.single b₀ (1 : F) : β → F) b * d b =
        ∑ b, (γ' + c' • Pi.single b₀ (1 : F) : β → F) b * d b := by rw [heq']
    rw [hshift, hshift, hSmem γ hγ, hSmem γ' hγ', zero_add, zero_add] at h1
    have hc : c = c' := mul_right_cancel₀ hd₀ h1
    rw [hc] at heq'
    rw [add_right_cancel heq', hc]
  rw [card_product, card_univ, card_univ] at hinj
  -- The probability is `|S| / |F^β|`: divide by `|F^β|` and by `|F|`, which are positive.
  have hpos : (0 : ℝ) < Fintype.card (β → F) := by exact_mod_cast Fintype.card_pos
  show (S.card : ℝ) / Fintype.card (β → F) ≤ 1 / Fintype.card F
  rw [div_le_div_iff₀ hpos hqF, one_mul]
  exact_mod_cast hinj

/-- `⟨w, row x of M_Ĉ⟩` is entry `x` of the codeword of `w`. -/
theorem dot_encRow (enc : (K → F) →ₗ[F] (ιh → F)) (w : K → F) (x : ιh) :
    w ⬝ᵥ encRow enc x = enc w x := by
  -- The unit vectors, in the form in which Mathlib's statement below has them.
  have hsingle : ∀ k : K, (Pi.single k (1 : F) : K → F) = fun k' => if k = k' then 1 else 0 := by
    intro k
    funext k'
    simp [Pi.single_apply, eq_comm]
  -- A linear map is determined by its values on the unit vectors
  -- (`LinearMap.pi_apply_eq_sum_univ`); take entry `x`.
  unfold dotProduct encRow
  rw [LinearMap.pi_apply_eq_sum_univ enc w, Finset.sum_apply]
  -- The two sums are equal term by term.
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hsingle k]
  rfl

/-- The probability that `Q` uniform and independent positions are all in a set `A` is
`(|A| / n̂)^Q`. -/
theorem prob_forall_mem [Fintype ιh] (Q : ℕ) (A : Finset ιh) :
    prob (fun x : Fin Q → ιh => ∀ q, x q ∈ A) = ((A.card : ℝ) / Fintype.card ιh) ^ Q := by
  -- The tuples of the event are the tuples of elements of `A` (`Fintype.piFinset`); there are
  -- `|A|^Q` of them, out of `n̂^Q` tuples.
  have h : (univ.filter fun x : Fin Q → ιh => ∀ q, x q ∈ A) = Fintype.piFinset fun _ => A := by
    ext x
    simp [Fintype.mem_piFinset]
  rw [prob_eq_card, h, Fintype.card_piFinset, Finset.prod_const, card_univ, Fintype.card_fin,
    Fintype.card_fun, Fintype.card_fin]
  push_cast
  rw [div_pow]

/-- **The error of the queries:** if `δ̂ < Δ(g, c)`, then `Q` uniform and independent positions
are all positions where `g` and `c` agree with probability at most `(1 - δ̂)^Q`. -/
theorem prob_query_le [Fintype ιh] [Nonempty ιh] (Q : ℕ) (g c : ιh → F) {δh : ℝ}
    (hfar : δh < Scalar.relDist g c) :
    prob (fun x : Fin Q → ιh => ∀ q, g (x q) = c (x q)) ≤ (1 - δh) ^ Q := by
  have hn : (0 : ℝ) < Fintype.card ιh := by exact_mod_cast Fintype.card_pos
  -- The set `A` of the positions where the two words agree; the event says that every query is
  -- in `A`, which has probability `(|A| / n̂)^Q`.
  set A := univ.filter fun y : ιh => g y = c y with hA
  have hle : prob (fun x : Fin Q → ιh => ∀ q, g (x q) = c (x q)) ≤
      prob (fun x : Fin Q → ιh => ∀ q, x q ∈ A) :=
    prob_mono fun x hx q => mem_filter.mpr ⟨mem_univ _, hx q⟩
  refine hle.trans ?_
  rw [prob_forall_mem]
  -- It remains to see that `|A| / n̂ ≤ 1 - δ̂`.
  refine pow_le_pow_left₀ (by positivity) ?_ Q
  -- The positions where the words agree and those where they differ add up to `n̂`,
  have hsum : A.card + (univ.filter fun y : ιh => ¬ g y = c y).card = Fintype.card ιh := by
    rw [hA, card_filter_add_card_filter_not]
    rfl
  have hsum' : (A.card : ℝ) + (univ.filter fun y : ιh => ¬ g y = c y).card =
      Fintype.card ιh := by exact_mod_cast hsum
  -- and there are more than `δ̂ n̂` positions where they differ.
  have hfar' := hfar
  unfold Scalar.relDist at hfar'
  rw [lt_div_iff₀ hn] at hfar'
  rw [div_le_iff₀ hn]
  linarith

end Batching

end BEEP.IOR

namespace BEEP.IOR

open Classical

namespace Setup

-- The setting of Section 4.1.
variable {F κ ι Z : Type} [Field F] [Fintype F] [Fintype κ] [Fintype ι] [Fintype Z] [Nonempty Z]

/-! ### Rounds 1, 2 and 3 of the forms with Round 3

The three statements of this part are the errors of the rounds before the folds, for the forms of
Construction 4.3 with Round 3. They are stated for a word `f` of level `0`, a sample `z` and a
vector `b₀`, without reference to a protocol, and the two forms use them. -/

section BeforeFolds

-- The data of Section 4.1 and the parameters of the proof, as in the part on the events.
variable (P : Setup F κ ι Z) (δ : ℝ) (s : ℕ) (T : ℕ → ℕ) (p η : ℕ → ℝ)

/-- **The error of Round 1:** the probability over `z` that some `D_{j,0}(z)` holds or `G(z)`
holds is at most `κ_pin + κ_sample`. -/
theorem sample_round_le (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j)
    (hE : ∀ i, i < P.r → ∀ g : ι → Row P.r i → F,
      prob (fun z => P.EvE δ s T i z g) ≤ η (i + 1))
    {L₀ : ℕ} {ε₀ : ℝ} (hL₀ : (P.code 0).ListDecodable (P.δAt δ s 0) L₀)
    (hε₀ : (P.code 0).IsErrorBound ε₀) (f : ι → Row P.r 0 → F) :
    prob (fun z => P.Bad δ s T p 0 z f ∨ P.Pin (P.δAt δ s 0) z f) ≤
      (L₀ : ℝ) ^ 2 * ε₀ / 2 + P.errors η T p 0 := by
  -- The union bound, with the bounds (e:beep_markov), summed over `j`, and (e:beep_pin).
  rw [add_comm]
  exact (prob_or_le _ _).trans
    (add_le_add (P.prob_Bad_zero_le δ s T p η hp hE f) (P.prob_Pin_le hL₀ hε₀ f))

/-- **The error of Round 3.** Let `G(z)` not hold for the word `f`, and let `cl` be a family of
linear claims. The probability over `γ` that some message `w` is close to `f`, has the value `b₀`
under `φ^(0)_z` and satisfies the combination of the claims with `γ`, while it does not satisfy
one of the claims, is at most `κ_batch = 1/|F|`. -/
theorem batch_round_le {β : Type} [Fintype β] [DecidableEq β]
    (cl : β → F × (Row P.r 0 × κ → F)) {δ₀ : ℝ} (z : Z) (f : ι → Row P.r 0 → F)
    (b₀ : Fin (P.m 0) → F) (hpin : ¬ P.Pin δ₀ z f) :
    prob (fun γ : β → F => ∃ w : Row P.r 0 × κ → F,
        (∃ b, w ⬝ᵥ (cl b).2 ≠ (cl b).1) ∧ w ⬝ᵥ (batch cl γ).2 = (batch cl γ).1 ∧
          P.φ 0 z w = b₀ ∧ Scalar.relDist f ((P.code 0).enc w) ≤ δ₀) ≤
      1 / Fintype.card F := by
  -- Argue by cases: some message `w₀` is close to `f`, has the value `b₀` and does not satisfy
  -- one of the claims, or there is no such message.
  by_cases hex : ∃ w₀ : Row P.r 0 × κ → F, (∃ b, w₀ ⬝ᵥ (cl b).2 ≠ (cl b).1) ∧
      P.φ 0 z w₀ = b₀ ∧ Scalar.relDist f ((P.code 0).enc w₀) ≤ δ₀
  · obtain ⟨w₀, hne₀, hφ₀, hd₀⟩ := hex
    -- The event implies that `w₀` satisfies the combination, which has probability at most
    -- `1/|F|` (`prob_batch_le`).
    refine le_trans (prob_mono ?_) (prob_batch_le cl w₀ hne₀)
    rintro γ ⟨w, -, hdot, hφ, hd⟩
    -- A message `w` of the event is `w₀`: otherwise the two would be distinct messages that are
    -- close to `f` with the same value, and `G(z)` would hold.
    have hw : w = w₀ := by
      by_contra hne
      exact hpin ⟨w, w₀, hne, hd, hd₀, hφ.trans hφ₀.symm⟩
    rw [← hw]
    exact hdot
  · -- No such message: the event is empty, and its probability `0` is at most `1/|F|`.
    refine (prob_le_of_subset ∅ fun γ hγ => ?_).trans ?_
    · obtain ⟨w, hne, -, hφ, hd⟩ := hγ
      exact absurd ⟨w, hne, hφ, hd⟩ hex
    · rw [card_empty, Nat.cast_zero, zero_div]
      positivity

/-- **The error of Round 2.** Let `G(z)` not hold for the word `f`, and let `δ̂ ≤ 1`. The
probability over the queries `x_1, ..., x_Q` that some message `w` is close to `f`, has the value
`b₀` under `φ^(0)_z` and has a codeword in `Ĉ` that agrees with `ĝ` at every query, while this
codeword is not `δ̂`-close to `ĝ`, is at most `κ_query = (1 - δ̂)^Q`. -/
theorem query_round_le {ιh : Type} [Fintype ιh] [Nonempty ιh]
    (encHat : (Row P.r 0 × κ → F) →ₗ[F] (ιh → F)) (Q : ℕ) (gHat : ιh → F) {δ₀ δh : ℝ}
    (hδh : δh ≤ 1) (z : Z) (f : ι → Row P.r 0 → F) (b₀ : Fin (P.m 0) → F)
    (hpin : ¬ P.Pin δ₀ z f) :
    prob (fun x : Fin Q → ιh => ∃ w : Row P.r 0 × κ → F,
        δh < Scalar.relDist gHat (encHat w) ∧ (∀ q, gHat (x q) = encHat w (x q)) ∧
          P.φ 0 z w = b₀ ∧ Scalar.relDist f ((P.code 0).enc w) ≤ δ₀) ≤ (1 - δh) ^ Q := by
  -- Argue by cases: some message `w₀` is close to `f`, has the value `b₀`, and its codeword in
  -- `Ĉ` is not `δ̂`-close to `ĝ`; or there is no such message.
  by_cases hex : ∃ w₀ : Row P.r 0 × κ → F, δh < Scalar.relDist gHat (encHat w₀) ∧
      P.φ 0 z w₀ = b₀ ∧ Scalar.relDist f ((P.code 0).enc w₀) ≤ δ₀
  · obtain ⟨w₀, hfar, hφ₀, hd₀⟩ := hex
    -- The event implies that the codeword of `w₀` agrees with `ĝ` at every query, which has
    -- probability at most `(1 - δ̂)^Q` (`prob_query_le`).
    refine le_trans (prob_mono ?_) (prob_query_le Q gHat (encHat w₀) hfar)
    rintro x ⟨w, -, hq, hφ, hd⟩
    -- A message `w` of the event is `w₀`, because `G(z)` does not hold.
    have hw : w = w₀ := by
      by_contra hne
      exact hpin ⟨w, w₀, hne, hd, hd₀, hφ.trans hφ₀.symm⟩
    rw [← hw]
    exact hq
  · -- No such message: the event is empty, and `(1 - δ̂)^Q ≥ 0` because `δ̂ ≤ 1`.
    refine (prob_le_of_subset ∅ fun x hx => ?_).trans ?_
    · obtain ⟨w, hfar, -, hφ, hd⟩ := hx
      exact absurd ⟨w, hfar, hφ, hd⟩ hex
    · rw [card_empty, Nat.cast_zero, zero_div]
      exact pow_nonneg (by linarith) Q

end BeforeFolds

/-! ### The form without a new oracle: the state function, the extractor and Definition 2.12 -/

section FormBatch

/-- **The knowledge state function of the form without a new oracle,** on the transcripts of
whole rounds. Before the first round it is the relation `R^{δ_0}`. After `z` it is "`D_{j,0}(z)`
for some `j`, or `G(z)`, or the relation `R^{δ_0}`" (e:beep_state_sample). After `γ` and the
challenges `α_1, …, α_i` it is "`D_{j,i}` for some `j`, or the conditions `GoodPin`"
(e:codeswitch_state for `i = 0`, and e:beep_state). -/
def stateBatch (P : Setup F κ ι Z) (J : ℕ) (δ : ℝ) (s : ℕ) (T : ℕ → ℕ) (p : ℕ → ℝ) :
    (j : ℕ) → (Fin J → F × (Row P.r 0 × κ → F)) → (ι → Row P.r 0 → F) →
      Transcript P.MsgBatch (ChalBatch F Z J) j → P.StateWitBatch j → Prop
  -- The empty transcript.
  | 0, inp, f, _, w => (inp, f, w) ∈ relJRelaxed (P.code 0).enc J (P.δAt δ s 0)
  -- After round `0`: the verifier sent `z`. The two `_` of the pattern are the empty transcript
  -- and the prover's empty message.
  | 1, inp, f, (_, _, z), w =>
    P.Bad δ s T p 0 z f ∨ P.Pin (P.δAt δ s 0) z f ∨
      (inp, f, w) ∈ relJRelaxed (P.code 0).enc J (P.δAt δ s 0)
  -- A transcript of the rounds `0, ..., i + 1`, with its claim after `α_i` (after `γ`, for
  -- `i = 0`).
  | i + 2, inp, f, tr, w =>
    P.Bad δ s T p i (P.claimBatch J inp f i tr).z (P.claimBatch J inp f i tr).f ∨
      P.GoodPin δ s i (P.claimBatch J inp f i tr) w

/-- **The extractor of the form without a new oracle:** the identity in the rounds of `z` and of
`γ`, and `extr` in the fold rounds. -/
def extAtBatch (P : Setup F κ ι Z) (J : ℕ) (s : ℕ) :
    (j : ℕ) → (Fin J → F × (Row P.r 0 × κ → F)) → (ι → Row P.r 0 → F) →
      Transcript P.MsgBatch (ChalBatch F Z J) j → P.MsgBatch j → ChalBatch F Z J j →
        P.StateWitBatch (j + 1) → P.StateWitBatch j
  | 0, _, _, _, _, _, w => w
  | 1, _, _, _, _, _, w => w
  | i + 2, inp, f, tr, msg, α, w => P.extr s i (P.claimBatch J inp f i tr) msg α w

-- The data of Section 4.1 and the parameters of the proof, as in the part on the events.
variable (P : Setup F κ ι Z) (δ : ℝ) (s : ℕ) (T : ℕ → ℕ) (p η : ℕ → ℝ)

/-- **Condition 3 of Definition 2.11** for the state function of the form without a new oracle:
on a full transcript the state is `1` exactly when the verifier accepts and its output, with `w`,
is in the relation `R^δ_C`. -/
theorem stateBatch_full (J : ℕ) (inp : Fin J → F × (Row P.r 0 × κ → F))
    (f : ι → Row P.r 0 → F) (tr : Transcript P.MsgBatch (ChalBatch F Z J) (P.r + 2))
    (w : Row P.r P.r × κ → F) :
    P.stateBatch J δ s T p (P.r + 2) inp f tr w ↔
      ∃ out : List (F × (Row P.r P.r × κ → F)) × (ι → Row P.r P.r → F),
        P.verifierBatch J inp f tr = some out ∧
          (out.1, out.2, w) ∈ relRelaxed (P.code P.r) δ := by
  -- The claim after the last challenge. The verifier outputs the output of this claim if the
  -- checks pass, so the right-hand side is the one of `goodPin_last_iff`.
  set c := P.claimBatch J inp f P.r tr with hc
  refine Iff.trans ?_ (P.goodPin_last_iff δ s c w)
  show (P.Bad δ s T p P.r c.z c.f ∨ P.GoodPin δ s P.r c w) ↔ P.GoodPin δ s P.r c w
  -- There is no event `D_{j,r}`, so the state is its second part.
  exact ⟨fun h => h.elim (fun hb => absurd hb (P.not_Bad_last δ s T p c.z c.f)) id, Or.inr⟩

/-- **The knowledge state function of the form without a new oracle** (Definition 2.11). A
message of the prover does not change the state. -/
def kstateBatch (J : ℕ) : KState (P.beepBatch J) P.StateWitBatch
    (relJRelaxed (P.code 0).enc J (P.δAt δ s 0)) (relRelaxed (P.code P.r) δ) where
  atProver := P.stateBatch J δ s T p
  -- After a message of the prover, the state is the state of the transcript before it.
  atVerifier := fun j inp f tr _ w => P.stateBatch J δ s T p j inp f tr w
  -- Condition 1 holds by the definition of `stateBatch` at `0`,
  empty := fun _ _ _ => Iff.rfl
  -- Condition 2 because the state does not change,
  prover_moves := fun _ _ _ _ _ _ _ h => h
  -- and Condition 3 is `stateBatch_full`.
  full := fun inp f tr w => P.stateBatch_full δ s T p J inp f tr w

/-- The extractor `extAtBatch` solves the system of the paper's proof (`IsExtractorBatch`). -/
theorem isExtractorBatch_extAtBatch (J : ℕ) : P.IsExtractorBatch J δ s (P.extAtBatch J s) :=
  -- In the rounds of `z` and of `γ` it is the identity, and in the fold rounds it is `extr`.
  ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun i hi inp f tr msg α w =>
    P.foldExtracts_extr δ s i hi (P.claimBatch J inp f i tr) msg α w⟩

/-- **The condition of Definition 2.12 for the form without a new oracle,** for thresholds `T_j`
and bounds `η_j` on the events `E_j`, a list size `L₀` of `C_0` at `δ_0` and an error bound `ε₀`
of the zero evader of level `0`, for the state function above and for every extractor that
solves the system of the proof. -/
theorem rbrBatch_core (J : ℕ) (hδ : 0 ≤ δ) (hT : ∀ j, 1 ≤ j → j ≤ P.r → 1 ≤ T j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j)
    (hE : ∀ i, i < P.r → ∀ g : ι → Row P.r i → F,
      prob (fun z => P.EvE δ s T i z g) ≤ η (i + 1))
    {L₀ : ℕ} {ε₀ : ℝ} (hL₀ : (P.code 0).ListDecodable (P.δAt δ s 0) L₀)
    (hε₀ : (P.code 0).IsErrorBound ε₀)
    (ext : (P.beepBatch J).Extractor P.StateWitBatch) (hext : P.IsExtractorBatch J δ s ext) :
    (P.beepBatch J).RBRErrors (P.kstateBatch δ s T p J) ext (P.errorsBatch L₀ ε₀ η T p) := by
  -- The error of each round `j`, for every instance, oracle, transcript `tr` and message `msg`
  -- of the prover. By cases: round `0`, round `1`, or a round `i + 2`.
  intro j hj inp f tr msg
  cases j with
  | zero =>
    -- Round 1 of the paper, in which the verifier sends `z`.
    show prob (fun z : Z => ∃ w : Row P.r 0 × κ → F,
      ¬ P.stateBatch J δ s T p 0 inp f tr (ext 0 inp f tr msg z w) ∧
        P.stateBatch J δ s T p 1 inp f (tr, msg, z) w) ≤
      (L₀ : ℝ) ^ 2 * ε₀ / 2 + P.errors η T p 0
    -- The event implies that some `D_{j,0}(z)` holds or `G(z)` holds (`sample_round_le`).
    refine le_trans (prob_mono ?_) (P.sample_round_le δ s T p η hp hE hL₀ hε₀ f)
    rintro z ⟨w, hnot, hb | hpin | hrel⟩
    · exact Or.inl hb
    · exact Or.inr hpin
    · -- Otherwise the extractor returns `w`, which is a witness for the relation `R^{δ_0}`:
      -- the state was already `1`.
      have hw0 : ext 0 inp f tr msg z w = w := hext.1 inp f tr msg z w
      exact absurd ((congrArg (P.stateBatch J δ s T p 0 inp f tr) hw0).mpr hrel) hnot
  | succ j =>
    cases j with
    | zero =>
      -- Round 3 of the paper, in which the prover sends `b_0` (`msg`) and the verifier sends
      -- `γ`. The transcript of round `0` is taken apart: `u` is the empty transcript, `m₀` the
      -- prover's empty message and `z` the sample. From here on `tr` is the name of the triple.
      obtain ⟨u, m₀, z⟩ := tr
      set tr : Transcript (P.beepBatch J).Msg (P.beepBatch J).Chal 1 := (u, m₀, z)
      show prob (fun γ : Fin J → F => ∃ w : Row P.r 0 × κ → F,
        ¬ P.stateBatch J δ s T p 1 inp f tr (ext 1 inp f tr msg γ w) ∧
          P.stateBatch J δ s T p 2 inp f (tr, msg, γ) w) ≤ 1 / Fintype.card F
      -- Argue by cases: some `D_{j,0}(z)` or `G(z)` holds, or none does.
      by_cases hbad : P.Bad δ s T p 0 z f ∨ P.Pin (P.δAt δ s 0) z f
      · -- Then the state before the round is `1` for every witness, and the event is empty.
        refine (prob_le_of_subset ∅ fun γ hγ => ?_).trans ?_
        · obtain ⟨w, hw, -⟩ := hγ
          exact absurd (hbad.elim Or.inl fun h => Or.inr (Or.inl h)) hw
        · rw [card_empty, Nat.cast_zero, zero_div]
          positivity
      · have hnb : ¬ P.Bad δ s T p 0 z f := fun h => hbad (Or.inl h)
        have hnp : ¬ P.Pin (P.δAt δ s 0) z f := fun h => hbad (Or.inr h)
        -- The event implies the one of `batch_round_le`, for the linear constraints of the
        -- instance.
        refine le_trans (prob_mono ?_) (P.batch_round_le inp z f msg hnp)
        rintro γ ⟨w, hnot, hb | hg⟩
        · -- No `D_{j,0}(z)` holds.
          exact absurd hb hnb
        · -- The conditions after `γ` hold for `w` (`hg`): it satisfies the combination, has the
          -- value `b_0` and is close to `f`. The extractor returns `w`, whose state before the
          -- round is `0` (`hnot'`).
          have hw1 : ext 1 inp f tr msg γ w = w := hext.2.1 inp f tr msg γ w
          have hnot' : ¬ P.stateBatch J δ s T p 1 inp f tr w := fun h =>
            hnot ((congrArg (P.stateBatch J δ s T p 1 inp f tr) hw1).mpr h)
          refine ⟨w, ?_, hg.2.1, hg.2.2.1, hg.2.2.2⟩
          -- So `w` does not satisfy some linear constraint: otherwise it would be a witness for
          -- the relation `R^{δ_0}`, since it is close to `f`.
          by_contra hall
          exact hnot' (Or.inr (Or.inr
            ⟨hg.2.2.2, fun b => not_not.mp fun hb => hall ⟨b, hb⟩⟩))
    | succ i =>
      -- The fold to level `i + 1`, where `i < r` because the round `i + 2` is below `r + 2`.
      have hi : i < P.r := by
        have h : i + 2 < P.r + 2 := hj
        omega
      -- This is `foldPin_round_le` for the claim of the transcript and the extractor in this
      -- round.
      exact P.foldPin_round_le δ s T p η hδ hT hp i hi (P.claimBatch J inp f i tr) msg
        (fun α w => ext (i + 2) inp f tr msg α w) (fun α w => hext.2.2 i hi inp f tr msg α w)

end FormBatch

/-! ### The general form: the state function, the extractor and Definition 2.12 -/

section FormSwitch

/-- **The knowledge state function of the general form,** on the transcripts of whole rounds.
Before the first round it is the relation `R_Ĉ^δ̂`. After `z` it is "`D_{j,0}(z)` for some `j`, or
`G(z)`, or the relation `R_Ĉ^δ̂`" (e:beep_state_sample). After the queries it is "`D_{j,0}(z)` for
some `j`, or `G(z)`, or `w` is close to `f`, has the value `b_0` under `φ^(0)_z` and satisfies
the claims of Round 2" (e:beep_state_query). After `γ` and the challenges `α_1, …, α_i` it is
"`D_{j,i}` for some `j`, or the conditions `GoodPin`" (e:codeswitch_state for `i = 0`, and
e:beep_state). The events are those of the new oracle `f`, the prover's message of round `0`. -/
def stateSwitch (P : Setup F κ ι Z) {ιh : Type} [Fintype ιh]
    (encHat : (Row P.r 0 × κ → F) →ₗ[F] (ιh → F)) (Q J : ℕ) (δ : ℝ) (s : ℕ) (δh : ℝ)
    (T : ℕ → ℕ) (p : ℕ → ℝ) :
    (j : ℕ) → (Fin J → F × (Row P.r 0 × κ → F)) → (ιh → F) →
      Transcript P.MsgSwitch (ChalSwitch F Z ιh Q J) j → P.StateWitSwitch j → Prop
  -- The empty transcript.
  | 0, inp, gHat, _, w => (inp, gHat, w) ∈ relJRelaxed encHat J δh
  -- After round `0`: the prover sent the new oracle `f` and the verifier sent `z`. The `_` of
  -- the pattern is the empty transcript.
  | 1, inp, gHat, (_, f, z), w =>
    P.Bad δ s T p 0 z f ∨ P.Pin (P.δAt δ s 0) z f ∨
      (inp, gHat, w) ∈ relJRelaxed encHat J δh
  -- After round `1`: `f` and `z` are those of round `0`, the prover sent `b₀` (the paper's
  -- `b_0`) and the verifier sent the tuple `x` of the queries.
  | 2, inp, gHat, ((_, f, z), b₀, x), w =>
    P.Bad δ s T p 0 z f ∨ P.Pin (P.δAt δ s 0) z f ∨
      (Scalar.relDist f ((P.code 0).enc w) ≤ P.δAt δ s 0 ∧ P.φ 0 z w = b₀ ∧
        ∀ b, w ⬝ᵥ (switchClaims encHat inp gHat x b).2 =
          (switchClaims encHat inp gHat x b).1)
  -- A transcript of the rounds `0, ..., i + 2`, with its claim after `α_i` (after `γ`, for
  -- `i = 0`).
  | i + 3, inp, gHat, tr, w =>
    P.Bad δ s T p i (P.claimSwitch encHat Q J inp gHat i tr).z
        (P.claimSwitch encHat Q J inp gHat i tr).f ∨
      P.GoodPin δ s i (P.claimSwitch encHat Q J inp gHat i tr) w

/-- **The extractor of the general form:** the identity in the rounds of `z`, of the queries and
of `γ`, and `extr` in the fold rounds. -/
def extAtSwitch (P : Setup F κ ι Z) {ιh : Type}
    (encHat : (Row P.r 0 × κ → F) →ₗ[F] (ιh → F)) (Q J : ℕ) (s : ℕ) :
    (j : ℕ) → (Fin J → F × (Row P.r 0 × κ → F)) → (ιh → F) →
      Transcript P.MsgSwitch (ChalSwitch F Z ιh Q J) j → P.MsgSwitch j →
        ChalSwitch F Z ιh Q J j → P.StateWitSwitch (j + 1) → P.StateWitSwitch j
  | 0, _, _, _, _, _, w => w
  | 1, _, _, _, _, _, w => w
  | 2, _, _, _, _, _, w => w
  | i + 3, inp, gHat, tr, msg, α, w => P.extr s i (P.claimSwitch encHat Q J inp gHat i tr) msg α w

-- The data of Section 4.1 and the parameters of the proof, as in the part on the events; the
-- code `Ĉ`, given by its encoding map on the positions `ιh`, the number `Q` of queries, the
-- number `J` of linear constraints of an instance and the proximity parameter `δh = δ̂`.
variable (P : Setup F κ ι Z) (δ : ℝ) (s : ℕ) (T : ℕ → ℕ) (p η : ℕ → ℝ)
variable {ιh : Type} [Fintype ιh] [Nonempty ιh] (encHat : (Row P.r 0 × κ → F) →ₗ[F] (ιh → F))
  (Q J : ℕ) (δh : ℝ)

/-- **Condition 3 of Definition 2.11** for the state function of the general form: on a full
transcript the state is `1` exactly when the verifier accepts and its output, with `w`, is in the
relation `R^δ_C`. -/
theorem stateSwitch_full (inp : Fin J → F × (Row P.r 0 × κ → F)) (gHat : ιh → F)
    (tr : Transcript P.MsgSwitch (ChalSwitch F Z ιh Q J) (P.r + 3))
    (w : Row P.r P.r × κ → F) :
    P.stateSwitch encHat Q J δ s δh T p (P.r + 3) inp gHat tr w ↔
      ∃ out : List (F × (Row P.r P.r × κ → F)) × (ι → Row P.r P.r → F),
        P.verifierSwitch encHat Q J inp gHat tr = some out ∧
          (out.1, out.2, w) ∈ relRelaxed (P.code P.r) δ := by
  -- The claim after the last challenge. The verifier outputs the output of this claim if the
  -- checks pass, so the right-hand side is the one of `goodPin_last_iff`.
  set c := P.claimSwitch encHat Q J inp gHat P.r tr with hc
  refine Iff.trans ?_ (P.goodPin_last_iff δ s c w)
  show (P.Bad δ s T p P.r c.z c.f ∨ P.GoodPin δ s P.r c w) ↔ P.GoodPin δ s P.r c w
  -- There is no event `D_{j,r}`, so the state is its second part.
  exact ⟨fun h => h.elim (fun hb => absurd hb (P.not_Bad_last δ s T p c.z c.f)) id, Or.inr⟩

/-- **The knowledge state function of the general form** (Definition 2.11). A message of the
prover does not change the state. -/
def kstateSwitch : KState (P.beepSwitch encHat Q J) P.StateWitSwitch
    (relJRelaxed encHat J δh) (relRelaxed (P.code P.r) δ) where
  atProver := P.stateSwitch encHat Q J δ s δh T p
  -- After a message of the prover, the state is the state of the transcript before it.
  atVerifier := fun j inp gHat tr _ w => P.stateSwitch encHat Q J δ s δh T p j inp gHat tr w
  -- Condition 1 holds by the definition of `stateSwitch` at `0`,
  empty := fun _ _ _ => Iff.rfl
  -- Condition 2 because the state does not change,
  prover_moves := fun _ _ _ _ _ _ _ h => h
  -- and Condition 3 is `stateSwitch_full`.
  full := fun inp gHat tr w => P.stateSwitch_full δ s T p encHat Q J δh inp gHat tr w

/-- The extractor `extAtSwitch` solves the system of the paper's proof (`IsExtractorSwitch`). -/
theorem isExtractorSwitch_extAtSwitch :
    P.IsExtractorSwitch encHat Q J δ s (P.extAtSwitch encHat Q J s) :=
  -- In the rounds of `z`, of the queries and of `γ` it is the identity, and in the fold rounds
  -- it is `extr`.
  ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl,
    fun i hi inp gHat tr msg α w =>
      P.foldExtracts_extr δ s i hi (P.claimSwitch encHat Q J inp gHat i tr) msg α w⟩

/-- **The condition of Definition 2.12 for the general form,** for thresholds `T_j` and bounds
`η_j` on the events `E_j`, a list size `L₀` of `C_0` at `δ_0`, an error bound `ε₀` of the zero
evader of level `0` and `δ̂ ≤ 1`, for the state function above and for every extractor that
solves the system of the proof. -/
theorem rbrSwitch_core (hδ : 0 ≤ δ) (hδh : δh ≤ 1) (hT : ∀ j, 1 ≤ j → j ≤ P.r → 1 ≤ T j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j)
    (hE : ∀ i, i < P.r → ∀ g : ι → Row P.r i → F,
      prob (fun z => P.EvE δ s T i z g) ≤ η (i + 1))
    {L₀ : ℕ} {ε₀ : ℝ} (hL₀ : (P.code 0).ListDecodable (P.δAt δ s 0) L₀)
    (hε₀ : (P.code 0).IsErrorBound ε₀)
    (ext : (P.beepSwitch encHat Q J).Extractor P.StateWitSwitch)
    (hext : P.IsExtractorSwitch encHat Q J δ s ext) :
    (P.beepSwitch encHat Q J).RBRErrors (P.kstateSwitch δ s T p encHat Q J δh) ext
      (P.errorsSwitch L₀ ε₀ δh Q η T p) := by
  -- The error of each round `j`, for every instance, oracle, transcript `tr` and message `msg`
  -- of the prover. By cases: round `0`, `1`, `2`, or a round `i + 3`.
  intro j hj inp gHat tr msg
  cases j with
  | zero =>
    -- Round 1 of the paper, in which the prover sends the new oracle `f` (`msg`) and the
    -- verifier sends `z`.
    show prob (fun z : Z => ∃ w : Row P.r 0 × κ → F,
      ¬ P.stateSwitch encHat Q J δ s δh T p 0 inp gHat tr (ext 0 inp gHat tr msg z w) ∧
        P.stateSwitch encHat Q J δ s δh T p 1 inp gHat (tr, msg, z) w) ≤
      (L₀ : ℝ) ^ 2 * ε₀ / 2 + P.errors η T p 0
    -- The event implies that some `D_{j,0}(z)` holds or `G(z)` holds (`sample_round_le`).
    refine le_trans (prob_mono ?_) (P.sample_round_le δ s T p η hp hE hL₀ hε₀ msg)
    rintro z ⟨w, hnot, hb | hpin | hrel⟩
    · exact Or.inl hb
    · exact Or.inr hpin
    · -- Otherwise the extractor returns `w`, which is a witness for the relation `R_Ĉ^δ̂`: the
      -- state was already `1`.
      have hw0 : ext 0 inp gHat tr msg z w = w := hext.1 inp gHat tr msg z w
      exact absurd
        ((congrArg (P.stateSwitch encHat Q J δ s δh T p 0 inp gHat tr) hw0).mpr hrel) hnot
  | succ j =>
    cases j with
    | zero =>
      -- Round 2 of the paper, in which the prover sends `b_0` (`msg`) and the verifier sends
      -- the queries. The transcript of round `0` is taken apart: `u` is the empty transcript,
      -- `f` the new oracle and `z` the sample. From here on `tr` is the name of the triple.
      obtain ⟨u, f, z⟩ := tr
      set tr : Transcript (P.beepSwitch encHat Q J).Msg (P.beepSwitch encHat Q J).Chal 1 :=
        (u, f, z)
      show prob (fun x : Fin Q → ιh => ∃ w : Row P.r 0 × κ → F,
        ¬ P.stateSwitch encHat Q J δ s δh T p 1 inp gHat tr (ext 1 inp gHat tr msg x w) ∧
          P.stateSwitch encHat Q J δ s δh T p 2 inp gHat (tr, msg, x) w) ≤ (1 - δh) ^ Q
      -- Argue by cases: some `D_{j,0}(z)` or `G(z)` holds, or none does.
      by_cases hbad : P.Bad δ s T p 0 z f ∨ P.Pin (P.δAt δ s 0) z f
      · -- Then the state before the round is `1` for every witness, and the event is empty.
        refine (prob_le_of_subset ∅ fun x hx => ?_).trans ?_
        · obtain ⟨w, hw, -⟩ := hx
          exact absurd (hbad.elim Or.inl fun h => Or.inr (Or.inl h)) hw
        · rw [card_empty, Nat.cast_zero, zero_div]
          exact pow_nonneg (by linarith) Q
      · have hnb : ¬ P.Bad δ s T p 0 z f := fun h => hbad (Or.inl h)
        have hnp : ¬ P.Pin (P.δAt δ s 0) z f := fun h => hbad (Or.inr h)
        -- The event implies the one of `query_round_le`.
        refine le_trans (prob_mono ?_) (P.query_round_le encHat Q gHat hδh z f msg hnp)
        rintro x ⟨w, hnot, hb | hpin | ⟨hd, hφ, hcl⟩⟩
        · exact absurd hb hnb
        · exact absurd hpin hnp
        · -- `w` is close to `f`, has the value `b_0` and satisfies the claims of Round 2
          -- (`hcl`). The extractor returns `w`, whose state before the round is `0` (`hnot'`).
          have hw1 : ext 1 inp gHat tr msg x w = w := hext.2.1 inp gHat tr msg x w
          have hnot' : ¬ P.stateSwitch encHat Q J δ s δh T p 1 inp gHat tr w := fun h =>
            hnot ((congrArg (P.stateSwitch encHat Q J δ s δh T p 1 inp gHat tr) hw1).mpr h)
          refine ⟨w, ?_, fun q => ?_, hφ, hd⟩
          · -- The codeword of `w` in `Ĉ` is not `δ̂`-close to `ĝ`: otherwise `w` would be a
            -- witness for the relation `R_Ĉ^δ̂`, since it satisfies the linear constraints of
            -- the instance, which are the first `J` claims.
            by_contra hclose
            exact hnot' (Or.inr (Or.inr ⟨not_lt.mp hclose, fun i => hcl (Sum.inl i)⟩))
          · -- The other `Q` claims say that the codeword of `w` agrees with `ĝ` at the queries
            -- (`dot_encRow`).
            have h : w ⬝ᵥ encRow encHat (x q) = gHat (x q) := hcl (Sum.inr q)
            rw [dot_encRow] at h
            exact h.symm
    | succ j =>
      cases j with
      | zero =>
        -- Round 3 of the paper, in which the prover sends the empty message and the verifier
        -- sends `γ`. The transcript of the rounds `0` and `1` is taken apart: `u` is the empty
        -- transcript, `f` the new oracle, `z` the sample, `b₀` the paper's `b_0` and `x` the
        -- tuple of the queries. From here on `tr` is the name of this nested tuple.
        obtain ⟨⟨u, f, z⟩, b₀, x⟩ := tr
        set tr : Transcript (P.beepSwitch encHat Q J).Msg (P.beepSwitch encHat Q J).Chal 2 :=
          ((u, f, z), b₀, x)
        show prob (fun γ : Fin J ⊕ Fin Q → F => ∃ w : Row P.r 0 × κ → F,
          ¬ P.stateSwitch encHat Q J δ s δh T p 2 inp gHat tr (ext 2 inp gHat tr msg γ w) ∧
            P.stateSwitch encHat Q J δ s δh T p 3 inp gHat (tr, msg, γ) w) ≤
          1 / Fintype.card F
        -- Argue by cases: some `D_{j,0}(z)` or `G(z)` holds, or none does.
        by_cases hbad : P.Bad δ s T p 0 z f ∨ P.Pin (P.δAt δ s 0) z f
        · -- Then the state before the round is `1` for every witness, and the event is empty.
          refine (prob_le_of_subset ∅ fun γ hγ => ?_).trans ?_
          · obtain ⟨w, hw, -⟩ := hγ
            exact absurd (hbad.elim Or.inl fun h => Or.inr (Or.inl h)) hw
          · rw [card_empty, Nat.cast_zero, zero_div]
            positivity
        · have hnb : ¬ P.Bad δ s T p 0 z f := fun h => hbad (Or.inl h)
          have hnp : ¬ P.Pin (P.δAt δ s 0) z f := fun h => hbad (Or.inr h)
          -- The event implies the one of `batch_round_le`, for the claims of Round 2.
          refine le_trans (prob_mono ?_)
            (P.batch_round_le (switchClaims encHat inp gHat x) z f b₀ hnp)
          rintro γ ⟨w, hnot, hb | hg⟩
          · -- No `D_{j,0}(z)` holds.
            exact absurd hb hnb
          · -- The conditions after `γ` hold for `w` (`hg`): it satisfies the combination, has
            -- the value `b_0` and is close to `f`. The extractor returns `w`, whose state
            -- before the round is `0` (`hnot'`).
            have hw2 : ext 2 inp gHat tr msg γ w = w := hext.2.2.1 inp gHat tr msg γ w
            have hnot' : ¬ P.stateSwitch encHat Q J δ s δh T p 2 inp gHat tr w := fun h =>
              hnot ((congrArg (P.stateSwitch encHat Q J δ s δh T p 2 inp gHat tr) hw2).mpr h)
            refine ⟨w, ?_, hg.2.1, hg.2.2.1, hg.2.2.2⟩
            -- So `w` does not satisfy some claim of Round 2: otherwise its state before the
            -- round would be `1`.
            by_contra hall
            exact hnot' (Or.inr (Or.inr
              ⟨hg.2.2.2, hg.2.2.1, fun b => not_not.mp fun hb => hall ⟨b, hb⟩⟩))
      | succ i =>
        -- The fold to level `i + 1`, where `i < r` because the round `i + 3` is below `r + 3`.
        have hi : i < P.r := by
          have h : i + 3 < P.r + 3 := hj
          omega
        -- This is `foldPin_round_le` for the claim of the transcript and the extractor in
        -- this round.
        exact P.foldPin_round_le δ s T p η hδ hT hp i hi (P.claimSwitch encHat Q J inp gHat i tr)
          msg (fun α w => ext (i + 3) inp gHat tr msg α w)
          (fun α w => hext.2.2.2 i hi inp gHat tr msg α w)

end FormSwitch

end Setup

end BEEP.IOR

namespace BEEP.IOR

open Classical

namespace Setup

-- The setting of Section 4.1.
variable {F κ ι Z : Type} [Field F] [Fintype F] [Fintype κ] [Fintype ι] [Fintype Z] [Nonempty Z]

/-! ### Completeness of the basic form -/

/-- **What holds along the honest execution** after the challenge `α_i`, for the claim `c` of the
transcript and the honest prover's message `w = f_i`: the checks pass, the oracle is the codeword
of `w`, and `w` satisfies the linear claim and (for `i ≥ 1`) the evader claim. -/
def Honest (P : Setup F κ ι Z) (i : ℕ) (c : P.Claim i) (w : Row P.r i × κ → F) : Prop :=
  c.ok ∧ c.f = (P.code i).enc w ∧ w ⬝ᵥ c.v = c.μ ∧ (i ≠ 0 → P.φ i c.z w = c.b)

-- `P` is the data of Section 4.1.
variable (P : Setup F κ ι Z)

/-- **One fold round of the honest prover** keeps the invariant, when the vector of the link
check is `φ^(i)_z(w)` and the message `fm` is the honest one. -/
theorem honest_step (i : ℕ) (hi : i < P.r) (c : P.Claim i) (w : Row P.r i × κ → F)
    (bprev : Fin (P.m i) → F) (fm : P.FoldMsg (i + 1)) (hb : bprev = P.φ i c.z w)
    (hfm : fm = P.honestMsg i c w) (h : P.Honest i c w) (α : F) :
    P.Honest (i + 1) (c.step bprev fm α) (foldM α w) := by
  -- Replace `fm` by the honest message, and name the parts of the invariant before the round.
  subst hfm
  obtain ⟨hok, hf, hdot, -⟩ := h
  -- The polynomial `h_{i+1}` that the prover sends is the polynomial of the pair of halves: it
  -- has degree at most `2` (`pairPoly_natDegree_le`), so its three coefficients give it back.
  have hh : hPoly (P.honestMsg i c w).h = (P.code (i + 1)).pairPoly (halfM false w)
      (halfM true w) (halfM false c.v) (halfM true c.v) :=
    hPoly_coeff _ ((P.code (i + 1)).pairPoly_natDegree_le _ _ _ _)
  -- The parts of the invariant after the round: the checks so far and the two checks of this
  -- round, the oracle, the linear claim and the evader claim.
  refine ⟨⟨hok, ?_, ?_⟩, ?_, ?_, fun _ => ?_⟩
  · -- The check `h(0) + h(1) = μ_i`: the left-hand side is
    -- `⟨f_{i,1*}, v_{i,1*}⟩ + ⟨f_{i,2*}, v_{i,2*}⟩ = ⟨f_i, v_i⟩`.
    show (hPoly (P.honestMsg i c w).h).eval 0 + (hPoly (P.honestMsg i c w).h).eval 1 = c.μ
    rw [hh, P.eval_pairPoly_zero_add_one, ← dot_halves hi, hdot]
  · -- The check `ψ(b_{i+1,1}, b_{i+1,2}) = b_i`, by the equality of Definition 4.1.
    show P.ψ i c.z (P.φ (i + 1) c.z (halfM false w)) (P.φ (i + 1) c.z (halfM true w)) = bprev
    rw [hb, P.link i hi]
  · -- The new oracle is the codeword of the folded message (`foldW_enc`).
    show foldW α c.f = (P.code (i + 1)).enc (foldM α w)
    rw [hf, P.foldW_enc]
  · -- The new linear claim: `⟨f_{i+1}, v_{i+1}⟩ = h(α)` (`eval_pairPoly`: the polynomial of the
    -- pair takes at `α` the value `⟨fold of the messages, fold of the weights⟩`).
    show foldM α w ⬝ᵥ foldM α c.v = (hPoly (P.honestMsg i c w).h).eval α
    rw [hh, Scalar.Setup.eval_pairPoly, ← P.foldM_eq, ← P.foldM_eq]
  · -- The new evader claim, because `φ^(i+1)_z` is linear.
    show P.φ (i + 1) c.z (foldM α w) =
      (1 - α) • P.φ (i + 1) c.z (halfM false w) + α • P.φ (i + 1) c.z (halfM true w)
    unfold foldM
    rw [map_add, map_smul, map_smul]

/-- The fold part of the honest prover's message. -/
theorem foldMsg_prover (inp : F × (Row P.r 0 × κ → F)) (f : ι → Row P.r 0 → F)
    (wit : Row P.r 0 × κ → F) (i : ℕ) (tr : Transcript P.Msg (Chal F Z) (i + 1)) :
    P.foldMsg i (P.prover (i + 1) inp f wit tr) =
      P.honestMsg i (P.claim inp.1 inp.2 f i tr) (P.witAt wit i tr) := by
  -- By cases on the round; in both, this is the definition of the prover.
  cases i with
  | zero => rfl
  | succ i => rfl

/-- The vector of the link check, for the honest prover's message: `b_0 = φ^(0)_z(f)` is in the
message, and `b_i` for `i ≥ 1` is the one of the claim. -/
theorem prevB_prover (inp : F × (Row P.r 0 × κ → F)) (f : ι → Row P.r 0 → F)
    (wit : Row P.r 0 × κ → F) (i : ℕ) (tr : Transcript P.Msg (Chal F Z) (i + 1))
    (h : P.Honest i (P.claim inp.1 inp.2 f i tr) (P.witAt wit i tr)) :
    P.prevB i (P.claim inp.1 inp.2 f i tr) (P.prover (i + 1) inp f wit tr) =
      P.φ i (P.claim inp.1 inp.2 f i tr).z (P.witAt wit i tr) := by
  -- By cases: for `i = 0` this is the definition of the prover, and for `i + 1` it is the
  -- evader claim of the invariant.
  cases i with
  | zero => rfl
  | succ i => exact (h.2.2.2 (Nat.succ_ne_zero i)).symm

/-- **The invariant holds along the honest execution.** -/
theorem honest_all (inp : F × (Row P.r 0 × κ → F)) (f : ι → Row P.r 0 → F)
    (wit : Row P.r 0 × κ → F) (hrel : (inp, f, wit) ∈ P.relIn) (ch : (j : ℕ) → Chal F Z j) :
    ∀ i, i ≤ P.r →
      P.Honest i (P.claim inp.1 inp.2 f i (P.beep.honest inp f wit ch (i + 1)))
        (P.witAt wit i (P.beep.honest inp f wit ch (i + 1))) := by
  -- By induction on the level `i`.
  intro i
  induction i with
  | zero =>
    -- After `z`: no check was made, and the input relation gives `f = Enc(wit)` and
    -- `⟨wit, v⟩ = μ`. There is no evader claim at level `0`.
    intro _
    exact ⟨trivial, hrel.1, hrel.2 inp List.mem_cons_self, fun h => absurd rfl h⟩
  | succ i ih =>
    intro hi
    -- The invariant after `α_i` (the induction hypothesis).
    have ih' := ih (by omega)
    -- The claim after `α_{i+1}` is one fold round from the claim after `α_i`, with the honest
    -- prover's message and the challenge `ch (i + 1)`.
    show P.Honest (i + 1)
      ((P.claim inp.1 inp.2 f i (P.beep.honest inp f wit ch (i + 1))).step
        (P.prevB i (P.claim inp.1 inp.2 f i (P.beep.honest inp f wit ch (i + 1)))
          (P.prover (i + 1) inp f wit (P.beep.honest inp f wit ch (i + 1))))
        (P.foldMsg i (P.prover (i + 1) inp f wit (P.beep.honest inp f wit ch (i + 1))))
        (ch (i + 1)))
      (foldM (ch (i + 1)) (P.witAt wit i (P.beep.honest inp f wit ch (i + 1))))
    -- So `honest_step` applies, with the two facts on the honest prover's message.
    exact P.honest_step i (by omega) _ _ _ _ (P.prevB_prover inp f wit i _ ih')
      (P.foldMsg_prover inp f wit i _) ih' (ch (i + 1))

/-- **Theorem 4.6 for the basic form, completeness.** -/
theorem beep_complete_proof (hr : 1 ≤ P.r) : P.beep.Complete P.relIn (rel (P.code P.r)) := by
  -- Let `(inp, f, wit)` be in the relation and let `ch` be the verifier's messages.
  intro inp f wit hrel ch
  -- The invariant after the last challenge.
  obtain ⟨hok, hf, hdot, hφ⟩ := P.honest_all inp f wit hrel ch P.r le_rfl
  -- The verifier's output is the output of the claim after `α_r`; its oracle `f_r` is the
  -- codeword of the prover's output (`hf`).
  refine ⟨(P.claim inp.1 inp.2 f P.r (P.beep.honest inp f wit ch (P.r + 1))).output, ?_, hf, ?_⟩
  · -- The checks pass, so the verifier outputs the output of the claim.
    show (if (P.claim inp.1 inp.2 f P.r (P.beep.honest inp f wit ch (P.r + 1))).ok then
      some (P.claim inp.1 inp.2 f P.r (P.beep.honest inp f wit ch (P.r + 1))).output
        else none) = _
    exact ite_eq_left hok
  · -- The honest prover's output satisfies the linear constraints of the output: a constraint
    -- `cc` of the list is the first one, `(μ_r, v_r)`, or the one of some row `n`.
    intro cc hcc
    rcases List.mem_cons.mp hcc with rfl | hcc
    · -- The linear claim of the invariant.
      exact hdot
    · -- Entry `n` of the evader claim `φ^(r)_z(f_r) = b_r` of the invariant (`r ≠ 0`).
      obtain ⟨n, rfl⟩ := List.mem_ofFn.mp hcc
      show P.witAt wit P.r (P.beep.honest inp f wit ch (P.r + 1)) ⬝ᵥ P.evaderRow P.r _ n = _
      rw [P.dot_evaderRow, hφ (by omega)]

/-! ### Completeness of the forms with Round 3 -/

/-- **What holds along the honest execution of the forms with Round 3** after the challenge
`α_i` (after `γ`, for `i = 0`): the conditions of `Honest`, with the evader claim
`φ^(i)_z(w) = b_i` also for `i = 0`. -/
def HonestPin (i : ℕ) (c : P.Claim i) (w : Row P.r i × κ → F) : Prop :=
  c.ok ∧ c.f = (P.code i).enc w ∧ w ⬝ᵥ c.v = c.μ ∧ P.φ i c.z w = c.b

/-- **One fold round of the honest prover** keeps the invariant `HonestPin`, when the message
`fm` is the honest one. -/
theorem honestPin_step (i : ℕ) (hi : i < P.r) (c : P.Claim i) (w : Row P.r i × κ → F)
    (fm : P.FoldMsg (i + 1)) (hfm : fm = P.honestMsg i c w) (h : P.HonestPin i c w) (α : F) :
    P.HonestPin (i + 1) (c.step c.b fm α) (foldM α w) := by
  -- This is `honest_step` with the vector `b_i` of the claim in the link check, which is
  -- `φ^(i)_z(w)` by the invariant; after the round the evader claim holds because `i + 1 ≠ 0`.
  have h' := P.honest_step i hi c w c.b fm h.2.2.2.symm hfm
    ⟨h.1, h.2.1, h.2.2.1, fun _ => h.2.2.2⟩ α
  exact ⟨h'.1, h'.2.1, h'.2.2.1, h'.2.2.2 (Nat.succ_ne_zero i)⟩

/-- **Completeness from the invariant.** If the invariant holds for the claim `c` after the last
challenge and the message `w`, then the verifier, which outputs the output of `c` because the
checks pass, outputs a pair that is in the relation `R_C` with `w`. -/
theorem complete_of_honestPin (c : P.Claim P.r) (w : Row P.r P.r × κ → F)
    (h : P.HonestPin P.r c w) :
    ∃ out : List (F × (Row P.r P.r × κ → F)) × (ι → Row P.r P.r → F),
      (if c.ok then some c.output else none) = some out ∧
        (out.1, out.2, w) ∈ rel (P.code P.r) :=
  -- The oracle of the output is `f_r = Enc_C(w)`, and its linear constraints say
  -- `⟨w, v_r⟩ = μ_r` and `φ^(r)_z(w) = b_r` (`output_iff`).
  ⟨c.output, ite_eq_left h.1, h.2.1, (P.output_iff P.r c w).mpr ⟨h.2.2.1, h.2.2.2⟩⟩

/-- **The invariant holds along the honest execution of the form without a new oracle.** -/
theorem honestBatch_all (J : ℕ) (inp : Fin J → F × (Row P.r 0 × κ → F))
    (f : ι → Row P.r 0 → F) (wit : Row P.r 0 × κ → F)
    (hrel : (inp, f, wit) ∈ relJ (P.code 0).enc J) (ch : (j : ℕ) → ChalBatch F Z J j) :
    ∀ i, i ≤ P.r →
      P.HonestPin i (P.claimBatch J inp f i ((P.beepBatch J).honest inp f wit ch (i + 2)))
        (P.witAtBatch J wit i ((P.beepBatch J).honest inp f wit ch (i + 2))) := by
  -- By induction on the level `i`.
  intro i
  induction i with
  | zero =>
    -- After `γ`: no check was made; the input relation gives `f = Enc(wit)`, and that `wit`
    -- satisfies the linear constraints of the instance, hence their combination (`dot_batch`);
    -- and `b_0` is the honest prover's reply `φ^(0)_z(wit)`.
    intro _
    exact ⟨trivial, hrel.1, dot_batch inp (ch 1) wit hrel.2, rfl⟩
  | succ i ih =>
    intro hi
    -- The invariant after `α_i` (the induction hypothesis).
    have ih' := ih (by omega)
    -- The claim after `α_{i+1}` is one fold round from the claim after `α_i`, with the honest
    -- prover's message and the challenge `ch (i + 2)`.
    show P.HonestPin (i + 1)
      ((P.claimBatch J inp f i ((P.beepBatch J).honest inp f wit ch (i + 2))).step
        (P.claimBatch J inp f i ((P.beepBatch J).honest inp f wit ch (i + 2))).b
        (P.proverBatch J (i + 2) inp f wit ((P.beepBatch J).honest inp f wit ch (i + 2)))
        (ch (i + 2)))
      (foldM (ch (i + 2))
        (P.witAtBatch J wit i ((P.beepBatch J).honest inp f wit ch (i + 2))))
    -- So `honestPin_step` applies: the prover's message is the honest one by definition.
    exact P.honestPin_step i (by omega) _ _ _ rfl ih' (ch (i + 2))

/-- **Theorem 4.6 for the form without a new oracle, completeness.** -/
theorem beepBatch_complete_proof (J : ℕ) :
    (P.beepBatch J).Complete (relJ (P.code 0).enc J) (rel (P.code P.r)) := by
  -- Let `(inp, f, wit)` be in the relation and let `ch` be the verifier's messages. The
  -- invariant holds after the last challenge, and `complete_of_honestPin` concludes.
  intro inp f wit hrel ch
  exact P.complete_of_honestPin _ _ (P.honestBatch_all J inp f wit hrel ch P.r le_rfl)

/-- **The invariant holds along the honest execution of the general form.** -/
theorem honestSwitch_all {ιh : Type} [Fintype ιh] [Nonempty ιh]
    (encHat : (Row P.r 0 × κ → F) →ₗ[F] (ιh → F)) (Q J : ℕ)
    (inp : Fin J → F × (Row P.r 0 × κ → F)) (gHat : ιh → F) (wit : Row P.r 0 × κ → F)
    (hrel : (inp, gHat, wit) ∈ relJ encHat J) (ch : (j : ℕ) → ChalSwitch F Z ιh Q J j) :
    ∀ i, i ≤ P.r →
      P.HonestPin i
        (P.claimSwitch encHat Q J inp gHat i
          ((P.beepSwitch encHat Q J).honest inp gHat wit ch (i + 3)))
        (P.witAtSwitch Q J wit i ((P.beepSwitch encHat Q J).honest inp gHat wit ch (i + 3))) := by
  -- By induction on the level `i`.
  intro i
  induction i with
  | zero =>
    -- After `γ`: no check was made; the new oracle is the codeword of the witness and `b_0` is
    -- `φ^(0)_z(wit)`, by the definition of the honest prover; and `wit` satisfies the claims
    -- of Round 2, hence their combination (`dot_batch`).
    intro _
    refine ⟨trivial, rfl, dot_batch _ (ch 2) wit fun b => ?_, rfl⟩
    -- A claim of Round 2 is a linear constraint of the instance or the claim of a query.
    cases b with
    | inl i =>
      -- The input relation gives the linear constraints.
      exact hrel.2 i
    | inr q =>
      -- `⟨wit, row x_q of M_Ĉ⟩` is entry `x_q` of the codeword of `wit` in `Ĉ` (`dot_encRow`),
      -- which is `ĝ` by the input relation.
      have hg : gHat = encHat wit := hrel.1
      show wit ⬝ᵥ encRow encHat (ch 1 q) = gHat (ch 1 q)
      exact (dot_encRow encHat wit _).trans (congrFun hg _).symm
  | succ i ih =>
    intro hi
    -- The invariant after `α_i` (the induction hypothesis).
    have ih' := ih (by omega)
    -- The claim after `α_{i+1}` is one fold round from the claim after `α_i`, with the honest
    -- prover's message and the challenge `ch (i + 3)`.
    show P.HonestPin (i + 1)
      ((P.claimSwitch encHat Q J inp gHat i
          ((P.beepSwitch encHat Q J).honest inp gHat wit ch (i + 3))).step
        (P.claimSwitch encHat Q J inp gHat i
          ((P.beepSwitch encHat Q J).honest inp gHat wit ch (i + 3))).b
        (P.proverSwitch encHat Q J (i + 3) inp gHat wit
          ((P.beepSwitch encHat Q J).honest inp gHat wit ch (i + 3)))
        (ch (i + 3)))
      (foldM (ch (i + 3))
        (P.witAtSwitch Q J wit i ((P.beepSwitch encHat Q J).honest inp gHat wit ch (i + 3))))
    -- So `honestPin_step` applies: the prover's message is the honest one by definition.
    exact P.honestPin_step i (by omega) _ _ _ rfl ih' (ch (i + 3))

/-- **Theorem 4.6, completeness** (the general form of Construction 4.3). -/
theorem beepSwitch_complete_proof {ιh : Type} [Fintype ιh] [Nonempty ιh]
    (encHat : (Row P.r 0 × κ → F) →ₗ[F] (ιh → F)) (Q J : ℕ) :
    (P.beepSwitch encHat Q J).Complete (relJ encHat J) (rel (P.code P.r)) := by
  -- As for the form without a new oracle.
  intro inp gHat wit hrel ch
  exact P.complete_of_honestPin _ _ (P.honestSwitch_all encHat Q J inp gHat wit hrel ch P.r le_rfl)

end Setup

end BEEP.IOR

namespace BEEP.IOR

open Classical

namespace Setup

-- The setting of Section 4.1.
variable {F κ ι Z : Type} [Field F] [Fintype F] [Fintype κ] [Fintype ι] [Fintype Z] [Nonempty Z]

-- `P` is the data of Section 4.1.
variable (P : Setup F κ ι Z)

/-! ### The two parts of Theorem 4.6 for the basic form -/

/-- `δ_j ≤ δ_0`. -/
theorem δAt_le_zero (δ : ℝ) (s j : ℕ) : P.δAt δ s j ≤ P.δAt δ s 0 := by
  unfold δAt
  -- `r - j ≤ r - 0`, in `ℝ`,
  have h : ((P.r - j : ℕ) : ℝ) ≤ ((P.r - 0 : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le_sub_left (Nat.zero_le j) P.r
  -- so `(r - j) s/n ≤ (r - 0) s/n` (`gcongr` compares the two sides factor by factor).
  have h2 : ((P.r - j : ℕ) : ℝ) * s / Fintype.card ι ≤
      ((P.r - 0 : ℕ) : ℝ) * s / Fintype.card ι := by gcongr
  linarith

/-- `t_j ≥ 1`, because `t_j ≥ N_j + 1` and `N_j ≥ 2`. -/
theorem one_le_of_bound {δ' : ℝ} {s t : ℕ}
    (ht : Scalar.boundN (Fintype.card ι) δ' s + 1 ≤ t) : 1 ≤ t := by
  -- `N = max(2, ...) ≥ 2`, so `t ≥ 3` in `ℝ`, and `t ≥ 1` as a natural number.
  have h2 : (2 : ℝ) ≤ Scalar.boundN (Fintype.card ι) δ' s := le_max_left _ _
  have h3 : (1 : ℝ) ≤ t := by linarith
  exact_mod_cast h3

/-- An extractor that solves the system of the paper's proof exists. -/
theorem exists_isExtractor_proof (δ : ℝ) (s : ℕ) :
    ∃ ext : P.beep.Extractor P.StateWit, P.IsExtractor δ s ext :=
  ⟨P.extAt s, P.isExtractor_extAt δ s⟩

/-- **The bound (e:beep_Ej) of the proof, first part:** for every word `g` of level `i < r`, the
event `E_{i+1}` with the threshold `t_{i+1}` has probability at most `ε_{i+1}^DEEP` over `z`. -/
theorem prob_EvE_le {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) (L : ℕ → ℕ) (ε : ℕ → ℝ) (t : ℕ → ℕ)
    (hL : ∀ j, 1 ≤ j → j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hε : ∀ j, 1 ≤ j → j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j) :
    ∀ i, i < P.r → ∀ g : ι → Row P.r i → F,
      prob (fun z => P.EvE δ s t i z g) ≤
        P.epsDeep δ s (fun _ => Fintype.card F) L ε t (i + 1) := by
  -- The bound on `E_{i+1}`: Theorem 3.4 for the code `C_{i+1}` and the halves of the word.
  intro i hi g
  have h := (P.code (i + 1)).main_thm (halfW false g) (halfW true g)
    (P.δAt_nonneg hδ s (i + 1)) s (L (i + 1)) (t (i + 1))
    (hL (i + 1) (by omega) (by omega)) (hε (i + 1) (by omega) (by omega))
    (ht (i + 1) (by omega) (by omega))
  -- Its left-hand side is the probability of an event.
  rw [← prob_eq_card] at h
  -- The event `E_{i+1}` compares natural numbers, and Theorem 3.4 compares real numbers: the
  -- first event implies the second one.
  refine le_trans (prob_mono fun z hz => ?_) h
  have hz' : t (i + 1) ≤ (P.code (i + 1)).maxDeepBad (halfW false g) (halfW true g)
    (P.δAt δ s (i + 1)) s z := hz
  exact_mod_cast hz'

/-- **Theorem 4.6 for the basic form, the first part, for every extractor that solves the system
of the proof.** -/
theorem beep_rbr_of_isExtractor_proof (hr : 1 ≤ P.r) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) (L : ℕ → ℕ)
    (ε : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hL : ∀ j, 1 ≤ j → j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hε : ∀ j, 1 ≤ j → j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    ∃ st : KState P.beep P.StateWit (P.relInRelaxed (P.δAt δ s 0)) (relRelaxed (P.code P.r) δ),
      ∀ ext, P.IsExtractor δ s ext →
        P.beep.RBRErrors st ext (P.errors (P.epsDeep δ s (fun _ => Fintype.card F) L ε t) t p) := by
  -- The state function of the proof, and `rbr_core` with the thresholds `T_j = t_j ≥ 1` and the
  -- bounds `η_j = ε_j^DEEP` on the probability of the events `E_j` (`prob_EvE_le`).
  exact ⟨P.kstate δ s t p hr, fun ext hext => P.rbr_core δ s t p _ hr hδ
    (fun j hj1 hjr => one_le_of_bound (ht j hj1 hjr)) hp
    (P.prob_EvE_le hδ s L ε t hL hε ht) ext hext⟩

/-- The minimum distance of `C_j` is at least the one of `C`. -/
theorem ltMinDist_code {x : ℝ} (h : P.LtMinDist x) (j : ℕ) : (P.code j).LtMinDist x := by
  -- Let `g ≠ g'` be two messages of `C_j`.
  intro g g' hne
  -- They differ in some entry `(b, k)`, so their rows `b` differ.
  obtain ⟨⟨b, k⟩, hbk⟩ := Function.ne_iff.mp hne
  have hrow : (fun k => g (b, k)) ≠ fun k => g' (b, k) := fun h' => hbk (congrFun h' k)
  -- The codewords of the two rows are at distance more than `x`; and where they differ, the
  -- codewords of `C_j` differ (in the row `b`), so these are at least as far apart.
  exact lt_of_lt_of_le (h _ _ hrow)
    (Scalar.relDist_le_relDist _ _ _ _ fun x hx heq => hx (congrFun heq b))

/-- **The second line of the system (e:beep_system) follows from the others when `δ_0 < Δ(C)`**
(the claim in the paper's proof of Theorem 4.6). Let `u` be a word of level `i < r`, and let
`Enc(w)` be `δ_{i+1}`-close to the fold `(1 - α) u_{1*} + α u_{2*}`. If the pair of the halves of
a message `w'` of level `i` agrees with `(u_{1*}, u_{2*})` on a subset of `S_α` that misses at
most `s` positions, then `(1 - α) w'_{1*} + α w'_{2*} = w`. -/
theorem foldM_eq_of_caUpTo_proof {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) (hΔ : P.LtMinDist (P.δAt δ s 0))
    (i : ℕ) (hi : i < P.r) (u : ι → Row P.r i → F) (α : F) (w : Row P.r (i + 1) × κ → F)
    (w' : Row P.r i × κ → F)
    (hclose : Scalar.relDist (foldW α u) ((P.code (i + 1)).enc w) ≤ P.δAt δ s (i + 1))
    (h : (P.code (i + 1)).CAUpTo (halfW false u) (halfW true u)
      {(halfM false w', halfM true w')} s (agreeSet (P.code (i + 1)) (foldW α u) w)) :
    foldM α w' = w := by
  -- Otherwise the codewords of the two messages are at distance more than `δ_0`.
  by_contra hne
  have hfar := P.ltMinDist_code hΔ (i + 1) _ _ hne
  -- The subset `S'` of `S_α`, with `|S_α| ≤ |S'| + s`, on which the codewords of the halves of
  -- `w'` agree with the halves of `u` (`hag`).
  obtain ⟨S', hsub, hcard, c₁, c₂, hmem, hag⟩ := h
  -- The pair `(c₁, c₂)` of the set with one pair is the pair of the halves of `w'`.
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Set.mem_singleton_iff.mp hmem)
  subst h1 h2
  -- On `S'`, the codeword of `(1 - α) w'_{1*} + α w'_{2*}` is the fold of `u`, because encoding
  -- is linear; and the fold of `u` is `Enc(w)` there, because `S' ⊆ S_α`.
  have hagree : ∀ x ∈ S', (P.code (i + 1)).enc (foldM α w') x = (P.code (i + 1)).enc w x := by
    intro x hx
    have hxS : foldW α u x = (P.code (i + 1)).enc w x :=
      (mem_agreeSet (P.code (i + 1)) (foldW α u) w x).mp (hsub hx)
    -- Both sides are `(1 - α) · (first half) + α · (second half)` at the position `x`; the
    -- encoding map is linear (`map_add`, `map_smul`), and the halves agree at `x` (`hag`).
    have hfold : (P.code (i + 1)).enc (foldM α w') x = foldW α u x := by
      unfold foldM foldW
      rw [map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
        Pi.add_apply, Pi.smul_apply, Pi.smul_apply, (hag x hx).1, (hag x hx).2]
    rw [hfold, hxS]
  -- `S'` has at least `(1 - δ_{i+1}) n - s` positions, so the two codewords are
  -- `(δ_{i+1} + s/n)`-close (`relDist_le_of_agree`),
  have h0 := card_agreeSet_ge (P.code (i + 1)) (foldW α u) w hclose
  have h1 : ((agreeSet (P.code (i + 1)) (foldW α u) w).card : ℝ) ≤ (S'.card : ℝ) + s := by
    exact_mod_cast hcard
  have hd := Scalar.relDist_le_of_agree (P.δAt_nonneg hδ s (i + 1)) s _ _ S'
    (le_trans h0 h1) hagree
  -- that is, `δ_i`-close, and `δ_i ≤ δ_0`: a contradiction.
  rw [← P.δAt_eq_succ δ s hi] at hd
  exact absurd (lt_of_lt_of_le hfar hd) (not_lt.mpr (P.δAt_le_zero δ s i))

/-- A list-decoding bound for `C_i = C_{i+1}^{≡2}` bounds the lists of pairs of codewords of
`C_{i+1}`. -/
theorem listDecodable₂_code {δ' : ℝ} {L : ℕ} (i : ℕ) (hi : i < P.r)
    (h : (P.code i).ListDecodable δ' L) : (P.code (i + 1)).ListDecodable₂ δ' L := by
  -- The pair `(c₁, c₂)` maps to the message of level `i` with halves `c₁, c₂`, and the pair of
  -- words `(w₁, w₂)` to the word of level `i` with halves `w₁, w₂`
  -- (`listDecodable₂_of_listDecodable`).
  refine (P.code i).listDecodable₂_of_listDecodable (P.code (i + 1)) (fun c => joinM c.1 c.2)
    (fun c c' hcc => ?_) joinW (fun c w₁ w₂ => ?_) h
  · -- The map is injective: the halves give the pair back.
    have h1 : c.1 = c'.1 := by
      have h := congrArg (halfM false) hcc
      simpa only [halfM_false_joinM hi] using h
    have h2 : c.2 = c'.2 := by
      have h := congrArg (halfM true) hcc
      simpa only [halfM_true_joinM hi] using h
    exact Prod.ext h1 h2
  · -- The distances are the same: a word of level `i` is the pair of its halves.
    rw [relDist_halves, P.halfW_enc, P.halfW_enc, halfM_false_joinM hi, halfM_true_joinM hi,
      halfW_false_joinW hi, halfW_true_joinW hi]

/-- **Theorem 4.6 for the basic form, round-by-round knowledge soundness** (the first part). -/
theorem beep_rbr_proof (hr : 1 ≤ P.r) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) (L : ℕ → ℕ) (ε : ℕ → ℝ)
    (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hL : ∀ j, 1 ≤ j → j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hε : ∀ j, 1 ≤ j → j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    P.beep.RBRKnowledgeSound P.StateWit (P.relInRelaxed (P.δAt δ s 0))
      (relRelaxed (P.code P.r) δ)
      (P.errors (P.epsDeep δ s (fun _ => Fintype.card F) L ε t) t p) := by
  -- The state function of the statement above, with the extractor `extAt`.
  obtain ⟨st, h⟩ := P.beep_rbr_of_isExtractor_proof hr hδ s L ε t p hL hε ht hp
  exact ⟨st, P.extAt s, h _ (P.isExtractor_extAt δ s)⟩

/-- The thresholds `t_j + 2 L_{j-1}` of the second part are at least `1`, because `t_j ≥ 1`. -/
theorem one_le_mca_threshold {δ : ℝ} (s : ℕ) (L : ℕ → ℕ) (t : ℕ → ℕ)
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j) :
    ∀ j, 1 ≤ j → j ≤ P.r → 1 ≤ (fun j => t j + 2 * L (j - 1)) j := by
  intro j hj1 hjr
  have h1 : 1 ≤ t j := one_le_of_bound (ht j hj1 hjr)
  show 1 ≤ t j + 2 * L (j - 1)
  omega

/-- **The bound (e:beep_Ej) of the proof, second part:** for every word `g` of level `i < r`, the
event `E_{i+1}` with the threshold `t_{i+1} + 2 L_i` has probability at most the number
`ε_{i+1}^DEEP` of the second part over `z`. -/
theorem prob_EvE_mca_le {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) (L : ℕ → ℕ) (ε εM : ℕ → ℝ) (t : ℕ → ℕ)
    (hΔ : P.LtMinDist (P.δAt δ s 0))
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hMCA : ∀ j, 1 ≤ j → j ≤ P.r →
      (P.code j).MCAError (P.code j).allPairs (P.δAt δ s j) s (εM j))
    (hε : ∀ j, 1 ≤ j → j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j) :
    ∀ i, i < P.r → ∀ g : ι → Row P.r i → F,
      prob (fun z => P.EvE δ s (fun j => t j + 2 * L (j - 1)) i z g) ≤
        P.epsDeep δ s (fun j => εM j * Fintype.card F) L ε t (i + 1) := by
  -- The bound on `E_{i+1}`: the second part of Theorem 3.4 for the code `C_{i+1}`.
  intro i hi g
  -- `δ_{i+1} + s/n = δ_i`, which is below the minimum distance of `C_{i+1}`
  -- (`δ_i ≤ δ_0 < Δ(C) ≤ Δ(C_{i+1})`),
  have hδi : P.δAt δ s (i + 1) + s / Fintype.card ι = P.δAt δ s i :=
    (P.δAt_eq_succ δ s hi).symm
  have hΔ' : (P.code (i + 1)).LtMinDist (P.δAt δ s (i + 1) + s / Fintype.card ι) := by
    rw [hδi]
    intro c c' hne
    exact lt_of_le_of_lt (P.δAt_le_zero δ s i) (P.ltMinDist_code hΔ (i + 1) c c' hne)
  -- and at which the pairs of codewords of `C_{i+1}` have lists of size at most `L_i`.
  have hL₂ : (P.code (i + 1)).ListDecodable₂ (P.δAt δ s (i + 1) + s / Fintype.card ι)
      (L i) := by
    rw [hδi]
    exact P.listDecodable₂_code i hi (hL i (by omega))
  -- The second part of Theorem 3.4, with `L₂ = L_i`.
  have h := (P.code (i + 1)).main_thm_mca (halfW false g) (halfW true g)
    (P.δAt_nonneg hδ s (i + 1)) s (L (i + 1)) (L i) (t (i + 1)) (hL (i + 1) (by omega))
    (hMCA (i + 1) (by omega) (by omega)) hΔ' hL₂ (hε (i + 1) (by omega) (by omega))
    (ht (i + 1) (by omega) (by omega))
  -- Its left-hand side is the probability of an event.
  rw [← prob_eq_card] at h
  -- The event `E_{i+1}` compares natural numbers, and Theorem 3.4 compares real numbers.
  refine le_trans (prob_mono fun z hz => ?_) h
  have hz' : t (i + 1) + 2 * L i ≤ (P.code (i + 1)).maxDeepBad (halfW false g)
    (halfW true g) (P.δAt δ s (i + 1)) s z := hz
  exact_mod_cast hz'

/-- **Theorem 4.6 for the basic form, the second part, for every extractor that solves the system
of the proof.** -/
theorem beep_rbr_mca_of_isExtractor_proof (hr : 1 ≤ P.r) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ)
    (L : ℕ → ℕ) (ε εM : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ) (hΔ : P.LtMinDist (P.δAt δ s 0))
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
            (fun j => t j + 2 * L (j - 1)) p) := by
  -- The state function of the proof, and `rbr_core` with the thresholds
  -- `T_j = t_j + 2 L_{j-1} ≥ 1` and the bounds `η_j = ε_j^DEEP` of the second part
  -- (`prob_EvE_mca_le`).
  exact ⟨P.kstate δ s (fun j => t j + 2 * L (j - 1)) p hr, fun ext hext =>
    P.rbr_core δ s (fun j => t j + 2 * L (j - 1)) p _ hr hδ (P.one_le_mca_threshold s L t ht) hp
      (P.prob_EvE_mca_le hδ s L ε εM t hΔ hL hMCA hε ht) ext hext⟩

/-- **Theorem 4.6 for the basic form, round-by-round knowledge soundness with the MCA errors** (the
second part). -/
theorem beep_rbr_mca_proof (hr : 1 ≤ P.r) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) (L : ℕ → ℕ)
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
        (fun j => t j + 2 * L (j - 1)) p) := by
  -- The state function of the statement above, with the extractor `extAt`.
  obtain ⟨st, h⟩ :=
    P.beep_rbr_mca_of_isExtractor_proof hr hδ s L ε εM t p hΔ hL hMCA hε ht hp
  exact ⟨st, P.extAt s, h _ (P.isExtractor_extAt δ s)⟩

/-- The basic form of Construction 4.3 has `r + 1 = log k + 1` rounds. -/
theorem beep_rounds_proof : P.beep.rounds = P.r + 1 := rfl

/-! ### The two parts of Theorem 4.6 for the form without a new oracle -/

/-- An extractor of the form without a new oracle that solves the system of the paper's proof
exists. -/
theorem exists_isExtractorBatch_proof (J : ℕ) (δ : ℝ) (s : ℕ) :
    ∃ ext : (P.beepBatch J).Extractor P.StateWitBatch, P.IsExtractorBatch J δ s ext :=
  ⟨P.extAtBatch J s, P.isExtractorBatch_extAtBatch δ s J⟩

/-- **Theorem 4.6 for the form without a new oracle, the first part, for every extractor that
solves the system of the proof.** -/
theorem beepBatch_rbr_of_isExtractor_proof (J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) (L : ℕ → ℕ)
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
  -- The state function of the proof, and `rbrBatch_core` with the thresholds `T_j = t_j ≥ 1`,
  -- the bounds `η_j = ε_j^DEEP` (`prob_EvE_le`), and `L_0` and `ε_0` for the event `G`.
  ⟨P.kstateBatch δ s t p J, fun ext hext => P.rbrBatch_core δ s t p _ J hδ
    (fun j hj1 hjr => one_le_of_bound (ht j hj1 hjr)) hp
    (P.prob_EvE_le hδ s L ε t (fun j _ hjr => hL j hjr) (fun j _ hjr => hε j hjr) ht)
    (hL 0 (Nat.zero_le _)) (hε 0 (Nat.zero_le _)) ext hext⟩

/-- **Theorem 4.6 for the form without a new oracle, round-by-round knowledge soundness** (the
first part). -/
theorem beepBatch_rbr_proof (J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) (L : ℕ → ℕ) (ε : ℕ → ℝ)
    (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hε : ∀ j, j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    (P.beepBatch J).RBRKnowledgeSound P.StateWitBatch
      (relJRelaxed (P.code 0).enc J (P.δAt δ s 0)) (relRelaxed (P.code P.r) δ)
      (P.errorsBatch (L 0) (ε 0) (P.epsDeep δ s (fun _ => Fintype.card F) L ε t) t p) := by
  -- The state function of the statement above, with the extractor `extAtBatch`.
  obtain ⟨st, h⟩ := P.beepBatch_rbr_of_isExtractor_proof J hδ s L ε t p hL hε ht hp
  exact ⟨st, P.extAtBatch J s, h _ (P.isExtractorBatch_extAtBatch δ s J)⟩

/-- **Theorem 4.6 for the form without a new oracle, the second part, for every extractor that
solves the system of the proof.** -/
theorem beepBatch_rbr_mca_of_isExtractor_proof (J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ)
    (L : ℕ → ℕ) (ε εM : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ) (hΔ : P.LtMinDist (P.δAt δ s 0))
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
  -- As the first part, with the thresholds `T_j = t_j + 2 L_{j-1} ≥ 1` and the bounds
  -- `η_j = ε_j^DEEP` of the second part (`prob_EvE_mca_le`).
  ⟨P.kstateBatch δ s (fun j => t j + 2 * L (j - 1)) p J, fun ext hext =>
    P.rbrBatch_core δ s (fun j => t j + 2 * L (j - 1)) p _ J hδ
      (P.one_le_mca_threshold s L t ht) hp
      (P.prob_EvE_mca_le hδ s L ε εM t hΔ hL hMCA (fun j _ hjr => hε j hjr) ht)
      (hL 0 (Nat.zero_le _)) (hε 0 (Nat.zero_le _)) ext hext⟩

/-- **Theorem 4.6 for the form without a new oracle, round-by-round knowledge soundness with the
MCA errors** (the second part). -/
theorem beepBatch_rbr_mca_proof (J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) (L : ℕ → ℕ)
    (ε εM : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ) (hΔ : P.LtMinDist (P.δAt δ s 0))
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
        (fun j => t j + 2 * L (j - 1)) p) := by
  -- The state function of the statement above, with the extractor `extAtBatch`.
  obtain ⟨st, h⟩ :=
    P.beepBatch_rbr_mca_of_isExtractor_proof J hδ s L ε εM t p hΔ hL hMCA hε ht hp
  exact ⟨st, P.extAtBatch J s, h _ (P.isExtractorBatch_extAtBatch δ s J)⟩

/-- The form without a new oracle has `r + 2 = log k + 2` rounds. -/
theorem beepBatch_rounds_proof (J : ℕ) : (P.beepBatch J).rounds = P.r + 2 := rfl

/-! ### The two parts of Theorem 4.6 for the general form -/

section FormSwitchParts

-- The code `Ĉ`, given by its encoding map on the positions `ιh`.
variable {ιh : Type} [Fintype ιh] [Nonempty ιh] (encHat : (Row P.r 0 × κ → F) →ₗ[F] (ιh → F))

/-- An extractor of the general form that solves the system of the paper's proof exists. -/
theorem exists_isExtractorSwitch_proof (Q J : ℕ) (δ : ℝ) (s : ℕ) :
    ∃ ext : (P.beepSwitch encHat Q J).Extractor P.StateWitSwitch,
      P.IsExtractorSwitch encHat Q J δ s ext :=
  ⟨P.extAtSwitch encHat Q J s, P.isExtractorSwitch_extAtSwitch δ s encHat Q J⟩

/-- **Theorem 4.6, the first part, for every extractor that solves the system of the proof** (the
general form of Construction 4.3). -/
theorem beepSwitch_rbr_of_isExtractor_proof (Q J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) {δh : ℝ}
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
  -- The state function of the proof, and `rbrSwitch_core` with the thresholds `T_j = t_j ≥ 1`,
  -- the bounds `η_j = ε_j^DEEP` (`prob_EvE_le`), and `L_0` and `ε_0` for the event `G`.
  ⟨P.kstateSwitch δ s t p encHat Q J δh, fun ext hext =>
    P.rbrSwitch_core δ s t p _ encHat Q J δh hδ hδh
      (fun j hj1 hjr => one_le_of_bound (ht j hj1 hjr)) hp
      (P.prob_EvE_le hδ s L ε t (fun j _ hjr => hL j hjr) (fun j _ hjr => hε j hjr) ht)
      (hL 0 (Nat.zero_le _)) (hε 0 (Nat.zero_le _)) ext hext⟩

/-- **Theorem 4.6, round-by-round knowledge soundness** (the first part, for the general form of
Construction 4.3). -/
theorem beepSwitch_rbr_proof (Q J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) {δh : ℝ} (hδh : δh ≤ 1)
    (L : ℕ → ℕ) (ε : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hL : ∀ j, j ≤ P.r → (P.code j).ListDecodable (P.δAt δ s j) (L j))
    (hε : ∀ j, j ≤ P.r → (P.code j).IsErrorBound (ε j))
    (ht : ∀ j, 1 ≤ j → j ≤ P.r →
      Scalar.boundN (Fintype.card ι) (P.δAt δ s j) s + 1 ≤ t j)
    (hp : ∀ j, 2 ≤ j → j ≤ P.r → 0 < p j) :
    (P.beepSwitch encHat Q J).RBRKnowledgeSound P.StateWitSwitch (relJRelaxed encHat J δh)
      (relRelaxed (P.code P.r) δ)
      (P.errorsSwitch (L 0) (ε 0) δh Q (P.epsDeep δ s (fun _ => Fintype.card F) L ε t) t p) := by
  -- The state function of the statement above, with the extractor `extAtSwitch`.
  obtain ⟨st, h⟩ :=
    P.beepSwitch_rbr_of_isExtractor_proof encHat Q J hδ s hδh L ε t p hL hε ht hp
  exact ⟨st, P.extAtSwitch encHat Q J s, h _ (P.isExtractorSwitch_extAtSwitch δ s encHat Q J)⟩

/-- **Theorem 4.6, the second part, for every extractor that solves the system of the proof**
(the general form of Construction 4.3). -/
theorem beepSwitch_rbr_mca_of_isExtractor_proof (Q J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ)
    {δh : ℝ} (hδh : δh ≤ 1) (L : ℕ → ℕ) (ε εM : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ)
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
  -- As the first part, with the thresholds `T_j = t_j + 2 L_{j-1} ≥ 1` and the bounds
  -- `η_j = ε_j^DEEP` of the second part (`prob_EvE_mca_le`).
  ⟨P.kstateSwitch δ s (fun j => t j + 2 * L (j - 1)) p encHat Q J δh, fun ext hext =>
    P.rbrSwitch_core δ s (fun j => t j + 2 * L (j - 1)) p _ encHat Q J δh hδ hδh
      (P.one_le_mca_threshold s L t ht) hp
      (P.prob_EvE_mca_le hδ s L ε εM t hΔ hL hMCA (fun j _ hjr => hε j hjr) ht)
      (hL 0 (Nat.zero_le _)) (hε 0 (Nat.zero_le _)) ext hext⟩

/-- **Theorem 4.6, round-by-round knowledge soundness with the MCA errors** (the second part, for
the general form of Construction 4.3). -/
theorem beepSwitch_rbr_mca_proof (Q J : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) (s : ℕ) {δh : ℝ}
    (hδh : δh ≤ 1) (L : ℕ → ℕ) (ε εM : ℕ → ℝ) (t : ℕ → ℕ) (p : ℕ → ℝ)
    (hΔ : P.LtMinDist (P.δAt δ s 0))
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
        (fun j => t j + 2 * L (j - 1)) p) := by
  -- The state function of the statement above, with the extractor `extAtSwitch`.
  obtain ⟨st, h⟩ := P.beepSwitch_rbr_mca_of_isExtractor_proof encHat Q J hδ s hδh L ε εM t p
    hΔ hL hMCA hε ht hp
  exact ⟨st, P.extAtSwitch encHat Q J s, h _ (P.isExtractorSwitch_extAtSwitch δ s encHat Q J)⟩

/-- Construction 4.3 has `r + 3 = log k + 3` rounds. -/
theorem beepSwitch_rounds_proof (Q J : ℕ) : (P.beepSwitch encHat Q J).rounds = P.r + 3 := rfl

end FormSwitchParts

end Setup

/-! ### Definition 2.12 with an extractor that is not bounded -/

-- Switch off, for the next theorem, Mathlib's warning on a name in which a part is repeated
-- (here `IOR`, in `BEEP.IOR.IOR.rbrKnowledgeSound_iff_proof`). It has no effect on the proof.
set_option linter.dupNamespace false in
/-- **Definition 2.12 with an extractor that is any function.** When every type of knowledge
state witnesses is nonempty, round-by-round knowledge soundness says that, for some knowledge
state function, in every round the probability that some witness has state `1` after the
verifier's message while no witness has state `1` before it is at most the error of the round. -/
theorem IOR.rbrKnowledgeSound_iff_proof {Inp Orc Wit Inp' Orc' Wit' : Type}
    (I : IOR Inp Orc Wit Inp' Orc' Wit') (W : ℕ → Type) [∀ j, Nonempty (W j)]
    (Rel : Set (Inp × Orc × W 0)) (Rel' : Set (Inp' × Orc' × W I.rounds)) (κ : ℕ → ℝ) :
    I.RBRKnowledgeSound W Rel Rel' κ ↔
      ∃ st : KState I W Rel Rel', ∀ j, j < I.rounds → ∀ (inp : Inp) (orc : Orc)
        (tr : Transcript I.Msg I.Chal j) (msg : I.Msg j),
        ((univ.filter fun c : I.Chal j =>
            (∃ w : W (j + 1), st.atProver (j + 1) inp orc (tr, msg, c) w) ∧
              ∀ w' : W j, ¬ st.atVerifier j inp orc tr msg w').card : ℝ) /
          Fintype.card (I.Chal j) ≤ κ j := by
  constructor
  · -- Let `st` and `ext` satisfy the condition of Definition 2.12 (`h`). We keep `st`, and bound
    -- the probability of the statement by the one of the definition.
    rintro ⟨st, ext, h⟩
    refine ⟨st, fun j hj inp orc tr msg => le_trans ?_ (h j hj inp orc tr msg)⟩
    -- The two probabilities have the same denominator, so it is enough that the event of the
    -- statement is contained in the event of the definition.
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun c hc => ?_))
      (Nat.cast_nonneg _)
    rw [mem_filter] at hc ⊢
    -- Let `c` be in the first event: `w` has state `1` after `c`, and no witness has state `1`
    -- before `c` (`hall`). In particular the witness extracted from `w` has state `0`.
    obtain ⟨-, ⟨w, hw⟩, hall⟩ := hc
    exact ⟨mem_univ c, w, hall _, hw⟩
  · -- Conversely, let `st` satisfy the condition of the statement (`h`). Take the extractor that
    -- outputs a witness with state `1` before the verifier's message whenever there is one
    -- (`Classical.epsilon`, the axiom of choice); it does not use `c` or `w`.
    rintro ⟨st, h⟩
    refine ⟨st, fun j inp orc tr msg _ _ =>
      Classical.epsilon fun w' : W j => st.atVerifier j inp orc tr msg w',
      fun j hj inp orc tr msg => le_trans ?_ (h j hj inp orc tr msg)⟩
    -- Again it is enough that the event of the definition is contained in the event of the
    -- statement.
    refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun c hc => ?_))
      (Nat.cast_nonneg _)
    rw [mem_filter] at hc ⊢
    -- Let `c` be in the event of the definition: `w` has state `1` after `c`, and the extracted
    -- witness has state `0` (`hnot`). Then no witness `w'` has state `1` before `c`: otherwise
    -- the extracted witness would have state `1` (`Classical.epsilon_spec`).
    obtain ⟨-, w, hnot, hw⟩ := hc
    exact ⟨mem_univ c, ⟨w, hw⟩, fun w' hw' => hnot (Classical.epsilon_spec ⟨w', hw'⟩)⟩

end BEEP.IOR
