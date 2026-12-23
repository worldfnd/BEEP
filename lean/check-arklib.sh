#!/bin/sh
# [AI-drafted (claude-fable-5-2), 2026-12-22, at the author's request, which was to write a version of the
# formalization of the BEEP IOR that uses ArkLib, as an alternative to the definitions of Section 2.4 that
# BEEP/Fold/Defs.lean formalizes itself: this script checks the new folder BEEP/IORArkLib, as check.sh checks
# the other three folders; please review]
# [AI-revised (claude-fable-5-2), 2026-12-22, later, after two reads by separate agents: the statements on
# knowledge soundness for the extractors of the paper's proof and their examples, the step that compares the
# statements with those of BEEP/Fold, the examples of ArkLib's two equivalences, and the wording of this header;
# please review]
# [AI-revised (claude-fable-5-2), 2026-12-22, after the author renamed the folder BEEP/Fold to BEEP/IOR (commit
# 452e687): the names of the folder, of its namespace (BEEP.IOR) and of the file of examples that check.sh
# leaves (ExamplesIOR.lean), in the script and in the description below. The steps and the examples are
# unchanged. The two entries above keep the name of that day; please review]
# [AI-revised (claude-fable-5-2), 2026-12-22, later, at the author's request, which was to make the folder
# BEEP/IORArkLib self-contained, with only what the statement of the main theorem needs in its file of
# definitions and the rest in its file of proofs: the script no longer runs check.sh, and it reads nothing of
# BEEP/IOR. It compiles BEEP/Scalar itself, in a scratch folder of its own. The file of examples has its own
# copy of the example data, which it imported from the examples of BEEP/IOR before, and it applies the theorems
# of Proof.lean for the paper's definitions, which were statements of BEEP/IOR/Theorem.lean and of the
# Theorem.lean of this folder. The step that compared the statements with those of BEEP/IOR is gone, and a new
# step verifies that every declaration of Defs.lean is needed by a statement of Theorem 4.6. The entries above
# describe the script of their day; please review]
# [AI-revised (claude-fable-5-2), 2026-12-22, later still, after the author found that the definitions and the
# statements of BEEP/IORArkLib were long to review: the folder now has two files of definitions and two of
# statements (Defs.lean and Theorem.lean for Theorem 4.6 for Construction 4.3 with its three first rounds,
# Extra/Defs.lean and Extra/Theorem.lean for the rest), and the script checks the five files. Steps 6 and 7 are
# run for each pair: no statement of Theorem.lean may mention a declaration of Extra/Defs.lean, and each file
# of definitions has only what the statements of its file of statements need. The examples and the list of the
# axioms are those of the script before, with the names of the files updated. A separate agent then read the
# script, and the tests of step 1 on the text of the files were made stricter (a command followed by a
# precedence or by a bracket, the modifiers `noncomputable` and `scoped[...]`, `run_cmd`, an `import` that is
# not at the start of its line, the classes of the instances of Extra/Defs.lean, no private declaration in a
# file of definitions), and steps 6 and 7 now check the numbers of the theorems and of the declarations. The
# entries above describe the script of their day; please review]
# Checks BEEP/IORArkLib, which states and proves Theorem 4.6 of the BEEP paper (paper/main.typ) with the
# definitions of ArkLib, in about a minute on an idle machine. Inside this repository the folder builds
# on BEEP/Scalar (the codes and the notions of Section 3, and Theorem 3.4) and on nothing else: this script does
# not run check.sh, and it reads no file of BEEP/IOR or of BEEP/Affine. It needs the compiled Mathlib and the
# compiled ArkLib of the Lake project (this folder, or the folder given in the environment variable
# BEEP_LAKE_DIR): step 2 says which modules, and how to compile them. Every `lean` call passes the options of
# lakefile.toml, `-DautoImplicit=false -DrelaxedAutoImplicit=false`.
# The folder has five files. Defs.lean and Theorem.lean have Theorem 4.6 for Construction 4.3 with its three
# first rounds: three statements, and the definitions that they need. Extra/Defs.lean and Extra/Theorem.lean
# have the other definitions and the 43 other statements (the two special cases of the last paragraph of the
# theorem, the extractors of the paper's proof, knowledge soundness, the composition, the reading aids).
# Proof.lean has the proofs of both files of statements.
#   1. BEEP/IORArkLib/Defs.lean imports BEEP/Scalar/Defs.lean and ArkLib's definition of round-by-round knowledge
#      soundness, and nothing else; Extra/Defs.lean imports Defs.lean only; Proof.lean imports Defs.lean,
#      Extra/Defs.lean, BEEP/Scalar/Theorem.lean (Theorem 3.4), one file of VCVio and four of ArkLib;
#      Theorem.lean and Extra/Theorem.lean import Proof.lean only. The three files of BEEP/Scalar have the
#      imports that check.sh asks for: Defs.lean imports Mathlib only, Proof.lean imports Defs.lean, and
#      Theorem.lean imports Proof.lean. The three files that the two files of statements import, directly or
#      not, and that are not files of definitions (Proof.lean, BEEP/Scalar/Proof.lean and
#      BEEP/Scalar/Theorem.lean) contain definitions and theorems only (no notation, no instance, no attribute,
#      no axiom, no `abbrev`), so they cannot change how a statement is read. Theorem.lean also imports
#      Extra/Defs.lean, through Proof.lean: besides definitions that file may declare `abbrev`s and instances of
#      Fintype and of Nonempty, and nothing else of that list, and step 6 verifies that no statement of
#      Theorem.lean mentions a declaration of it. The two files of definitions have no private declaration,
#      which step 7 would not count. These are tests on the text: a line that starts with one of these commands
#      is rejected, also after a modifier and when a precedence or a bracket follows the command; a command
#      after a docstring or after `open ... in` on the same line is not seen;
#   2. the modules of ArkLib and of VCVio that the folder imports can be imported from the Lake project;
#   3. the eight files type-check from an empty scratch folder: those of BEEP/Scalar in the order Defs.lean,
#      Proof.lean, Theorem.lean, and then those of BEEP/IORArkLib in the order Defs.lean, Extra/Defs.lean,
#      Proof.lean, Theorem.lean, Extra/Theorem.lean (no output from Lean means success);
#   4. examples apply the theorems to concrete data, with every hypothesis proved: k = 2 rows, the Reed-Solomon
#      code of dimension 2 on four points of ZMod 5, the chain of zero evaders made of the univariate evader
#      with one sample on the 2 × 2 messages and on their rows (the link map is ψ(b, b') = b + z² b'), δ = 1/4
#      and no agreement loss. The file has two parts.
#      The first part has the data, and it applies the theorems of Proof.lean for the paper's own definitions of
#      completeness and of round-by-round knowledge soundness (Definitions 2.9 and 2.12, which Proof.lean
#      defines): for each of the three forms of Construction 4.3, completeness, the two parts of Theorem 4.6,
#      and the two parts for every extractor of the paper's proof. In the first part of the theorem the list
#      sizes are 1 (unique decoding, proved), the error bound of the evader of level 1 is 1/5 (proved) and
#      t_1 = 5, and the file proves the values of the errors: κ_sample = 5/12 and κ_fold,1 = 4/5 for the basic
#      form; κ_pin + κ_sample = 11/12, κ_batch = 1/5 and κ_fold,1 = 4/5 without a new oracle (three linear
#      constraints); and 11/12, κ_query = 1/4, 1/5 and 4/5 for Construction 4.3 (the code Ĉ is C^{≡2} on its 8
#      entries, with two queries, three linear constraints and δ̂ = 1/2). All are below 1; a bound of 1 or more
#      would hold for every verifier. The second part of the theorem is applied with the trivial MCA error 1,
#      t_1 = 3 and the relative minimum distance 3/4 of the code (proved); no error is computed for it, so
#      these examples show only that its hypotheses can be met. This part also applies the reading aids of
#      Extra/Theorem.lean (the numbers of rounds, the relations for J linear constraints, the second line of the
#      system of the extractor, the folds, the number of rows) and the three theorems that say that the
#      extractors of the paper's proof exist. A second setup with k = 4 rows, the agreement loss 1 and
#      p_2 = 1/2 shows that the hypotheses can be met with two folds.
#      The second part applies the statements of Theorem.lean and Extra/Theorem.lean, on ArkLib's notions. For the
#      basic form: ArkLib's perfect completeness; ArkLib's round-by-round knowledge soundness with the errors of
#      the first part of Theorem 4.6, and a proof that these errors are 5/12 on the verifier's message number 1
#      and 4/5 on the number 3, the only two challenges; ArkLib's theorem that this statement, in which the
#      extractor is any function, is equivalent to round-by-round soundness for the languages of the two
#      relations; the same statement for the empty shared oracle; the same errors for the extractor made from
#      an extractor of the paper's proof, which exists; and knowledge soundness with the sum 73/60 of the two
#      errors, which is above 1 (the theorem applies; the bound is not useful), for some extractor and for the
#      extractor made from one of the paper's proof. For the two other forms: completeness, and the first part
#      with the errors above, by the number of the verifier's message. Each of the other statements of
#      Theorem 4.6 is applied once, and six of them to the setup with two folds. Composition, as in Lemma 2.13,
#      with BEEP as the first protocol: round-by-round knowledge soundness, for any second verifier that has
#      ArkLib's round-by-round knowledge soundness from the relaxed relation R_C^δ.
#      The second part also applies the ten general theorems of Proof.lean, which compare the definitions of
#      Section 2.4 with ArkLib's for every protocol: the theorems that give ArkLib's statements from
#      Definitions 2.9 and 2.12; the composition for completeness, for any second protocol that is complete
#      from the relation R_C; and the two theorems in ArkLib's interaction layer, for the three forms
#      (completeness, and round-by-round knowledge soundness with the errors of the first part). For the basic
#      form it also applies ArkLib's theorem that the second of these is equivalent to the statement above in
#      which the extractor is any function;
#   5. the axioms of the 3 theorems of Theorem.lean and of the 43 theorems of Extra/Theorem.lean, of the
#      definitions and the lemmas of Defs.lean, Extra/Defs.lean and Proof.lean listed below (among them the ten
#      general theorems of Proof.lean and its fifteen theorems for the paper's definitions), and of the theorems
#      of the examples are printed (by the file of the examples), and none may depend on an axiom other than
#      propext, Classical.choice and Quot.sound;
#   6. the statement of each of the three theorems of BEEP/IORArkLib/Theorem.lean mentions only declarations of
#      BEEP/IORArkLib/Defs.lean and BEEP/Scalar/Defs.lean, and of ArkLib, VCVio and Mathlib: to know what these
#      theorems say, it is enough to read these two files of definitions, Theorem.lean, and ArkLib's
#      definitions, and nothing of Extra/Defs.lean. The statements of Extra/Theorem.lean may mention the
#      declarations of Extra/Defs.lean as well. Each theorem of the two files depends only on these three
#      axioms, and the two files have 3 and 43 theorems and declare nothing else;
#   7. each file of definitions has only what its statements need. Every declaration of Defs.lean is mentioned
#      in one of the three statements of Theorem.lean, or in a declaration of Defs.lean that one of them needs.
#      Every declaration of Extra/Defs.lean is mentioned in one of the 24 statements of Theorem 4.6 of
#      Extra/Theorem.lean (those whose names start with beepSwitch_, beepBatch_ or beep_), or in a declaration
#      of Extra/Defs.lean that one of them needs. So neither file has anything that could be in Proof.lean.
#      The two files have 57 and 35 declarations.
# The compiled files and the example files go to the folder $TMPDIR/beep-lean-check-arklib (or
# /tmp/beep-lean-check-arklib); nothing is written next to this script.
# Do not run it while a benchmark campaign holds /tmp/bitz-bench.lock.
set -e
HERE="$(cd "$(dirname "$0")" && pwd)"
# The Lake project whose Lean toolchain, compiled Mathlib and compiled ArkLib are used.
LAKE_DIR="${BEEP_LAKE_DIR:-$HERE}"
# The scratch folder of this script. check.sh has its own (beep-lean-check), so the two do not interfere.
OUT="${TMPDIR:-/tmp}/beep-lean-check-arklib"
# The modules of ArkLib and of VCVio that BEEP/IORArkLib imports.
DEFS_DEPS="ArkLib.OracleReduction.Security.RoundByRound"
PROOF_DEPS="VCVio.OracleComp.Constructions.SampleableType.Measure
ArkLib.OracleReduction.Security.GuardedBridges
ArkLib.OracleReduction.Composition.Sequential.Append.GuardedRoundByRound
ArkLib.OracleReduction.Composition.Sequential.GuardedCompleteness
ArkLib.Interactive.Legacy.Security"
if [ -e /tmp/bitz-bench.lock ]; then
  echo "a benchmark campaign holds /tmp/bitz-bench.lock; not checking now" >&2
  exit 1
fi
if ! command -v lake > /dev/null; then
  echo "lake is not on the PATH (elan installs it in ~/.elan/bin)" >&2
  exit 1
fi
echo "== the imports of the eight files; the files of proofs have definitions and theorems only, and Extra/Defs.lean definitions, abbrevs and instances of Fintype and Nonempty only"
# The `import` lines that a file must have, one per line: `imports_of FILE` prints those that it has.
imports_of() {
  grep -E '^[[:space:]]*((public|meta|private)[[:space:]]+)*import([[:space:]]|$)' "$HERE/BEEP/$1.lean" || true
}
must_import() {
  if [ "$(imports_of "$1")" != "$2" ]; then
    echo "BEEP/$1.lean must have these imports and no other: $2" >&2
    exit 1
  fi
}
must_import IORArkLib/Defs "import BEEP.Scalar.Defs
$(for m in $DEFS_DEPS; do echo "import $m"; done)"
must_import IORArkLib/Extra/Defs "import BEEP.IORArkLib.Defs"
must_import IORArkLib/Proof "import BEEP.IORArkLib.Defs
import BEEP.IORArkLib.Extra.Defs
import BEEP.Scalar.Theorem
$(for m in $PROOF_DEPS; do echo "import $m"; done)"
must_import IORArkLib/Theorem "import BEEP.IORArkLib.Proof"
must_import IORArkLib/Extra/Theorem "import BEEP.IORArkLib.Proof"
must_import Scalar/Defs "import Mathlib"
must_import Scalar/Proof "import BEEP.Scalar.Defs"
must_import Scalar/Theorem "import BEEP.Scalar.Proof"
# A command that could change the meaning of a later file: none is allowed in a file that a file of statements
# imports and that is not a file of definitions. This is the test of check.sh, made stricter: a line is also
# rejected when the command is followed by a precedence or by a bracket (`infixl:65`, `attribute[instance]`),
# after the modifiers `noncomputable`, `nonrec` and `scoped[...]`, and for `run_cmd`.
for f in IORArkLib/Proof Scalar/Proof Scalar/Theorem; do
  if grep -n -E '^[[:space:]]*(@\[|((local|scoped|private|protected|unsafe|partial|noncomputable|nonrec)[[:space:]]+|scoped\[[^]]*\][[:space:]]*)*(notation|infix|infixl|infixr|prefix|postfix|macro|macro_rules|syntax|elab|elab_rules|instance|attribute|axiom|opaque|export|initialize|declare_syntax_cat|binder_predicate|unif_hint|deriving|abbrev|alias|run_cmd|run_elab|run_meta)([^[:alnum:]_.]|$))' \
      "$HERE/BEEP/$f.lean"; then
    echo "BEEP/$f.lean must contain definitions and theorems only" >&2
    exit 1
  fi
done
# Extra/Defs.lean is a file of definitions that Theorem.lean imports, through Proof.lean, although no statement
# of Theorem.lean may mention a declaration of it (step 6). Besides definitions it may declare instances and
# `abbrev`s, and none of the other commands of the list above.
if grep -n -E '^[[:space:]]*(@\[|((local|scoped|private|protected|unsafe|partial|noncomputable|nonrec)[[:space:]]+|scoped\[[^]]*\][[:space:]]*)*(notation|infix|infixl|infixr|prefix|postfix|macro|macro_rules|syntax|elab|elab_rules|attribute|axiom|opaque|export|initialize|declare_syntax_cat|binder_predicate|unif_hint|deriving|alias|run_cmd|run_elab|run_meta)([^[:alnum:]_.]|$))' \
    "$HERE/BEEP/IORArkLib/Extra/Defs.lean"; then
  echo "BEEP/IORArkLib/Extra/Defs.lean must contain definitions, instances and abbrevs only" >&2
  exit 1
fi
# Its instances are instances of Fintype and of Nonempty, and the line of the word `instance` says so. (An
# instance of a coercion class would be unfolded in a statement that uses it, and would leave no name for
# step 6 to find.)
if grep -n -E '^[[:space:]]*(((local|scoped|private|protected|unsafe|partial|noncomputable|nonrec)[[:space:]]+|scoped\[[^]]*\][[:space:]]*)*)instance([[:space:](:]|$)' \
    "$HERE/BEEP/IORArkLib/Extra/Defs.lean" | grep -v -E '(:|→) (Fintype|Nonempty) \('; then
  echo "an instance of BEEP/IORArkLib/Extra/Defs.lean must be an instance of Fintype or of Nonempty" >&2
  exit 1
fi
# A private declaration of a file of definitions would not be counted in step 7: there is none.
for f in IORArkLib/Defs IORArkLib/Extra/Defs; do
  if grep -n -E '^[[:space:]]*private([[:space:]]|$)' "$HERE/BEEP/$f.lean"; then
    echo "BEEP/$f.lean must not have a private declaration" >&2
    exit 1
  fi
done
# Start from an empty scratch folder, so that nothing compiled earlier is used.
rm -rf "$OUT"
mkdir -p "$OUT/BEEP/Scalar" "$OUT/BEEP/IORArkLib/Extra"
cd "$LAKE_DIR"
# `lean` with the options of lakefile.toml and with the compiled modules of $OUT on its search path, in front of
# those of Mathlib and of ArkLib (the function of check.sh).
lean_with_beep() {
  lake env sh -c 'out="$1"; shift; LEAN_PATH="$out:$LEAN_PATH" exec lean -DautoImplicit=false -DrelaxedAutoImplicit=false "$@"' sh "$OUT" "$@"
}
echo "== the modules of ArkLib and of VCVio that BEEP/IORArkLib imports can be imported from $LAKE_DIR"
for m in $DEFS_DEPS $PROOF_DEPS; do echo "import $m"; done > "$OUT/ImportArkLib.lean"
if ! lean_with_beep "$OUT/ImportArkLib.lean"; then
  echo "these modules are not compiled in $LAKE_DIR. To compile them, run there (or set BEEP_LAKE_DIR):" >&2
  echo "  lake exe cache get && lake build $(echo $DEFS_DEPS $PROOF_DEPS)" >&2
  exit 1
fi
# `-R` gives the folder from which the module name of a file is computed (BEEP.IORArkLib.Defs, ...), and `-o`
# writes the compiled module, which the later files and the later steps import.
for m in Scalar/Defs Scalar/Proof Scalar/Theorem IORArkLib/Defs IORArkLib/Extra/Defs IORArkLib/Proof \
    IORArkLib/Theorem IORArkLib/Extra/Theorem; do
  echo "== type-checking BEEP/$m.lean"
  lean_with_beep -R "$HERE" -o "$OUT/BEEP/$m.olean" "$HERE/BEEP/$m.lean"
done
# Runs a file of examples that ends with `#print axioms` commands and shows its output. Lean breaks a report of
# more than 120 characters after each comma, and the names of this folder are long, so the lines that start with
# a space are first joined to the line before them. It stops if a line of the output is then neither
# "'<name>' depends on axioms: [...]" with axioms among propext, Classical.choice and Quot.sound, nor
# "'<name>' does not depend on any axioms".
run_examples() {
  lean_with_beep "$1" > "$1.raw" 2>&1 || { cat "$1.raw"; exit 1; }
  awk 'NR > 1 && /^ / { printf "%s", $0; next } NR > 1 { print "" } { printf "%s", $0 } END { if (NR > 0) print "" }' \
    "$1.raw" > "$1.out"
  cat "$1.out"
  if grep -v -E -e "^'.+' (does not depend on any axioms|depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\])\$" \
      "$1.out" | grep -q .; then
    echo "unexpected output above: an error, a warning, or an axiom other than the three standard ones" >&2
    exit 1
  fi
}
echo "== examples and axioms of BEEP/IORArkLib (file $OUT/ExamplesIORArkLib.lean)"
{
  cat <<'EOF'
import BEEP.IORArkLib.Theorem
import BEEP.IORArkLib.Extra.Theorem

namespace BEEP.IORArkLib

/-! ## The first part: the example data, and the theorems of `Proof.lean` for the paper's
definitions

The setup, the proofs of the hypotheses of Theorem 4.6 and the values of the errors. The
theorems whose names end with `_proof` are theorems of `BEEP/IORArkLib/Proof.lean`. Those that
this part applies are Theorem 4.6 for the paper's own definitions of completeness and of
round-by-round knowledge soundness (`IOR.Complete`, `IOR.RBRKnowledgeSound`, `KState` and
`IOR.RBRErrors`, which that file defines). The other theorems that this part applies are
statements of `BEEP/IORArkLib/Extra/Theorem.lean`: the reading aids, and the theorems that say
that the extractors of the paper's proof exist. The second part applies the statements of that
file and of `BEEP/IORArkLib/Theorem.lean` that are about ArkLib's definitions. -/

section Data

open Finset Classical

-- `ZMod 5` is a field, since 5 is prime.
instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

-- The Reed-Solomon code of dimension 2 on the points 0, 1, 2, 3 of `ZMod 5`: the message
-- `(w₀, w₁)` is encoded as the word with entries `w₀ + w₁ · i`.
def encRS : (Fin 2 → ZMod 5) →ₗ[ZMod 5] (Fin 4 → ZMod 5) where
  toFun w := fun i => w 0 + w 1 * ((i : ℕ) : ZMod 5)
  map_add' := by intro v w; funext i; simp only [Pi.add_apply]; ring
  map_smul' := by
    intro a w; funext i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem encRS_apply (w : Fin 2 → ZMod 5) (i : Fin 4) :
    encRS w i = w 0 + w 1 * ((i : ℕ) : ZMod 5) := rfl

-- Two distinct positions are two distinct points of `ZMod 5`.
theorem point_sub_ne_zero :
    ∀ i j : Fin 4, i ≠ j → ((i : ℕ) : ZMod 5) - ((j : ℕ) : ZMod 5) ≠ 0 := by decide

-- Two messages whose codewords agree at two distinct positions are equal.
theorem encRS_eq_of_agree {w w' : Fin 2 → ZMod 5} {i j : Fin 4} (hij : i ≠ j)
    (hi : encRS w i = encRS w' i) (hj : encRS w j = encRS w' j) : w = w' := by
  rw [encRS_apply, encRS_apply] at hi hj
  have h1 : (w 1 - w' 1) * (((i : ℕ) : ZMod 5) - ((j : ℕ) : ZMod 5)) = 0 := by
    linear_combination hi - hj
  have hw1 : w 1 = w' 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right (point_sub_ne_zero i j hij))
  have hw0 : w 0 = w' 0 := by rw [hw1] at hi; exact add_right_cancel hi
  funext k
  fin_cases k
  · exact hw0
  · exact hw1

theorem encRS_injective : Function.Injective encRS := fun v w h =>
  encRS_eq_of_agree (i := 0) (j := 1) (by decide) (congrFun h 0) (congrFun h 1)

-- A chain of zero evaders for `k = 2` (`r = 1`), with `Z = ZMod 5` and one sample (`m_j = 1`).
-- At a level `j ≥ 1` a message has one row `(g₀, g₁)`, and `φ_z(g) = g₀ + g₁ z` (the univariate
-- zero evader). The row is written `fun _ => false`: a row of level `j ≥ 1` has no bits.
def evTop (j : ℕ) (z : ZMod 5) : (Row 1 j × Fin 2 → ZMod 5) →ₗ[ZMod 5] (Fin 1 → ZMod 5) where
  toFun g := fun _ => g (fun _ => false, 0) + g (fun _ => false, 1) * z
  map_add' := by intro v w; funext _; simp only [Pi.add_apply]; ring
  map_smul' := by
    intro a w; funext _; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

-- At level `0` a message has two rows, and `φ_z(g) = φ_z(g_{1*}) + z² φ_z(g_{2*})`, which is
-- the univariate zero evader `g₁₀ + g₁₁ z + g₂₀ z² + g₂₁ z³`.
def evBottom (z : ZMod 5) : (Row 1 0 × Fin 2 → ZMod 5) →ₗ[ZMod 5] (Fin 1 → ZMod 5) where
  toFun g := evTop 1 z (halfM false g) + z ^ 2 • evTop 1 z (halfM true g)
  map_add' := by
    intro v w
    have h : ∀ c, halfM c (v + w) = halfM c v + halfM c w := fun _ => rfl
    rw [h, h, map_add, map_add, smul_add]
    abel
  map_smul' := by
    intro a w
    have h : ∀ c, halfM c (a • w) = a • halfM c w := fun _ => rfl
    rw [h, h, map_smul, map_smul, RingHom.id_apply, smul_add, smul_comm a (z ^ 2)]

def evChain : (j : ℕ) → ZMod 5 → (Row 1 j × Fin 2 → ZMod 5) →ₗ[ZMod 5] (Fin 1 → ZMod 5)
  | 0, z => evBottom z
  | j + 1, z => evTop (j + 1) z

-- The data of Section 4.1: the code, `r = 1`, the chain, and the link map
-- `ψ_{1,z}(b, b') = b + z² b'`. The equality of Definition 4.1 holds by the definition of
-- `evBottom`.
def setupFold : Setup (ZMod 5) (Fin 2) (Fin 4) (ZMod 5) where
  enc := encRS
  enc_inj := encRS_injective
  r := 1
  m := fun _ => 1
  φ := evChain
  ψ := fun _ z b b' => b + z ^ 2 • b'
  link := by
    intro j hj z g
    have hj0 : j = 0 := by omega
    subst hj0
    rfl

-- A word or a message of level 1 has one row.
theorem row_eq (b : Row setupFold.r 1) : b = fun _ => false := by
  funext i
  exact absurd i.isLt (by simp [setupFold])

-- `1/5` is an error bound of the zero evader of level 1: a nonzero `(g₀, g₁)` has `g₀ + g₁ z = 0`
-- for at most one `z`.
theorem setupFold_errorBound : (setupFold.code 1).IsErrorBound (1 / 5) := by
  refine ⟨by norm_num, fun v hv => ?_⟩
  have hZ : (Fintype.card (ZMod 5) : ℝ) = 5 := by simp [ZMod.card]
  rw [hZ]
  gcongr
  norm_cast
  rw [card_le_one]
  intro z hz z' hz'
  rw [mem_filter] at hz hz'
  have e : v (fun _ => false, 0) + v (fun _ => false, 1) * z = 0 :=
    congrFun hz.2 (0 : Fin 1)
  have e' : v (fun _ => false, 0) + v (fun _ => false, 1) * z' = 0 :=
    congrFun hz'.2 (0 : Fin 1)
  by_contra hne
  apply hv
  have h1 : v (fun _ => false, 1) * (z - z') = 0 := by linear_combination e - e'
  have hv1 : v (fun _ => false, 1) = 0 :=
    (mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hne)
  have hv0 : v (fun _ => false, 0) = 0 := by rw [hv1] at e; simpa using e
  funext ⟨b, k⟩
  rw [row_eq b]
  fin_cases k
  · exact hv0
  · exact hv1

-- `δ_j = 1/4` for `δ = 1/4` and no agreement loss.
theorem setupFold_δAt (j : ℕ) : setupFold.δAt (1 / 4) 0 j = 1 / 4 := by
  simp [Setup.δAt]

-- Two words on four positions at relative distance at most `1/4` agree outside a set of at most
-- one position.
theorem agree_off_small {A : Type} (u w : Fin 4 → A) (h : Scalar.relDist u w ≤ 1 / 4) :
    ∃ D : Finset (Fin 4), D.card ≤ 1 ∧ ∀ i, i ∉ D → u i = w i := by
  refine ⟨univ.filter fun i : Fin 4 => u i ≠ w i, ?_, ?_⟩
  · unfold Scalar.relDist at h
    rw [Fintype.card_fin] at h
    have h' : ((univ.filter fun i : Fin 4 => u i ≠ w i).card : ℝ) ≤ 1 := by
      have h4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
      rw [h4] at h
      linarith
    exact_mod_cast h'
  · intro i hi
    by_contra hne
    exact hi (mem_filter.mpr ⟨mem_univ _, hne⟩)

-- Unique decoding: `C_1 = C` is `(1/4, 1)`-list decodable. Two codewords that are `1/4`-close to
-- the same word agree on at least two positions, so they are equal.
theorem setupFold_listDecodable : (setupFold.code 1).ListDecodable (1 / 4) 1 := by
  intro w
  rw [card_le_one]
  intro c hc c' hc'
  rw [mem_filter] at hc hc'
  obtain ⟨D, h1, hDa⟩ := agree_off_small _ _ hc.2
  obtain ⟨D', h2, hDa'⟩ := agree_off_small _ _ hc'.2
  have hunion : (D ∪ D').card ≤ 2 := (card_union_le D D').trans (by omega)
  have hcompl : 1 < ((D ∪ D')ᶜ).card := by
    rw [card_compl, Fintype.card_fin]
    omega
  obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp hcompl
  have agree : ∀ x : Fin 4, x ∈ (D ∪ D')ᶜ →
      (setupFold.code 1).enc c x = (setupFold.code 1).enc c' x := by
    intro x hx
    rw [mem_compl, mem_union, not_or] at hx
    rw [hDa x hx.1, hDa' x hx.2]
  -- The rows of the two messages are messages of `C` whose codewords agree at two positions.
  have hrow : (fun k => c (fun _ => false, k)) = fun k => c' (fun _ => false, k) := by
    have ei := congrFun (agree i hi) (fun _ => false)
    have ej := congrFun (agree j hj) (fun _ => false)
    rw [setupFold.code_enc_apply, setupFold.code_enc_apply] at ei ej
    exact encRS_eq_of_agree hij ei ej
  funext ⟨b, k⟩
  rw [row_eq b]
  exact congrFun hrow k

-- The hypotheses of the first part of Theorem 4.6 for `δ = 1/4`, no agreement loss, the list size
-- `L_1 = 1`, the error bound `ε_1 = 1/5` and `t_1 = 5 ≥ N_1 + 1`, where
-- `N_1 = max(2, 1 + 1) = 2`. There is no `p_j` to choose, because `r = 1`.
theorem setupFold_hL (j : ℕ) (hj1 : 1 ≤ j) (hjr : j ≤ setupFold.r) :
    (setupFold.code j).ListDecodable (setupFold.δAt (1 / 4) 0 j) 1 := by
  have hj : j = 1 := le_antisymm hjr hj1
  subst hj
  rw [setupFold_δAt]
  exact setupFold_listDecodable

theorem setupFold_hε (j : ℕ) (hj1 : 1 ≤ j) (hjr : j ≤ setupFold.r) :
    (setupFold.code j).IsErrorBound (1 / 5) := by
  have hj : j = 1 := le_antisymm hjr hj1
  subst hj
  exact setupFold_errorBound

theorem setupFold_ht (t : ℕ) (ht : 3 ≤ t) (j : ℕ) :
    Scalar.boundN (Fintype.card (Fin 4)) (setupFold.δAt (1 / 4) 0 j) 0 + 1 ≤ (t : ℝ) := by
  have h3 : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  rw [setupFold_δAt]
  norm_num [Scalar.boundN]
  linarith

theorem setupFold_hp (j : ℕ) (_ : 2 ≤ j) (_ : j ≤ setupFold.r) : (0 : ℝ) < 1 := by
  norm_num

-- Completeness in the sense of Definition 2.9, for this setup.
example : setupFold.beep.Complete setupFold.relIn (rel (setupFold.code setupFold.r)) :=
  setupFold.beep_complete_proof (le_refl 1)

-- The first part of Theorem 4.6 for Definition 2.12, with every hypothesis proved.
theorem setupFold_rbr :
    setupFold.beep.RBRKnowledgeSound setupFold.StateWit
      (setupFold.relInRelaxed (setupFold.δAt (1 / 4) 0 0))
      (relRelaxed (setupFold.code setupFold.r) (1 / 4))
      (setupFold.errors (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5))
        (fun _ => 1) (fun _ => 1 / 5) (fun _ => 5)) (fun _ => 5) (fun _ => 1)) :=
  setupFold.beep_rbr_proof (le_refl 1) (δ := 1 / 4) (by norm_num) 0 (fun _ => 1) (fun _ => 1 / 5)
    (fun _ => 5) (fun _ => 1) setupFold_hL setupFold_hε
    (fun j _ _ => setupFold_ht 5 (by norm_num) j) setupFold_hp

-- The errors of this statement are below 1: `κ_sample = 5³ · (1/5) / (5 · 4 · 3) = 5/12`, and
-- `κ_fold,1 = (5 - 1)/5 = 4/5`. So the statement is not one that holds for every protocol.
theorem setupFold_error0 :
    setupFold.errors (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5)) (fun _ => 1)
      (fun _ => 1 / 5) (fun _ => 5)) (fun _ => 5) (fun _ => 1) 0 = 5 / 12 := by
  have hr : setupFold.r = 1 := rfl
  simp only [Setup.errors, hr, Icc_self, sum_singleton, Setup.epsDeep, setupFold_δAt,
    Scalar.boundN, ZMod.card, Fintype.card_fin]
  norm_num

theorem setupFold_error1 :
    setupFold.errors (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5)) (fun _ => 1)
      (fun _ => 1 / 5) (fun _ => 5)) (fun _ => 5) (fun _ => 1) 1 = 4 / 5 := by
  have hr : setupFold.r = 1 := rfl
  simp only [Setup.errors, hr, ZMod.card]
  norm_num

-- The same errors hold for every extractor that solves the system of the paper's proof, and
-- such an extractor exists.
theorem setupFold_rbr_of_isExtractor :
    ∃ st : KState setupFold.beep setupFold.StateWit
        (setupFold.relInRelaxed (setupFold.δAt (1 / 4) 0 0))
        (relRelaxed (setupFold.code setupFold.r) (1 / 4)),
      ∀ ext, setupFold.IsExtractor (1 / 4) 0 ext →
        setupFold.beep.RBRErrors st ext
          (setupFold.errors (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5))
            (fun _ => 1) (fun _ => 1 / 5) (fun _ => 5)) (fun _ => 5) (fun _ => 1)) :=
  setupFold.beep_rbr_of_isExtractor_proof (le_refl 1) (δ := 1 / 4) (by norm_num) 0 (fun _ => 1)
    (fun _ => 1 / 5) (fun _ => 5) (fun _ => 1) setupFold_hL setupFold_hε
    (fun j _ _ => setupFold_ht 5 (by norm_num) j) setupFold_hp

example : ∃ ext, setupFold.IsExtractor (1 / 4) 0 ext := setupFold.exists_isExtractor (1 / 4) 0

-- The basic form has two rounds. A word of `C_0 = C^{≡2}` has two rows, and a word of `C_1 = C`
-- has one.
example : setupFold.beep.rounds = 2 := setupFold.beep_rounds

example : Fintype.card (Row 1 0) = 2 := card_row 1 0

example : Fintype.card (Row 1 1) = 1 := card_row 1 1

-- The fold of Section 3 with the weights of `C_1` is `(1 - α) y₁ + α y₂`, and the fold of a word
-- of level 0 is this fold of its two halves.
example (y₁ y₂ : Fin 4 → ZMod 5) (α : ZMod 5) :
    (setupFold.code 1).fold y₁ y₂ α = (1 - α) • y₁ + α • y₂ :=
  setupFold.code_fold 1 y₁ y₂ α

example (α : ZMod 5) (u : Fin 4 → Row setupFold.r 0 → ZMod 5) :=
  setupFold.foldW_eq_fold 0 α u

-- The second part. The list decodability always holds with the trivial list size, the number of
-- messages,
theorem listDecodable_trivial {F A κ ι Z : Type} [Field F] [Fintype F] [AddCommGroup A]
    [Module F A] [Fintype κ] [Fintype ι] (R : Scalar.Setup F A κ ι Z) (δ : ℝ) :
    R.ListDecodable δ (Fintype.card (κ → F)) :=
  fun _ => card_le_univ _

-- and `1` is always an MCA error.
theorem mcaError_trivial {F A κ ι Z : Type} [Field F] [Fintype F] [AddCommGroup A]
    [Module F A] [Fintype κ] [Fintype ι] (R : Scalar.Setup F A κ ι Z)
    (D : Set ((κ → F) × (κ → F))) (δ : ℝ) (s : ℕ) : R.MCAError D δ s 1 := by
  intro w₁ w₂
  rw [one_mul]
  exact_mod_cast card_le_univ _

-- The code has minimum distance 3: two distinct codewords agree on at most one of the four
-- positions.
theorem card_differ_ge (w w' : Fin 2 → ZMod 5) (hw : w ≠ w') :
    3 ≤ (univ.filter fun i : Fin 4 => ¬ encRS w i = encRS w' i).card := by
  have hsplit := card_filter_add_card_filter_not (s := (univ : Finset (Fin 4)))
    (fun i => encRS w i = encRS w' i)
  have hagree : (univ.filter fun i : Fin 4 => encRS w i = encRS w' i).card ≤ 1 := by
    rw [card_le_one]
    intro i hi j hj
    rw [mem_filter] at hi hj
    by_contra hij
    exact hw (encRS_eq_of_agree hij hi.2 hj.2)
  rw [card_univ, Fintype.card_fin] at hsplit
  omega

-- So `x < Δ(C) = 3/4` for every `x < 3/4`.
theorem setupFold_ltMinDist {x : ℝ} (hx : x < 3 / 4) : setupFold.LtMinDist x := by
  intro c c' hne
  have h3 : (3 : ℝ) ≤ ((univ.filter fun i : Fin 4 => ¬ encRS c i = encRS c' i).card : ℝ) := by
    exact_mod_cast card_differ_ge c c' hne
  have h4 : Scalar.relDist (setupFold.enc c) (setupFold.enc c') =
      ((univ.filter fun i : Fin 4 => ¬ encRS c i = encRS c' i).card : ℝ) / 4 := by
    unfold Scalar.relDist
    rw [Fintype.card_fin]
    norm_num
    congr 2
  rw [h4]
  linarith

theorem setupFold_ltMinDist_δAt : setupFold.LtMinDist (setupFold.δAt (1 / 4) 0 0) := by
  rw [setupFold_δAt]
  exact setupFold_ltMinDist (by norm_num)

-- The second part of the theorem, with every hypothesis proved: `δ_0 = 1/4 < 3/4`, the trivial
-- MCA error `1`, the trivial list sizes and `t_1 = 3`. With these trivial values the errors are
-- above 1, so this example shows only that the hypotheses of the second part can be met.
example :=
  setupFold.beep_rbr_mca_proof (le_refl 1) (δ := 1 / 4) (by norm_num) 0 _ (fun _ => 1 / 5)
    (fun _ => 1) (fun _ => 3) (fun _ => 1) setupFold_ltMinDist_δAt
    (fun j _ => listDecodable_trivial (setupFold.code j) _)
    (fun j _ _ => mcaError_trivial _ _ _ _) setupFold_hε
    (fun j _ _ => setupFold_ht 3 (le_refl 3) j) setupFold_hp

-- The same for every extractor that solves the system of the paper's proof.
example :=
  setupFold.beep_rbr_mca_of_isExtractor_proof (le_refl 1) (δ := 1 / 4) (by norm_num) 0 _
    (fun _ => 1 / 5) (fun _ => 1) (fun _ => 3) (fun _ => 1) setupFold_ltMinDist_δAt
    (fun j _ => listDecodable_trivial (setupFold.code j) _)
    (fun j _ _ => mcaError_trivial _ _ _ _) setupFold_hε
    (fun j _ _ => setupFold_ht 3 (le_refl 3) j) setupFold_hp

-- The second line of the system of the extractor, in the fold to level 1: since
-- `δ_0 = 1/4 < Δ(C)`, a message `w'` of level 0 whose halves agree with the halves of `u` on a
-- subset of `S_α` that misses no position satisfies `(1 - α) w'_{1*} + α w'_{2*} = w`.
example (u : Fin 4 → Row setupFold.r 0 → ZMod 5) (α : ZMod 5)
    (w : Row setupFold.r 1 × Fin 2 → ZMod 5) (w' : Row setupFold.r 0 × Fin 2 → ZMod 5)
    (hclose : Scalar.relDist (foldW α u) ((setupFold.code 1).enc w) ≤ setupFold.δAt (1 / 4) 0 1)
    (h : (setupFold.code 1).CAUpTo (halfW false u) (halfW true u)
      {(halfM false w', halfM true w')} 0 (agreeSet (setupFold.code 1) (foldW α u) w)) :
    foldM α w' = w :=
  setupFold.foldM_eq_of_caUpTo (δ := 1 / 4) (by norm_num) 0 setupFold_ltMinDist_δAt 0
    Nat.zero_lt_one u α w w' hclose h

-- A second instance, with two folds: `k = 4` (`r = 2`), the agreement loss `s = 1`, `δ = 1/8`
-- and `p_2 = 1/2`, with the same code. It shows that the hypotheses of the three theorems can be
-- met together when there is more than one fold (the list sizes, the error bounds of the
-- evaders and the MCA errors are the trivial ones, so the errors are above 1).
-- The evader of the levels `j ≥ 2`, where a message has one row `(g₀, g₁)`: `g₀ + g₁ z`.
def evRow2 (j : ℕ) (z : ZMod 5) : (Row 2 j × Fin 2 → ZMod 5) →ₗ[ZMod 5] (Fin 1 → ZMod 5) where
  toFun g := fun _ => g (fun _ => false, 0) + g (fun _ => false, 1) * z
  map_add' := by intro v w; funext _; simp only [Pi.add_apply]; ring
  map_smul' := by
    intro a w; funext _; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

-- Level 1 (two rows): `φ_z(g) = φ_z(g_{1*}) + z² φ_z(g_{2*})`.
def evMid2 (z : ZMod 5) : (Row 2 1 × Fin 2 → ZMod 5) →ₗ[ZMod 5] (Fin 1 → ZMod 5) where
  toFun g := evRow2 2 z (halfM false g) + z ^ 2 • evRow2 2 z (halfM true g)
  map_add' := by
    intro v w
    have h : ∀ c, halfM c (v + w) = halfM c v + halfM c w := fun _ => rfl
    rw [h, h, map_add, map_add, smul_add]
    abel
  map_smul' := by
    intro a w
    have h : ∀ c, halfM c (a • w) = a • halfM c w := fun _ => rfl
    rw [h, h, map_smul, map_smul, RingHom.id_apply, smul_add, smul_comm a (z ^ 2)]

-- Level 0 (four rows): `φ_z(g) = φ_z(g_{1*}) + z⁴ φ_z(g_{2*})`, which is the univariate zero
-- evader of the eight entries of `g`.
def evBottom2 (z : ZMod 5) : (Row 2 0 × Fin 2 → ZMod 5) →ₗ[ZMod 5] (Fin 1 → ZMod 5) where
  toFun g := evMid2 z (halfM false g) + z ^ 4 • evMid2 z (halfM true g)
  map_add' := by
    intro v w
    have h : ∀ c, halfM c (v + w) = halfM c v + halfM c w := fun _ => rfl
    rw [h, h, map_add, map_add, smul_add]
    abel
  map_smul' := by
    intro a w
    have h : ∀ c, halfM c (a • w) = a • halfM c w := fun _ => rfl
    rw [h, h, map_smul, map_smul, RingHom.id_apply, smul_add, smul_comm a (z ^ 4)]

def evChain2 : (j : ℕ) → ZMod 5 → (Row 2 j × Fin 2 → ZMod 5) →ₗ[ZMod 5] (Fin 1 → ZMod 5)
  | 0, z => evBottom2 z
  | 1, z => evMid2 z
  | j + 2, z => evRow2 (j + 2) z

-- The link maps `ψ_{1,z}(b, b') = b + z⁴ b'` and `ψ_{2,z}(b, b') = b + z² b'`.
def link2 : (j : ℕ) → ZMod 5 → (Fin 1 → ZMod 5) → (Fin 1 → ZMod 5) → (Fin 1 → ZMod 5)
  | 0, z, b, b' => b + z ^ 4 • b'
  | _ + 1, z, b, b' => b + z ^ 2 • b'

-- The data of Section 4.1 with `r = 2`. The equality of Definition 4.1 holds by the definitions
-- of `evBottom2` and `evMid2`.
def setupFold2 : Setup (ZMod 5) (Fin 2) (Fin 4) (ZMod 5) where
  enc := encRS
  enc_inj := encRS_injective
  r := 2
  m := fun _ => 1
  φ := evChain2
  ψ := link2
  link := by
    intro j hj z g
    match j, hj with
    | 0, _ => rfl
    | 1, _ => rfl

-- `1` is always an error bound of a zero evader.
theorem errorBound_one {F A κ ι Z : Type} [Field F] [Fintype F] [AddCommGroup A]
    [Module F A] [Fintype κ] [Fintype ι] [Fintype Z] [Nonempty Z]
    (R : Scalar.Setup F A κ ι Z) : R.IsErrorBound 1 := by
  refine ⟨zero_le_one, fun v _ => ?_⟩
  rw [div_le_one (by exact_mod_cast Fintype.card_pos)]
  exact_mod_cast card_le_univ _

-- With `δ = 1/8`, `s = 1` and `n = 4`: `δ_0 = 5/8`, `δ_1 = 3/8` and `δ_2 = 1/8`.
theorem setupFold2_δAt0 : setupFold2.δAt (1 / 8) 1 0 = 5 / 8 := by
  simp [Setup.δAt, setupFold2]; norm_num

theorem setupFold2_δAt1 : setupFold2.δAt (1 / 8) 1 1 = 3 / 8 := by
  simp [Setup.δAt, setupFold2]; norm_num

theorem setupFold2_δAt2 : setupFold2.δAt (1 / 8) 1 2 = 1 / 8 := by
  simp [Setup.δAt, setupFold2]

-- `N_1 = max(2, 1 + (3/8) · 4/2) = 2` and `N_2 = max(2, 1 + (1/8) · 4/2) = 2`, so `t_j = 3` is
-- allowed for both levels.
theorem setupFold2_ht (j : ℕ) (hj1 : 1 ≤ j) (hjr : j ≤ setupFold2.r) :
    Scalar.boundN (Fintype.card (Fin 4)) (setupFold2.δAt (1 / 8) 1 j) 1 + 1 ≤ ((3 : ℕ) : ℝ) := by
  have h2 : j ≤ 2 := hjr
  have hN : Scalar.boundN (Fintype.card (Fin 4)) (setupFold2.δAt (1 / 8) 1 j) 1 ≤ 2 := by
    unfold Scalar.boundN
    refine max_le le_rfl ?_
    have hj : j = 1 ∨ j = 2 := by omega
    rcases hj with rfl | rfl
    · rw [setupFold2_δAt1]; norm_num
    · rw [setupFold2_δAt2]; norm_num
  push_cast
  linarith

-- The code is the one of `setupFold`, so `x < Δ(C)` for every `x < 3/4`.
theorem setupFold2_ltMinDist {x : ℝ} (hx : x < 3 / 4) : setupFold2.LtMinDist x :=
  setupFold_ltMinDist hx

-- Completeness, for `k = 4`.
example : setupFold2.beep.Complete setupFold2.relIn (rel (setupFold2.code setupFold2.r)) :=
  setupFold2.beep_complete_proof (by decide)

-- The first part, with `p_2 = 1/2`.
example :=
  setupFold2.beep_rbr_proof (by decide) (δ := 1 / 8) (by norm_num) 1 _ (fun _ => 1) (fun _ => 3)
    (fun _ => 1 / 2) (fun j _ _ => listDecodable_trivial (setupFold2.code j) _)
    (fun j _ _ => errorBound_one _) setupFold2_ht (fun _ _ _ => by norm_num)

-- The second part: `δ_0 = 5/8 < 3/4 = Δ(C)`.
example :=
  setupFold2.beep_rbr_mca_proof (by decide) (δ := 1 / 8) (by norm_num) 1 _ (fun _ => 1)
    (fun _ => 1) (fun _ => 3) (fun _ => 1 / 2)
    (by rw [setupFold2_δAt0]; exact setupFold2_ltMinDist (by norm_num))
    (fun j _ => listDecodable_trivial (setupFold2.code j) _)
    (fun j _ _ => mcaError_trivial _ _ _ _) (fun j _ _ => errorBound_one _)
    setupFold2_ht (fun _ _ _ => by norm_num)

-- The two other forms of Construction 4.3, for the setup `setupFold` with `k = 2` rows, with
-- `δ = 1/4` and no agreement loss.

-- Unique decoding at every level: `C_j` is `(1/4, 1)`-list decodable, for the distance that
-- counts columns. Two messages whose codewords are `1/4`-close to the same word have codewords
-- that agree on at least two columns, so each row of one is the same row of the other.
theorem setupFold_listDecodable_level (j : ℕ) :
    (setupFold.code j).ListDecodable (1 / 4) 1 := by
  intro w
  rw [card_le_one]
  intro c hc c' hc'
  rw [mem_filter] at hc hc'
  obtain ⟨D, h1, hDa⟩ := agree_off_small _ _ hc.2
  obtain ⟨D', h2, hDa'⟩ := agree_off_small _ _ hc'.2
  have hunion : (D ∪ D').card ≤ 2 := (card_union_le D D').trans (by omega)
  have hcompl : 1 < ((D ∪ D')ᶜ).card := by
    rw [card_compl, Fintype.card_fin]
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hcompl
  have agree : ∀ x : Fin 4, x ∈ (D ∪ D')ᶜ →
      (setupFold.code j).enc c x = (setupFold.code j).enc c' x := by
    intro x hx
    rw [mem_compl, mem_union, not_or] at hx
    rw [hDa x hx.1, hDa' x hx.2]
  funext ⟨b, k⟩
  have ex := congrFun (agree x hx) b
  have ey := congrFun (agree y hy) b
  rw [setupFold.code_enc_apply, setupFold.code_enc_apply] at ex ey
  exact congrFun (encRS_eq_of_agree hxy ex ey) k

-- The hypotheses of Theorem 4.6 on the levels `0` and `1`: the list sizes `L_0 = L_1 = 1`,
theorem setupFold_hL01 (j : ℕ) (_ : j ≤ setupFold.r) :
    (setupFold.code j).ListDecodable (setupFold.δAt (1 / 4) 0 j) 1 := by
  rw [setupFold_δAt]
  exact setupFold_listDecodable_level j

-- and the error bounds `ε_0 = 1` (the trivial one) and `ε_1 = 1/5`.
noncomputable def epsFold : ℕ → ℝ
  | 0 => 1
  | _ + 1 => 1 / 5

theorem setupFold_hε01 (j : ℕ) (hjr : j ≤ setupFold.r) :
    (setupFold.code j).IsErrorBound (epsFold j) := by
  have hj : j = 0 ∨ j = 1 := by
    have h1 : j ≤ 1 := hjr
    omega
  rcases hj with rfl | rfl
  · exact errorBound_one _
  · exact setupFold_errorBound

-- Construction 4.3 without a new oracle, for instances with three linear constraints:
-- completeness,
example : (setupFold.beepBatch 3).Complete (relJ (setupFold.code 0).enc 3)
    (rel (setupFold.code setupFold.r)) :=
  setupFold.beepBatch_complete_proof 3

-- and the first part of the theorem, with every hypothesis proved, for `t_1 = 5`.
theorem setupFold_rbrBatch :
    (setupFold.beepBatch 3).RBRKnowledgeSound setupFold.StateWitBatch
      (relJRelaxed (setupFold.code 0).enc 3 (setupFold.δAt (1 / 4) 0 0))
      (relRelaxed (setupFold.code setupFold.r) (1 / 4))
      (setupFold.errorsBatch 1 1 (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5))
        (fun _ => 1) epsFold (fun _ => 5)) (fun _ => 5) (fun _ => 1)) :=
  setupFold.beepBatch_rbr_proof 3 (δ := 1 / 4) (by norm_num) 0 (fun _ => 1) epsFold
    (fun _ => 5) (fun _ => 1) setupFold_hL01 setupFold_hε01
    (fun j _ _ => setupFold_ht 5 (by norm_num) j) setupFold_hp

-- Its errors are below 1: `κ_pin + κ_sample = 1/2 + 5/12 = 11/12` in Round 1,
-- `κ_batch = 1/5` in Round 3, and `κ_fold,1 = 4/5` in the fold.
theorem setupFold_errorBatch0 :
    setupFold.errorsBatch 1 1 (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5))
      (fun _ => 1) epsFold (fun _ => 5)) (fun _ => 5) (fun _ => 1) 0 = 11 / 12 := by
  have hr : setupFold.r = 1 := rfl
  have he : epsFold 1 = 1 / 5 := rfl
  simp only [Setup.errorsBatch, Setup.errors, hr, Icc_self, sum_singleton, Setup.epsDeep,
    setupFold_δAt, Scalar.boundN, ZMod.card, Fintype.card_fin, he]
  norm_num

theorem setupFold_errorBatch1 :
    setupFold.errorsBatch 1 1 (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5))
      (fun _ => 1) epsFold (fun _ => 5)) (fun _ => 5) (fun _ => 1) 1 = 1 / 5 := by
  simp only [Setup.errorsBatch, ZMod.card]
  norm_num

theorem setupFold_errorBatch2 :
    setupFold.errorsBatch 1 1 (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5))
      (fun _ => 1) epsFold (fun _ => 5)) (fun _ => 5) (fun _ => 1) 2 = 4 / 5 := by
  have hr : setupFold.r = 1 := rfl
  simp only [Setup.errorsBatch, Setup.errors, hr, ZMod.card]
  norm_num

-- The same errors hold for every extractor that is the identity before the folds and that solves
-- the system of the paper's proof, and such an extractor exists.
example :=
  setupFold.beepBatch_rbr_of_isExtractor_proof 3 (δ := 1 / 4) (by norm_num) 0 (fun _ => 1) epsFold
    (fun _ => 5) (fun _ => 1) setupFold_hL01 setupFold_hε01
    (fun j _ _ => setupFold_ht 5 (by norm_num) j) setupFold_hp

example : ∃ ext, setupFold.IsExtractorBatch 3 (1 / 4) 0 ext :=
  setupFold.exists_isExtractorBatch 3 (1 / 4) 0

example : (setupFold.beepBatch 3).rounds = 3 := setupFold.beepBatch_rounds 3

-- The second part, with the trivial MCA error `1` and `t_1 = 3` (so `t_1 + 2 L_0 = 5`).
example :=
  setupFold.beepBatch_rbr_mca_proof 3 (δ := 1 / 4) (by norm_num) 0 (fun _ => 1) epsFold
    (fun _ => 1) (fun _ => 3) (fun _ => 1) setupFold_ltMinDist_δAt setupFold_hL01
    (fun j _ _ => mcaError_trivial _ _ _ _) setupFold_hε01
    (fun j _ _ => setupFold_ht 3 (le_refl 3) j) setupFold_hp

example :=
  setupFold.beepBatch_rbr_mca_of_isExtractor_proof 3 (δ := 1 / 4) (by norm_num) 0 (fun _ => 1)
    epsFold (fun _ => 1) (fun _ => 3) (fun _ => 1) setupFold_ltMinDist_δAt setupFold_hL01
    (fun j _ _ => mcaError_trivial _ _ _ _) setupFold_hε01
    (fun j _ _ => setupFold_ht 3 (le_refl 3) j) setupFold_hp

-- Construction 4.3 itself. The code `Ĉ` of the example is `C^{≡2}` as a code with symbols in
-- `ZMod 5`, on the `4 · 2` positions `(x, b)`: the entry of the codeword of `g` at `(x, b)` is
-- the entry in the row `b` and the column `x` of `Enc_{C^{≡2}}(g)`.
def encHatFold : (Row setupFold.r 0 × Fin 2 → ZMod 5) →ₗ[ZMod 5]
    (Fin 4 × Row setupFold.r 0 → ZMod 5) where
  toFun g := fun xb => (setupFold.code 0).enc g xb.1 xb.2
  map_add' := by intro v w; funext xb; rw [map_add]; rfl
  map_smul' := by intro a w; funext xb; rw [map_smul]; rfl

-- Completeness, with two queries and three linear constraints.
example : (setupFold.beepSwitch encHatFold 2 3).Complete (relJ encHatFold 3)
    (rel (setupFold.code setupFold.r)) :=
  setupFold.beepSwitch_complete_proof encHatFold 2 3

-- The first part of the theorem, with every hypothesis proved, for `δ̂ = 1/2` and `t_1 = 5`.
theorem setupFold_rbrSwitch :
    (setupFold.beepSwitch encHatFold 2 3).RBRKnowledgeSound setupFold.StateWitSwitch
      (relJRelaxed encHatFold 3 (1 / 2)) (relRelaxed (setupFold.code setupFold.r) (1 / 4))
      (setupFold.errorsSwitch 1 1 (1 / 2) 2
        (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5)) (fun _ => 1) epsFold
          (fun _ => 5)) (fun _ => 5) (fun _ => 1)) :=
  setupFold.beepSwitch_rbr_proof encHatFold 2 3 (δ := 1 / 4) (by norm_num) 0 (δh := 1 / 2)
    (by norm_num) (fun _ => 1) epsFold (fun _ => 5) (fun _ => 1) setupFold_hL01 setupFold_hε01
    (fun j _ _ => setupFold_ht 5 (by norm_num) j) setupFold_hp

-- Its errors are below 1: `κ_pin + κ_sample = 11/12` in Round 1, `κ_query = (1/2)² = 1/4` in
-- Round 2, `κ_batch = 1/5` in Round 3, and `κ_fold,1 = 4/5` in the fold.
theorem setupFold_errorSwitch0 :
    setupFold.errorsSwitch 1 1 (1 / 2) 2
      (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5)) (fun _ => 1) epsFold
        (fun _ => 5)) (fun _ => 5) (fun _ => 1) 0 = 11 / 12 := by
  have hr : setupFold.r = 1 := rfl
  have he : epsFold 1 = 1 / 5 := rfl
  simp only [Setup.errorsSwitch, Setup.errors, hr, Icc_self, sum_singleton, Setup.epsDeep,
    setupFold_δAt, Scalar.boundN, ZMod.card, Fintype.card_fin, he]
  norm_num

theorem setupFold_errorSwitch1 :
    setupFold.errorsSwitch 1 1 (1 / 2) 2
      (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5)) (fun _ => 1) epsFold
        (fun _ => 5)) (fun _ => 5) (fun _ => 1) 1 = 1 / 4 := by
  simp only [Setup.errorsSwitch]
  norm_num

theorem setupFold_errorSwitch2 :
    setupFold.errorsSwitch 1 1 (1 / 2) 2
      (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5)) (fun _ => 1) epsFold
        (fun _ => 5)) (fun _ => 5) (fun _ => 1) 2 = 1 / 5 := by
  simp only [Setup.errorsSwitch, ZMod.card]
  norm_num

theorem setupFold_errorSwitch3 :
    setupFold.errorsSwitch 1 1 (1 / 2) 2
      (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5)) (fun _ => 1) epsFold
        (fun _ => 5)) (fun _ => 5) (fun _ => 1) 3 = 4 / 5 := by
  have hr : setupFold.r = 1 := rfl
  simp only [Setup.errorsSwitch, Setup.errors, hr, ZMod.card]
  norm_num

-- The same errors for every extractor that is the identity before the folds and that solves the
-- system of the paper's proof; such an extractor exists; and the number of rounds.
example :=
  setupFold.beepSwitch_rbr_of_isExtractor_proof encHatFold 2 3 (δ := 1 / 4) (by norm_num) 0
    (δh := 1 / 2) (by norm_num) (fun _ => 1) epsFold (fun _ => 5) (fun _ => 1) setupFold_hL01
    setupFold_hε01 (fun j _ _ => setupFold_ht 5 (by norm_num) j) setupFold_hp

example : ∃ ext, setupFold.IsExtractorSwitch encHatFold 2 3 (1 / 4) 0 ext :=
  setupFold.exists_isExtractorSwitch encHatFold 2 3 (1 / 4) 0

example : (setupFold.beepSwitch encHatFold 2 3).rounds = 4 :=
  setupFold.beepSwitch_rounds encHatFold 2 3

-- The second part, with the trivial MCA error `1` and `t_1 = 3`.
example :=
  setupFold.beepSwitch_rbr_mca_proof encHatFold 2 3 (δ := 1 / 4) (by norm_num) 0 (δh := 1 / 2)
    (by norm_num) (fun _ => 1) epsFold (fun _ => 1) (fun _ => 3) (fun _ => 1)
    setupFold_ltMinDist_δAt setupFold_hL01 (fun j _ _ => mcaError_trivial _ _ _ _)
    setupFold_hε01 (fun j _ _ => setupFold_ht 3 (le_refl 3) j) setupFold_hp

example :=
  setupFold.beepSwitch_rbr_mca_of_isExtractor_proof encHatFold 2 3 (δ := 1 / 4) (by norm_num) 0
    (δh := 1 / 2) (by norm_num) (fun _ => 1) epsFold (fun _ => 1) (fun _ => 3) (fun _ => 1)
    setupFold_ltMinDist_δAt setupFold_hL01 (fun j _ _ => mcaError_trivial _ _ _ _)
    setupFold_hε01 (fun j _ _ => setupFold_ht 3 (le_refl 3) j) setupFold_hp

-- The relations for instances with `J` linear constraints are those of the paper for the list
-- of the constraints.
example (inp : Fin 3 → ZMod 5 × (Row setupFold.r 0 × Fin 2 → ZMod 5))
    (f : Fin 4 → Row setupFold.r 0 → ZMod 5) (w : Row setupFold.r 0 × Fin 2 → ZMod 5) :
    (inp, f, w) ∈ relJ (setupFold.code 0).enc 3 ↔
      (List.ofFn inp, f, w) ∈ rel (setupFold.code 0) :=
  relJ_iff (setupFold.code 0) 3 inp f w

example (inp : Fin 3 → ZMod 5 × (Row setupFold.r 0 × Fin 2 → ZMod 5))
    (f : Fin 4 → Row setupFold.r 0 → ZMod 5) (w : Row setupFold.r 0 × Fin 2 → ZMod 5) :
    (inp, f, w) ∈ relJRelaxed (setupFold.code 0).enc 3 (1 / 4) ↔
      (List.ofFn inp, f, w) ∈ relRelaxed (setupFold.code 0) (1 / 4) :=
  relJRelaxed_iff (setupFold.code 0) 3 (1 / 4) inp f w

-- With two folds (`k = 4`, the agreement loss `s = 1`, `δ = 1/8`, `p_2 = 1/2`), the hypotheses of
-- the two parts can be met for the two other forms as well (trivial list sizes, error bounds and
-- MCA errors, so the errors are above 1). Here `Ĉ` is `C^{≡4}` itself, with five queries and no
-- linear constraint.
def encHatFold2 : (Row setupFold2.r 0 × Fin 2 → ZMod 5) →ₗ[ZMod 5]
    (Fin 4 × Row setupFold2.r 0 → ZMod 5) where
  toFun g := fun xb => (setupFold2.code 0).enc g xb.1 xb.2
  map_add' := by intro v w; funext xb; rw [map_add]; rfl
  map_smul' := by intro a w; funext xb; rw [map_smul]; rfl

example :=
  setupFold2.beepBatch_rbr_proof 2 (δ := 1 / 8) (by norm_num) 1 _ (fun _ => 1) (fun _ => 3)
    (fun _ => 1 / 2) (fun j _ => listDecodable_trivial (setupFold2.code j) _)
    (fun j _ => errorBound_one _) setupFold2_ht (fun _ _ _ => by norm_num)

example :=
  setupFold2.beepSwitch_rbr_proof encHatFold2 5 0 (δ := 1 / 8) (by norm_num) 1 (δh := 1 / 3)
    (by norm_num) _ (fun _ => 1) (fun _ => 3) (fun _ => 1 / 2)
    (fun j _ => listDecodable_trivial (setupFold2.code j) _)
    (fun j _ => errorBound_one _) setupFold2_ht (fun _ _ _ => by norm_num)

example :=
  setupFold2.beepSwitch_rbr_mca_proof encHatFold2 5 0 (δ := 1 / 8) (by norm_num) 1 (δh := 1 / 3)
    (by norm_num) _ (fun _ => 1) (fun _ => 1) (fun _ => 3) (fun _ => 1 / 2)
    (by rw [setupFold2_δAt0]; exact setupFold2_ltMinDist (by norm_num))
    (fun j _ => listDecodable_trivial (setupFold2.code j) _)
    (fun j _ _ => mcaError_trivial _ _ _ _) (fun j _ => errorBound_one _)
    setupFold2_ht (fun _ _ _ => by norm_num)

end Data

/-! ## The second part: the statements of `Theorem.lean` and of `Extra/Theorem.lean`, and the
general theorems of `Proof.lean` -/

section Examples

open OracleComp OracleSpec ProtocolSpec Finset Classical
open scoped NNReal

-- The oracle that ArkLib's prover and verifier share, its states, and how its queries are
-- answered: the examples hold for every choice.
variable {ιₒ : Type} (oSpec : OracleSpec.{0, 0} ιₒ)
variable {σ : Type} (init : ProbComp σ) (impl : QueryImpl oSpec (StateT σ ProbComp))

/-! The basic form of Construction 4.3, for the setup `setupFold` of the first part (`k = 2`
rows, the Reed-Solomon code of dimension 2 on four points of `ZMod 5`). -/

-- Completeness, with ArkLib's definition.
example : (reduction oSpec setupFold.beep).perfectCompleteness init impl
    (assocRel setupFold.relIn) (assocRel (rel (setupFold.code setupFold.r))) :=
  beep_perfectCompleteness oSpec init impl setupFold (le_refl 1)

-- The first part of Theorem 4.6 with ArkLib's definition, with every hypothesis proved (the
-- hypotheses are those of `setupFold_rbr` in the first part: `δ = 1/4`, no agreement loss,
-- `L_1 = 1`, `ε_1 = 1/5`, `t_1 = 5`).
theorem setupFold_rbrKnowledgeSoundness :
    (verifier oSpec setupFold.beep).rbrKnowledgeSoundness init impl
      (assocRel (setupFold.relInRelaxed (setupFold.δAt (1 / 4) 0 0)))
      (assocRel (relRelaxed (setupFold.code setupFold.r) (1 / 4)))
      (rbrErrors setupFold.beep
        (setupFold.errors (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5))
          (fun _ => 1) (fun _ => 1 / 5) (fun _ => 5)) (fun _ => 5) (fun _ => 1))) :=
  beep_rbrKnowledgeSoundness oSpec init impl setupFold (le_refl 1) (δ := 1 / 4) (by norm_num) 0
    (fun _ => 1) (fun _ => 1 / 5) (fun _ => 5) (fun _ => 1) setupFold_hL setupFold_hε
    (fun j _ _ => setupFold_ht 5 (by norm_num) j) setupFold_hp

-- The same statement from a general theorem of `Proof.lean` (Definition 2.12 gives ArkLib's
-- round-by-round knowledge soundness) and `setupFold_rbr`, the theorem for Definition 2.12 of
-- the first part.
example :
    (verifier oSpec setupFold.beep).rbrKnowledgeSoundness init impl
      (assocRel (setupFold.relInRelaxed (setupFold.δAt (1 / 4) 0 0)))
      (assocRel (relRelaxed (setupFold.code setupFold.r) (1 / 4)))
      (rbrErrors setupFold.beep
        (setupFold.errors (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5))
          (fun _ => 1) (fun _ => 1 / 5) (fun _ => 5)) (fun _ => 5) (fun _ => 1))) :=
  rbrKnowledgeSoundness_of_rbrKnowledgeSound_proof oSpec _ init impl setupFold_rbr

-- What a statement without a named extractor says. In ArkLib's round-by-round knowledge
-- soundness the extractor is any function, and ArkLib proves that the statement above is then
-- equivalent to round-by-round soundness for the languages of the two relations (the sets of
-- the statements that have a witness). The statements below that name the extractor say more.
example :
    (verifier oSpec setupFold.beep).rbrSoundness init impl
      (assocRel (setupFold.relInRelaxed (setupFold.δAt (1 / 4) 0 0))).language
      (assocRel (relRelaxed (setupFold.code setupFold.r) (1 / 4))).language
      (rbrErrors setupFold.beep
        (setupFold.errors (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5))
          (fun _ => 1) (fun _ => 1 / 5) (fun _ => 5)) (fun _ => 5) (fun _ => 1))) ↔
    (verifier oSpec setupFold.beep).rbrKnowledgeSoundness init impl
      (assocRel (setupFold.relInRelaxed (setupFold.δAt (1 / 4) 0 0)))
      (assocRel (relRelaxed (setupFold.code setupFold.r) (1 / 4)))
      (rbrErrors setupFold.beep
        (setupFold.errors (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5))
          (fun _ => 1) (fun _ => 1 / 5) (fun _ => 5)) (fun _ => 5) (fun _ => 1))) :=
  Verifier.rbrSoundness_iff_rbrKnowledgeSoundness init impl

-- This protocol has two rounds, so `pSpec` has four messages. The verifier's messages are the
-- numbers 1 and 3,
theorem setupFold_challengeIdx (i : (pSpec setupFold.beep).ChallengeIdx) :
    i.1.val = 1 ∨ i.1.val = 3 := by
  obtain ⟨⟨v, hv⟩, hd⟩ := i
  have hv4 : v < 4 := hv
  have hodd : ¬ v % 2 = 0 := fun h0 => by
    have hd' : dirAt v = Direction.V_to_P := hd
    simp only [dirAt, ite_eq_left h0] at hd'
    exact Direction.noConfusion hd'
  show v = 1 ∨ v = 3
  omega

-- and their errors are those computed in the first part: `κ_sample = 5/12` for the message
-- number 1 (the verifier's message of the round `0`), and `κ_fold,1 = 4/5` for the message
-- number 3. Both are below 1 (a bound of `1` or more would hold for every verifier).
theorem setupFold_rbrError0 (i : (pSpec setupFold.beep).ChallengeIdx) (hi : i.1.val = 1) :
    ((rbrErrors setupFold.beep
      (setupFold.errors (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5))
        (fun _ => 1) (fun _ => 1 / 5) (fun _ => 5)) (fun _ => 5) (fun _ => 1)) i : ℝ≥0) : ℝ) =
      5 / 12 := by
  rw [coe_rbrErrors, hi, show (1 : ℕ) / 2 = 0 from rfl, setupFold_error0]
  norm_num

theorem setupFold_rbrError1 (i : (pSpec setupFold.beep).ChallengeIdx) (hi : i.1.val = 3) :
    ((rbrErrors setupFold.beep
      (setupFold.errors (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5))
        (fun _ => 1) (fun _ => 1 / 5) (fun _ => 5)) (fun _ => 5) (fun _ => 1)) i : ℝ≥0) : ℝ) =
      4 / 5 := by
  rw [coe_rbrErrors, hi, show (3 : ℕ) / 2 = 1 from rfl, setupFold_error1]
  norm_num

-- The shape of `pSpec`: the message number 0 is the prover's, of the type of its messages of
-- the round `0`, and the message number 3 is the verifier's, of the type of its messages of the
-- round `1`.
example (h : 2 * 0 < 2 * setupFold.beep.rounds) :
    (pSpec setupFold.beep).dir ⟨2 * 0, h⟩ = Direction.P_to_V ∧
      (pSpec setupFold.beep).«Type» ⟨2 * 0, h⟩ = setupFold.beep.Msg 0 :=
  ⟨pSpec_dir_even _ 0 h, pSpec_type_even _ 0 h⟩

example (h : 2 * 1 + 1 < 2 * setupFold.beep.rounds) :
    (pSpec setupFold.beep).dir ⟨2 * 1 + 1, h⟩ = Direction.V_to_P ∧
      (pSpec setupFold.beep).«Type» ⟨2 * 1 + 1, h⟩ = setupFold.beep.Chal 1 :=
  ⟨pSpec_dir_odd _ 1 h, pSpec_type_odd _ 1 h⟩

-- BEEP uses no shared oracle. In particular the statement holds for the empty oracle `[]ₒ`,
-- which has no query, with a state that carries nothing.
example :
    (verifier []ₒ setupFold.beep).rbrKnowledgeSoundness (pure ())
      (⟨fun t => PEmpty.elim t⟩ : QueryImpl []ₒ (StateT Unit ProbComp))
      (assocRel (setupFold.relInRelaxed (setupFold.δAt (1 / 4) 0 0)))
      (assocRel (relRelaxed (setupFold.code setupFold.r) (1 / 4)))
      (rbrErrors setupFold.beep
        (setupFold.errors (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5))
          (fun _ => 1) (fun _ => 1 / 5) (fun _ => 5)) (fun _ => 5) (fun _ => 1))) :=
  setupFold_rbrKnowledgeSoundness _ _ _

-- A named extractor. There is an extractor `ext` that solves the system of the paper's proof,
-- and for it ArkLib's bound holds, with the same errors, for the extractor
-- `extractor oSpec setupFold.beep ext` and some knowledge state function of ArkLib.
theorem setupFold_rbrKnowledgeSoundnessWith :
    ∃ ext, setupFold.IsExtractor (1 / 4) 0 ext ∧
      ∃ kSF : (verifier oSpec setupFold.beep).KnowledgeStateFunction init impl
          (assocRel (setupFold.relInRelaxed (setupFold.δAt (1 / 4) 0 0)))
          (assocRel (relRelaxed (setupFold.code setupFold.r) (1 / 4)))
          (extractor oSpec setupFold.beep ext),
        (verifier oSpec setupFold.beep).rbrKnowledgeSoundnessWith init impl
          (assocRel (setupFold.relInRelaxed (setupFold.δAt (1 / 4) 0 0)))
          (assocRel (relRelaxed (setupFold.code setupFold.r) (1 / 4)))
          (witMid setupFold.beep setupFold.StateWit) (extractor oSpec setupFold.beep ext) kSF
          (rbrErrors setupFold.beep
            (setupFold.errors (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5))
              (fun _ => 1) (fun _ => 1 / 5) (fun _ => 5)) (fun _ => 5) (fun _ => 1))) := by
  obtain ⟨ext, hext⟩ := setupFold.exists_isExtractor (1 / 4) 0
  exact ⟨ext, hext,
    beep_rbrKnowledgeSoundnessWith_of_isExtractor oSpec init impl setupFold (le_refl 1)
      (δ := 1 / 4) (by norm_num) 0 (fun _ => 1) (fun _ => 1 / 5) (fun _ => 5) (fun _ => 1)
      setupFold_hL setupFold_hε (fun j _ _ => setupFold_ht 5 (by norm_num) j) setupFold_hp ext
      hext⟩

-- Knowledge soundness, with the sum of the errors of the two rounds. The sum is
-- `5/12 + 4/5 = 73/60`, above 1: this example shows that the theorem applies, not a useful
-- bound.
theorem setupFold_knowledgeSoundness :
    (verifier oSpec setupFold.beep).knowledgeSoundness init impl
      (assocRel (setupFold.relInRelaxed (setupFold.δAt (1 / 4) 0 0)))
      (assocRel (relRelaxed (setupFold.code setupFold.r) (1 / 4)))
      (∑ j ∈ Finset.range (setupFold.r + 1),
        (setupFold.errors (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5))
          (fun _ => 1) (fun _ => 1 / 5) (fun _ => 5)) (fun _ => 5) (fun _ => 1) j).toNNReal) :=
  beep_knowledgeSoundness oSpec init impl setupFold (le_refl 1) (δ := 1 / 4) (by norm_num) 0
    (fun _ => 1) (fun _ => 1 / 5) (fun _ => 5) (fun _ => 1) setupFold_hL setupFold_hε
    (fun j _ _ => setupFold_ht 5 (by norm_num) j) setupFold_hp

theorem setupFold_knowledgeError :
    ((∑ j ∈ Finset.range (setupFold.r + 1),
      (setupFold.errors (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5))
        (fun _ => 1) (fun _ => 1 / 5) (fun _ => 5)) (fun _ => 5) (fun _ => 1) j).toNNReal :
        ℝ≥0) : ℝ) = 73 / 60 := by
  have hr : setupFold.r = 1 := rfl
  rw [hr, Finset.sum_range_succ, Finset.sum_range_one, setupFold_error0, setupFold_error1]
  push_cast
  rw [Real.coe_toNNReal _ (by norm_num), Real.coe_toNNReal _ (by norm_num)]
  norm_num

-- The same with a named extractor. There is an extractor `ext` that solves the system of the
-- paper's proof, and for it ArkLib's bound on knowledge soundness holds, with the same sum, for
-- ArkLib's `foldExtractor` of `extractor oSpec setupFold.beep ext`.
theorem setupFold_knowledgeSoundnessWith :
    ∃ ext, setupFold.IsExtractor (1 / 4) 0 ext ∧
      (verifier oSpec setupFold.beep).knowledgeSoundnessWith init impl
        (assocRel (setupFold.relInRelaxed (setupFold.δAt (1 / 4) 0 0)))
        (assocRel (relRelaxed (setupFold.code setupFold.r) (1 / 4)))
        (extractor oSpec setupFold.beep ext).foldExtractor
        (∑ j ∈ Finset.range (setupFold.r + 1),
          (setupFold.errors (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5))
            (fun _ => 1) (fun _ => 1 / 5) (fun _ => 5)) (fun _ => 5) (fun _ => 1) j).toNNReal) := by
  obtain ⟨ext, hext⟩ := setupFold.exists_isExtractor (1 / 4) 0
  exact ⟨ext, hext,
    beep_knowledgeSoundnessWith_of_isExtractor oSpec init impl setupFold (le_refl 1)
      (δ := 1 / 4) (by norm_num) 0 (fun _ => 1) (fun _ => 1 / 5) (fun _ => 5) (fun _ => 1)
      setupFold_hL setupFold_hε (fun j _ _ => setupFold_ht 5 (by norm_num) j) setupFold_hp ext
      hext⟩

-- The same from two general theorems of `Proof.lean` and `setupFold_rbr_of_isExtractor`, the
-- theorem for Definition 2.12 of the first part: for every extractor of the paper's proof,
example :=
  knowledgeSoundnessWith_of_forall_rbrErrors_proof oSpec _ init impl setupFold_rbr_of_isExtractor

-- and for one of them.
example :
    ∃ ext, setupFold.IsExtractor (1 / 4) 0 ext ∧
      (verifier oSpec setupFold.beep).knowledgeSoundnessWith init impl
        (assocRel (setupFold.relInRelaxed (setupFold.δAt (1 / 4) 0 0)))
        (assocRel (relRelaxed (setupFold.code setupFold.r) (1 / 4)))
        (extractor oSpec setupFold.beep ext).foldExtractor
        (∑ j ∈ Finset.range setupFold.beep.rounds,
          (setupFold.errors (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5))
            (fun _ => 1) (fun _ => 1 / 5) (fun _ => 5)) (fun _ => 5) (fun _ => 1) j).toNNReal) := by
  obtain ⟨ext, hext⟩ := setupFold.exists_isExtractor (1 / 4) 0
  obtain ⟨st, hst⟩ := setupFold_rbr_of_isExtractor
  exact ⟨ext, hext,
    knowledgeSoundnessWith_of_rbrErrors_proof oSpec _ init impl st ext (hst ext hext)⟩

-- The other general theorems of `Proof.lean` on one protocol, applied in the same way.
-- Definition 2.9 gives ArkLib's perfect completeness,
example : (reduction oSpec setupFold.beep).perfectCompleteness init impl
    (assocRel setupFold.relIn) (assocRel (rel (setupFold.code setupFold.r))) :=
  perfectCompleteness_of_complete_proof oSpec _ init impl
    (setupFold.beep_complete_proof (le_refl 1))

-- Definition 2.12 gives ArkLib's knowledge soundness,
example :=
  knowledgeSoundness_of_rbrKnowledgeSound_proof oSpec _ init impl setupFold_rbr

-- and, for round-by-round knowledge soundness with a named extractor: for every extractor of the
-- paper's proof, and for one of them.
example :=
  rbrKnowledgeSoundnessWith_of_forall_rbrErrors_proof oSpec _ init impl
    setupFold_rbr_of_isExtractor

example :
    ∃ ext, setupFold.IsExtractor (1 / 4) 0 ext ∧
      ∃ kSF : (verifier oSpec setupFold.beep).KnowledgeStateFunction init impl
          (assocRel (setupFold.relInRelaxed (setupFold.δAt (1 / 4) 0 0)))
          (assocRel (relRelaxed (setupFold.code setupFold.r) (1 / 4)))
          (extractor oSpec setupFold.beep ext),
        (verifier oSpec setupFold.beep).rbrKnowledgeSoundnessWith init impl
          (assocRel (setupFold.relInRelaxed (setupFold.δAt (1 / 4) 0 0)))
          (assocRel (relRelaxed (setupFold.code setupFold.r) (1 / 4)))
          (witMid setupFold.beep setupFold.StateWit) (extractor oSpec setupFold.beep ext) kSF
          (rbrErrors setupFold.beep
            (setupFold.errors (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5))
              (fun _ => 1) (fun _ => 1 / 5) (fun _ => 5)) (fun _ => 5) (fun _ => 1))) := by
  obtain ⟨ext, hext⟩ := setupFold.exists_isExtractor (1 / 4) 0
  obtain ⟨st, hst⟩ := setupFold_rbr_of_isExtractor
  exact ⟨ext, hext,
    rbrKnowledgeSoundnessWith_of_rbrErrors_proof oSpec _ init impl st ext (hst ext hext)⟩

/-! Construction 4.3 without a new oracle and Construction 4.3 itself, for the same setup, with
the data of the first part: three linear constraints, and for Construction 4.3 the code
`Ĉ = C^{≡2}` on its 8 entries, two queries and `δ̂ = 1/2`. -/

example : (reduction oSpec (setupFold.beepBatch 3)).perfectCompleteness init impl
    (assocRel (relJ (setupFold.code 0).enc 3)) (assocRel (rel (setupFold.code setupFold.r))) :=
  beepBatch_perfectCompleteness oSpec init impl setupFold 3

theorem setupFold_rbrKnowledgeSoundnessBatch :
    (verifier oSpec (setupFold.beepBatch 3)).rbrKnowledgeSoundness init impl
      (assocRel (relJRelaxed (setupFold.code 0).enc 3 (setupFold.δAt (1 / 4) 0 0)))
      (assocRel (relRelaxed (setupFold.code setupFold.r) (1 / 4)))
      (rbrErrors (setupFold.beepBatch 3)
        (setupFold.errorsBatch 1 1 (setupFold.epsDeep (1 / 4) 0
          (fun _ => Fintype.card (ZMod 5)) (fun _ => 1) epsFold (fun _ => 5)) (fun _ => 5)
          (fun _ => 1))) :=
  beepBatch_rbrKnowledgeSoundness oSpec init impl setupFold 3 (δ := 1 / 4) (by norm_num) 0
    (fun _ => 1) epsFold (fun _ => 5) (fun _ => 1) setupFold_hL01 setupFold_hε01
    (fun j _ _ => setupFold_ht 5 (by norm_num) j) setupFold_hp

-- Its errors, by the number of the verifier's message: `κ_pin + κ_sample = 11/12` for the
-- number 1, `κ_batch = 1/5` for the number 3 and `κ_fold,1 = 4/5` for the number 5.
theorem setupFold_rbrErrorBatch (i : (pSpec (setupFold.beepBatch 3)).ChallengeIdx) :
    (i.1.val = 1 → ((rbrErrors (setupFold.beepBatch 3)
        (setupFold.errorsBatch 1 1 (setupFold.epsDeep (1 / 4) 0
          (fun _ => Fintype.card (ZMod 5)) (fun _ => 1) epsFold (fun _ => 5)) (fun _ => 5)
          (fun _ => 1)) i : ℝ≥0) : ℝ) = 11 / 12) ∧
      (i.1.val = 3 → ((rbrErrors (setupFold.beepBatch 3)
        (setupFold.errorsBatch 1 1 (setupFold.epsDeep (1 / 4) 0
          (fun _ => Fintype.card (ZMod 5)) (fun _ => 1) epsFold (fun _ => 5)) (fun _ => 5)
          (fun _ => 1)) i : ℝ≥0) : ℝ) = 1 / 5) ∧
      (i.1.val = 5 → ((rbrErrors (setupFold.beepBatch 3)
        (setupFold.errorsBatch 1 1 (setupFold.epsDeep (1 / 4) 0
          (fun _ => Fintype.card (ZMod 5)) (fun _ => 1) epsFold (fun _ => 5)) (fun _ => 5)
          (fun _ => 1)) i : ℝ≥0) : ℝ) = 4 / 5) := by
  refine ⟨fun hi => ?_, fun hi => ?_, fun hi => ?_⟩
  · rw [coe_rbrErrors, hi, show (1 : ℕ) / 2 = 0 from rfl, setupFold_errorBatch0]
    norm_num
  · rw [coe_rbrErrors, hi, show (3 : ℕ) / 2 = 1 from rfl, setupFold_errorBatch1]
    norm_num
  · rw [coe_rbrErrors, hi, show (5 : ℕ) / 2 = 2 from rfl, setupFold_errorBatch2]
    norm_num

example : (reduction oSpec (setupFold.beepSwitch encHatFold 2 3)).perfectCompleteness init impl
    (assocRel (relJ encHatFold 3)) (assocRel (rel (setupFold.code setupFold.r))) :=
  beepSwitch_perfectCompleteness oSpec init impl setupFold encHatFold 2 3

theorem setupFold_rbrKnowledgeSoundnessSwitch :
    (verifier oSpec (setupFold.beepSwitch encHatFold 2 3)).rbrKnowledgeSoundness init impl
      (assocRel (relJRelaxed encHatFold 3 (1 / 2)))
      (assocRel (relRelaxed (setupFold.code setupFold.r) (1 / 4)))
      (rbrErrors (setupFold.beepSwitch encHatFold 2 3)
        (setupFold.errorsSwitch 1 1 (1 / 2) 2
          (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5)) (fun _ => 1) epsFold
            (fun _ => 5)) (fun _ => 5) (fun _ => 1))) :=
  beepSwitch_rbrKnowledgeSoundness oSpec init impl setupFold encHatFold 2 3 (δ := 1 / 4)
    (by norm_num) 0 (δh := 1 / 2) (by norm_num) (fun _ => 1) epsFold (fun _ => 5) (fun _ => 1)
    setupFold_hL01 setupFold_hε01 (fun j _ _ => setupFold_ht 5 (by norm_num) j) setupFold_hp

-- Its errors: `κ_pin + κ_sample = 11/12` for the verifier's message number 1,
-- `κ_query = 1/4` for the number 3, `κ_batch = 1/5` for the number 5 and `κ_fold,1 = 4/5` for
-- the number 7.
theorem setupFold_rbrErrorSwitch (i : (pSpec (setupFold.beepSwitch encHatFold 2 3)).ChallengeIdx) :
    (i.1.val = 1 → ((rbrErrors (setupFold.beepSwitch encHatFold 2 3)
        (setupFold.errorsSwitch 1 1 (1 / 2) 2
          (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5)) (fun _ => 1) epsFold
            (fun _ => 5)) (fun _ => 5) (fun _ => 1)) i : ℝ≥0) : ℝ) = 11 / 12) ∧
      (i.1.val = 3 → ((rbrErrors (setupFold.beepSwitch encHatFold 2 3)
        (setupFold.errorsSwitch 1 1 (1 / 2) 2
          (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5)) (fun _ => 1) epsFold
            (fun _ => 5)) (fun _ => 5) (fun _ => 1)) i : ℝ≥0) : ℝ) = 1 / 4) ∧
      (i.1.val = 5 → ((rbrErrors (setupFold.beepSwitch encHatFold 2 3)
        (setupFold.errorsSwitch 1 1 (1 / 2) 2
          (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5)) (fun _ => 1) epsFold
            (fun _ => 5)) (fun _ => 5) (fun _ => 1)) i : ℝ≥0) : ℝ) = 1 / 5) ∧
      (i.1.val = 7 → ((rbrErrors (setupFold.beepSwitch encHatFold 2 3)
        (setupFold.errorsSwitch 1 1 (1 / 2) 2
          (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5)) (fun _ => 1) epsFold
            (fun _ => 5)) (fun _ => 5) (fun _ => 1)) i : ℝ≥0) : ℝ) = 4 / 5) := by
  refine ⟨fun hi => ?_, fun hi => ?_, fun hi => ?_, fun hi => ?_⟩
  · rw [coe_rbrErrors, hi, show (1 : ℕ) / 2 = 0 from rfl, setupFold_errorSwitch0]
    norm_num
  · rw [coe_rbrErrors, hi, show (3 : ℕ) / 2 = 1 from rfl, setupFold_errorSwitch1]
    norm_num
  · rw [coe_rbrErrors, hi, show (5 : ℕ) / 2 = 2 from rfl, setupFold_errorSwitch2]
    norm_num
  · rw [coe_rbrErrors, hi, show (7 : ℕ) / 2 = 3 from rfl, setupFold_errorSwitch3]
    norm_num

/-! The other statements of Theorem 4.6 (of `BEEP/IORArkLib/Theorem.lean` and of
`BEEP/IORArkLib/Extra/Theorem.lean`), applied to the same setup with the data of the first part.
In the second part of the theorem the examples take the trivial MCA error `1`, the trivial list
sizes for the basic form, and `t_1 = 3`. No error is computed for them: they show only that the
hypotheses can be met. -/

-- The basic form: the second part, for the existence of an extractor, for the extractors of the
-- paper's proof, and for knowledge soundness (some extractor, and the extractors of the paper's
-- proof).
example :=
  beep_rbrKnowledgeSoundness_mca oSpec init impl setupFold (le_refl 1) (δ := 1 / 4)
    (by norm_num) 0 _ (fun _ => 1 / 5) (fun _ => 1) (fun _ => 3) (fun _ => 1)
    setupFold_ltMinDist_δAt (fun j _ => listDecodable_trivial (setupFold.code j) _)
    (fun j _ _ => mcaError_trivial _ _ _ _) setupFold_hε
    (fun j _ _ => setupFold_ht 3 (le_refl 3) j) setupFold_hp

example :=
  beep_rbrKnowledgeSoundnessWith_mca_of_isExtractor oSpec init impl setupFold (le_refl 1)
    (δ := 1 / 4) (by norm_num) 0 _ (fun _ => 1 / 5) (fun _ => 1) (fun _ => 3) (fun _ => 1)
    setupFold_ltMinDist_δAt (fun j _ => listDecodable_trivial (setupFold.code j) _)
    (fun j _ _ => mcaError_trivial _ _ _ _) setupFold_hε
    (fun j _ _ => setupFold_ht 3 (le_refl 3) j) setupFold_hp

example :=
  beep_knowledgeSoundness_mca oSpec init impl setupFold (le_refl 1) (δ := 1 / 4)
    (by norm_num) 0 _ (fun _ => 1 / 5) (fun _ => 1) (fun _ => 3) (fun _ => 1)
    setupFold_ltMinDist_δAt (fun j _ => listDecodable_trivial (setupFold.code j) _)
    (fun j _ _ => mcaError_trivial _ _ _ _) setupFold_hε
    (fun j _ _ => setupFold_ht 3 (le_refl 3) j) setupFold_hp

example :=
  beep_knowledgeSoundnessWith_mca_of_isExtractor oSpec init impl setupFold (le_refl 1)
    (δ := 1 / 4) (by norm_num) 0 _ (fun _ => 1 / 5) (fun _ => 1) (fun _ => 3) (fun _ => 1)
    setupFold_ltMinDist_δAt (fun j _ => listDecodable_trivial (setupFold.code j) _)
    (fun j _ _ => mcaError_trivial _ _ _ _) setupFold_hε
    (fun j _ _ => setupFold_ht 3 (le_refl 3) j) setupFold_hp

-- Construction 4.3 without a new oracle: the first part for the extractors of the paper's
-- proof and for knowledge soundness (some extractor, and the extractors of the paper's proof),
-- and the second part.
example :=
  beepBatch_rbrKnowledgeSoundnessWith_of_isExtractor oSpec init impl setupFold 3 (δ := 1 / 4)
    (by norm_num) 0 (fun _ => 1) epsFold (fun _ => 5) (fun _ => 1) setupFold_hL01
    setupFold_hε01 (fun j _ _ => setupFold_ht 5 (by norm_num) j) setupFold_hp

example :=
  beepBatch_knowledgeSoundness oSpec init impl setupFold 3 (δ := 1 / 4) (by norm_num) 0
    (fun _ => 1) epsFold (fun _ => 5) (fun _ => 1) setupFold_hL01 setupFold_hε01
    (fun j _ _ => setupFold_ht 5 (by norm_num) j) setupFold_hp

example :=
  beepBatch_knowledgeSoundnessWith_of_isExtractor oSpec init impl setupFold 3 (δ := 1 / 4)
    (by norm_num) 0 (fun _ => 1) epsFold (fun _ => 5) (fun _ => 1) setupFold_hL01
    setupFold_hε01 (fun j _ _ => setupFold_ht 5 (by norm_num) j) setupFold_hp

example :=
  beepBatch_rbrKnowledgeSoundness_mca oSpec init impl setupFold 3 (δ := 1 / 4) (by norm_num) 0
    (fun _ => 1) epsFold (fun _ => 1) (fun _ => 3) (fun _ => 1) setupFold_ltMinDist_δAt
    setupFold_hL01 (fun j _ _ => mcaError_trivial _ _ _ _) setupFold_hε01
    (fun j _ _ => setupFold_ht 3 (le_refl 3) j) setupFold_hp

example :=
  beepBatch_rbrKnowledgeSoundnessWith_mca_of_isExtractor oSpec init impl setupFold 3
    (δ := 1 / 4) (by norm_num) 0 (fun _ => 1) epsFold (fun _ => 1) (fun _ => 3) (fun _ => 1)
    setupFold_ltMinDist_δAt setupFold_hL01 (fun j _ _ => mcaError_trivial _ _ _ _)
    setupFold_hε01 (fun j _ _ => setupFold_ht 3 (le_refl 3) j) setupFold_hp

example :=
  beepBatch_knowledgeSoundness_mca oSpec init impl setupFold 3 (δ := 1 / 4) (by norm_num) 0
    (fun _ => 1) epsFold (fun _ => 1) (fun _ => 3) (fun _ => 1) setupFold_ltMinDist_δAt
    setupFold_hL01 (fun j _ _ => mcaError_trivial _ _ _ _) setupFold_hε01
    (fun j _ _ => setupFold_ht 3 (le_refl 3) j) setupFold_hp

example :=
  beepBatch_knowledgeSoundnessWith_mca_of_isExtractor oSpec init impl setupFold 3
    (δ := 1 / 4) (by norm_num) 0 (fun _ => 1) epsFold (fun _ => 1) (fun _ => 3) (fun _ => 1)
    setupFold_ltMinDist_δAt setupFold_hL01 (fun j _ _ => mcaError_trivial _ _ _ _)
    setupFold_hε01 (fun j _ _ => setupFold_ht 3 (le_refl 3) j) setupFold_hp

-- Construction 4.3: the same seven statements.
example :=
  beepSwitch_rbrKnowledgeSoundnessWith_of_isExtractor oSpec init impl setupFold encHatFold 2 3
    (δ := 1 / 4) (by norm_num) 0 (δh := 1 / 2) (by norm_num) (fun _ => 1) epsFold
    (fun _ => 5) (fun _ => 1) setupFold_hL01 setupFold_hε01
    (fun j _ _ => setupFold_ht 5 (by norm_num) j) setupFold_hp

example :=
  beepSwitch_knowledgeSoundness oSpec init impl setupFold encHatFold 2 3 (δ := 1 / 4)
    (by norm_num) 0 (δh := 1 / 2) (by norm_num) (fun _ => 1) epsFold (fun _ => 5)
    (fun _ => 1) setupFold_hL01 setupFold_hε01
    (fun j _ _ => setupFold_ht 5 (by norm_num) j) setupFold_hp

example :=
  beepSwitch_knowledgeSoundnessWith_of_isExtractor oSpec init impl setupFold encHatFold 2 3
    (δ := 1 / 4) (by norm_num) 0 (δh := 1 / 2) (by norm_num) (fun _ => 1) epsFold
    (fun _ => 5) (fun _ => 1) setupFold_hL01 setupFold_hε01
    (fun j _ _ => setupFold_ht 5 (by norm_num) j) setupFold_hp

example :=
  beepSwitch_rbrKnowledgeSoundness_mca oSpec init impl setupFold encHatFold 2 3 (δ := 1 / 4)
    (by norm_num) 0 (δh := 1 / 2) (by norm_num) (fun _ => 1) epsFold (fun _ => 1)
    (fun _ => 3) (fun _ => 1) setupFold_ltMinDist_δAt setupFold_hL01
    (fun j _ _ => mcaError_trivial _ _ _ _) setupFold_hε01
    (fun j _ _ => setupFold_ht 3 (le_refl 3) j) setupFold_hp

example :=
  beepSwitch_rbrKnowledgeSoundnessWith_mca_of_isExtractor oSpec init impl setupFold encHatFold
    2 3 (δ := 1 / 4) (by norm_num) 0 (δh := 1 / 2) (by norm_num) (fun _ => 1) epsFold
    (fun _ => 1) (fun _ => 3) (fun _ => 1) setupFold_ltMinDist_δAt setupFold_hL01
    (fun j _ _ => mcaError_trivial _ _ _ _) setupFold_hε01
    (fun j _ _ => setupFold_ht 3 (le_refl 3) j) setupFold_hp

example :=
  beepSwitch_knowledgeSoundness_mca oSpec init impl setupFold encHatFold 2 3 (δ := 1 / 4)
    (by norm_num) 0 (δh := 1 / 2) (by norm_num) (fun _ => 1) epsFold (fun _ => 1)
    (fun _ => 3) (fun _ => 1) setupFold_ltMinDist_δAt setupFold_hL01
    (fun j _ _ => mcaError_trivial _ _ _ _) setupFold_hε01
    (fun j _ _ => setupFold_ht 3 (le_refl 3) j) setupFold_hp

example :=
  beepSwitch_knowledgeSoundnessWith_mca_of_isExtractor oSpec init impl setupFold encHatFold
    2 3 (δ := 1 / 4) (by norm_num) 0 (δh := 1 / 2) (by norm_num) (fun _ => 1) epsFold
    (fun _ => 1) (fun _ => 3) (fun _ => 1) setupFold_ltMinDist_δAt setupFold_hL01
    (fun j _ _ => mcaError_trivial _ _ _ _) setupFold_hε01
    (fun j _ _ => setupFold_ht 3 (le_refl 3) j) setupFold_hp

/-! Two folds: the setup `setupFold2` of the first part (`k = 4` rows, the agreement loss
`s = 1`, `δ = 1/8` and `p_2 = 1/2`). The list sizes, the error bounds of the evaders and the MCA
errors are the trivial ones, so the errors are above 1: these examples show only that the
hypotheses of the statements of Theorem 4.6 can be met when there is more than one fold. -/

example := beep_perfectCompleteness oSpec init impl setupFold2 (by decide)

example :=
  beep_rbrKnowledgeSoundness oSpec init impl setupFold2 (by decide) (δ := 1 / 8) (by norm_num) 1
    _ (fun _ => 1) (fun _ => 3) (fun _ => 1 / 2)
    (fun j _ _ => listDecodable_trivial (setupFold2.code j) _)
    (fun j _ _ => errorBound_one _) setupFold2_ht (fun _ _ _ => by norm_num)

example :=
  beep_rbrKnowledgeSoundness_mca oSpec init impl setupFold2 (by decide) (δ := 1 / 8)
    (by norm_num) 1 _ (fun _ => 1) (fun _ => 1) (fun _ => 3) (fun _ => 1 / 2)
    (by rw [setupFold2_δAt0]; exact setupFold2_ltMinDist (by norm_num))
    (fun j _ => listDecodable_trivial (setupFold2.code j) _)
    (fun j _ _ => mcaError_trivial _ _ _ _) (fun j _ _ => errorBound_one _)
    setupFold2_ht (fun _ _ _ => by norm_num)

example :=
  beepBatch_rbrKnowledgeSoundness oSpec init impl setupFold2 2 (δ := 1 / 8) (by norm_num) 1 _
    (fun _ => 1) (fun _ => 3) (fun _ => 1 / 2)
    (fun j _ => listDecodable_trivial (setupFold2.code j) _)
    (fun j _ => errorBound_one _) setupFold2_ht (fun _ _ _ => by norm_num)

example :=
  beepSwitch_rbrKnowledgeSoundness oSpec init impl setupFold2 encHatFold2 5 0 (δ := 1 / 8)
    (by norm_num) 1 (δh := 1 / 3) (by norm_num) _ (fun _ => 1) (fun _ => 3) (fun _ => 1 / 2)
    (fun j _ => listDecodable_trivial (setupFold2.code j) _)
    (fun j _ => errorBound_one _) setupFold2_ht (fun _ _ _ => by norm_num)

example :=
  beepSwitch_rbrKnowledgeSoundness_mca oSpec init impl setupFold2 encHatFold2 5 0 (δ := 1 / 8)
    (by norm_num) 1 (δh := 1 / 3) (by norm_num) _ (fun _ => 1) (fun _ => 1) (fun _ => 3)
    (fun _ => 1 / 2) (by rw [setupFold2_δAt0]; exact setupFold2_ltMinDist (by norm_num))
    (fun j _ => listDecodable_trivial (setupFold2.code j) _)
    (fun j _ _ => mcaError_trivial _ _ _ _) (fun j _ => errorBound_one _)
    setupFold2_ht (fun _ _ _ => by norm_num)

/-! Composition, as in Lemma 2.13, with BEEP as the first protocol. -/

-- For every protocol `I₂` that starts from the relation `R_C` that BEEP reduces to: if `I₂` is
-- perfectly complete (Definition 2.9), then BEEP followed by `I₂` is perfectly complete, in
-- ArkLib's sense. This is a general theorem of `Proof.lean`: its hypotheses are Definition 2.9.
example {Inp₃ Orc₃ Wit₃ : Type} [Nonempty Inp₃] [Nonempty Orc₃]
    (I₂ : IOR (List (ZMod 5 × (Row setupFold.r setupFold.r × Fin 2 → ZMod 5)))
      (Fin 4 → Row setupFold.r setupFold.r → ZMod 5)
      (Row setupFold.r setupFold.r × Fin 2 → ZMod 5) Inp₃ Orc₃ Wit₃)
    {Rel₃ : Set (Inp₃ × Orc₃ × Wit₃)}
    (h₂ : I₂.Complete (rel (setupFold.code setupFold.r)) Rel₃) :
    ((reduction oSpec setupFold.beep).append (reduction oSpec I₂)).perfectCompleteness init impl
      (assocRel setupFold.relIn) (assocRel Rel₃) :=
  append_perfectCompleteness_proof oSpec setupFold.beep I₂ init impl
    (setupFold.beep_complete_proof (le_refl 1)) h₂

-- And if the verifier of `I₂` has ArkLib's round-by-round knowledge soundness from the relaxed
-- relation `R_C^δ` with the errors `ε₂`, then the verifier of BEEP followed by that of `I₂` has
-- it from the relaxed relation `R_{C^{≡k}}^{δ_0}`, with the errors of BEEP on the challenges of
-- BEEP and the errors `ε₂` on those of `I₂`. This is a statement of `Extra/Theorem.lean`.
example {Inp₃ Orc₃ Wit₃ WitC : Type}
    (I₂ : IOR (List (ZMod 5 × (Row setupFold.r setupFold.r × Fin 2 → ZMod 5)))
      (Fin 4 → Row setupFold.r setupFold.r → ZMod 5)
      (Row setupFold.r setupFold.r × Fin 2 → ZMod 5) Inp₃ Orc₃ Wit₃)
    {rel₃ : Set ((Inp₃ × Orc₃) × WitC)} {ε₂ : (pSpec I₂).ChallengeIdx → ℝ≥0}
    (h₂ : (verifier oSpec I₂).rbrKnowledgeSoundness init impl
      (assocRel (relRelaxed (setupFold.code setupFold.r) (1 / 4))) rel₃ ε₂) :
    ((verifier oSpec setupFold.beep).append (verifier oSpec I₂)).rbrKnowledgeSoundness init impl
      (assocRel (setupFold.relInRelaxed (setupFold.δAt (1 / 4) 0 0))) rel₃
      (Sum.elim
        (rbrErrors setupFold.beep
          (setupFold.errors (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5))
            (fun _ => 1) (fun _ => 1 / 5) (fun _ => 5)) (fun _ => 5) (fun _ => 1)))
        ε₂ ∘ ChallengeIdx.sumEquiv.symm) :=
  append_rbrKnowledgeSoundness oSpec init impl setupFold.beep I₂
    (setupFold_rbrKnowledgeSoundness oSpec init impl) h₂

/-! Theorem 4.6 in ArkLib's interaction layer, for the three forms: the two general theorems of
`BEEP/IORArkLib/Proof.lean` on that layer, applied to the theorems for Definitions 2.9 and 2.12
of the first part. -/

-- Completeness, for every shared oracle `world`: the basic form, with the statement written
-- out, and then the other two forms.
example (world : StatefulOracle unifSpec oSpec) :
    (Interactive.Legacy.embedReduction (reduction oSpec setupFold.beep)).completeness
      (world.prod (.ofStateless
        (Interactive.Legacy.plainChallengeImpl
          (ProtocolSpec.challengeQueryImpl (pSpec := pSpec setupFold.beep)))))
      (Interactive.Legacy.legacyRel (assocRel setupFold.relIn))
      ((Interactive.Legacy.legacyRel (assocRel (rel (setupFold.code setupFold.r)))).const _)
      (fun _ o => some o.1) Interactive.Extractor.OutputReader.ofPair (fun _ w => w) 0 :=
  interaction_completeness_of_complete_proof oSpec setupFold.beep world
    (setupFold.beep_complete_proof (le_refl 1))

example (world : StatefulOracle unifSpec oSpec) :=
  interaction_completeness_of_complete_proof oSpec (setupFold.beepBatch 3) world
    (setupFold.beepBatch_complete_proof 3)

example (world : StatefulOracle unifSpec oSpec) :=
  interaction_completeness_of_complete_proof oSpec (setupFold.beepSwitch encHatFold 2 3) world
    (setupFold.beepSwitch_complete_proof encHatFold 2 3)

-- Round-by-round knowledge soundness, with the errors of the first part of Theorem 4.6: the
-- basic form, with the statement written out, and then the other two forms. The type `σ` of the
-- states of the shared oracle is nonempty, as ArkLib's definition asks.
theorem setupFold_interaction_rbrKnowledgeSoundness [Nonempty σ] :
    Interactive.Verifier.rbrKnowledgeSoundnessOfNodes
      (Interactive.Legacy.embedVerifier (verifier oSpec setupFold.beep)) impl
      (fun stmt w => (stmt, w) ∈ assocRel (setupFold.relInRelaxed (setupFold.δAt (1 / 4) 0 0)))
      (fun _ _ stmtOut w =>
        (stmtOut, w) ∈ assocRel (relRelaxed (setupFold.code setupFold.r) (1 / 4)))
      (Interactive.Legacy.plainChallengeImpl
        (ProtocolSpec.challengeQueryImpl (pSpec := pSpec setupFold.beep)))
      (fun c => rbrErrors setupFold.beep
        (setupFold.errors (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5))
          (fun _ => 1) (fun _ => 1 / 5) (fun _ => 5)) (fun _ => 5) (fun _ => 1))
        (Interactive.Legacy.challengeRound 0 (2 * setupFold.beep.rounds) (Nat.zero_add _) c)) :=
  interaction_rbrKnowledgeSoundness_of_rbrKnowledgeSound_proof oSpec setupFold.beep impl
    setupFold_rbr

-- The error of a step of the embedded protocol is the one that `rbrErrors` gives to a challenge
-- of `pSpec`, and for every challenge of `pSpec` it is `5/12` or `4/5`, as proved above. So in
-- this statement too every error is below 1.
theorem setupFold_rbrError_cases (i : (pSpec setupFold.beep).ChallengeIdx) :
    ((rbrErrors setupFold.beep
      (setupFold.errors (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5))
        (fun _ => 1) (fun _ => 1 / 5) (fun _ => 5)) (fun _ => 5) (fun _ => 1)) i : ℝ≥0) : ℝ) =
      5 / 12 ∨
    ((rbrErrors setupFold.beep
      (setupFold.errors (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5))
        (fun _ => 1) (fun _ => 1 / 5) (fun _ => 5)) (fun _ => 5) (fun _ => 1)) i : ℝ≥0) : ℝ) =
      4 / 5 :=
  (setupFold_challengeIdx i).imp (setupFold_rbrError0 i) (setupFold_rbrError1 i)

-- What this statement says. The notion of the interaction layer says that a knowledge state
-- function exists, and the functions that extract are part of that object, so the statement
-- names no extractor. ArkLib proves that it is equivalent to the statement
-- `setupFold_rbrKnowledgeSoundness` above, in which the extractor is any function, for every
-- `init`. (ArkLib's theorem has a hypothesis on the knowledge state functions of the verifier,
-- which holds because the verifier does not query the shared oracle.)
example [Nonempty σ] :
    Interactive.Verifier.rbrKnowledgeSoundnessOfNodes
      (Interactive.Legacy.embedVerifier (verifier oSpec setupFold.beep)) impl
      (fun stmt w => (stmt, w) ∈ assocRel (setupFold.relInRelaxed (setupFold.δAt (1 / 4) 0 0)))
      (fun _ _ stmtOut w =>
        (stmtOut, w) ∈ assocRel (relRelaxed (setupFold.code setupFold.r) (1 / 4)))
      (Interactive.Legacy.plainChallengeImpl
        (ProtocolSpec.challengeQueryImpl (pSpec := pSpec setupFold.beep)))
      (fun c => rbrErrors setupFold.beep
        (setupFold.errors (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5))
          (fun _ => 1) (fun _ => 1 / 5) (fun _ => 5)) (fun _ => 5) (fun _ => 1))
        (Interactive.Legacy.challengeRound 0 (2 * setupFold.beep.rounds) (Nat.zero_add _) c)) ↔
    (verifier oSpec setupFold.beep).rbrKnowledgeSoundness init impl
      (assocRel (setupFold.relInRelaxed (setupFold.δAt (1 / 4) 0 0)))
      (assocRel (relRelaxed (setupFold.code setupFold.r) (1 / 4)))
      (rbrErrors setupFold.beep
        (setupFold.errors (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5))
          (fun _ => 1) (fun _ => 1 / 5) (fun _ => 5)) (fun _ => 5) (fun _ => 1))) :=
  Interactive.Legacy.rbrKnowledgeSoundness_iff init impl (verifier oSpec setupFold.beep) _ _ _
    (fun _ _ K => Interactive.Legacy.KnowledgeTerminalCertificate.of_stateIndependent
      (fun _ _ _ _ => rfl) K)

example [Nonempty σ] :=
  interaction_rbrKnowledgeSoundness_of_rbrKnowledgeSound_proof oSpec (setupFold.beepBatch 3)
    impl setupFold_rbrBatch

example [Nonempty σ] :=
  interaction_rbrKnowledgeSoundness_of_rbrKnowledgeSound_proof oSpec
    (setupFold.beepSwitch encHatFold 2 3) impl setupFold_rbrSwitch

end Examples

end BEEP.IORArkLib
EOF
  # The 3 theorems of Theorem.lean (the three first names) and the 43 of Extra/Theorem.lean: the 27 statements
  # of Theorem 4.6, the three on the extractors, the composition, and the fifteen reading aids;
  for t in beepSwitch_perfectCompleteness beepSwitch_rbrKnowledgeSoundness \
      beepSwitch_rbrKnowledgeSoundness_mca beepSwitch_rbrKnowledgeSoundnessWith_of_isExtractor \
      beepSwitch_rbrKnowledgeSoundnessWith_mca_of_isExtractor beepSwitch_knowledgeSoundness \
      beepSwitch_knowledgeSoundness_mca beepSwitch_knowledgeSoundnessWith_of_isExtractor \
      beepSwitch_knowledgeSoundnessWith_mca_of_isExtractor \
      beepBatch_perfectCompleteness beepBatch_rbrKnowledgeSoundness \
      beepBatch_rbrKnowledgeSoundness_mca beepBatch_rbrKnowledgeSoundnessWith_of_isExtractor \
      beepBatch_rbrKnowledgeSoundnessWith_mca_of_isExtractor beepBatch_knowledgeSoundness \
      beepBatch_knowledgeSoundness_mca beepBatch_knowledgeSoundnessWith_of_isExtractor \
      beepBatch_knowledgeSoundnessWith_mca_of_isExtractor \
      beep_perfectCompleteness beep_rbrKnowledgeSoundness beep_rbrKnowledgeSoundness_mca \
      beep_rbrKnowledgeSoundnessWith_of_isExtractor \
      beep_rbrKnowledgeSoundnessWith_mca_of_isExtractor beep_knowledgeSoundness \
      beep_knowledgeSoundness_mca beep_knowledgeSoundnessWith_of_isExtractor \
      beep_knowledgeSoundnessWith_mca_of_isExtractor \
      Setup.exists_isExtractorSwitch Setup.exists_isExtractorBatch Setup.exists_isExtractor \
      append_rbrKnowledgeSoundness \
      pSpec_dir_even pSpec_dir_odd pSpec_type_even pSpec_type_odd coe_rbrErrors \
      Setup.beepSwitch_rounds Setup.beepBatch_rounds Setup.beep_rounds Setup.foldM_eq_of_caUpTo \
      Setup.code_enc_apply Setup.code_fold Setup.foldW_eq_fold relJ_iff relJRelaxed_iff card_row; do
    echo "#print axioms BEEP.IORArkLib.$t"
  done
  # of Defs.lean, the four theorems, the instance and three definitions of the translation to ArkLib, and of
  # Extra/Defs.lean the extractor;
  for t in typeAt_even typeAt_odd message_eq challenge_eq instSampleableChallenge verifier prover \
      reduction extractor; do
    echo "#print axioms BEEP.IORArkLib.$t"
  done
  # of the first part of Proof.lean, the five definitions of Section 2.4 in the paper's form;
  for t in IOR.honest IOR.Complete KState IOR.RBRErrors IOR.RBRKnowledgeSound; do
    echo "#print axioms BEEP.IORArkLib.$t"
  done
  # of its second part, the fifteen theorems for these definitions (Theorem 4.6 for the three forms), and
  # lemmas of the paper and of the proof;
  for t in Setup.beepSwitch_complete_proof Setup.beepSwitch_rbr_proof Setup.beepSwitch_rbr_mca_proof \
      Setup.beepSwitch_rbr_of_isExtractor_proof Setup.beepSwitch_rbr_mca_of_isExtractor_proof \
      Setup.beepBatch_complete_proof Setup.beepBatch_rbr_proof Setup.beepBatch_rbr_mca_proof \
      Setup.beepBatch_rbr_of_isExtractor_proof Setup.beepBatch_rbr_mca_of_isExtractor_proof \
      Setup.beep_complete_proof Setup.beep_rbr_proof Setup.beep_rbr_mca_proof \
      Setup.beep_rbr_of_isExtractor_proof Setup.beep_rbr_mca_of_isExtractor_proof \
      Setup.rbr_core Setup.fold_round_le Setup.good_extr \
      Setup.isExtractor_extAt Setup.stateAt_full Setup.prob_Dev_le Setup.prob_Bad_zero_le \
      Setup.card_Bad_next_le Setup.honest_all caUpTo_of_not_deepMCABad relDist_le_of_caUpTo \
      Setup.rbrSwitch_core Setup.rbrBatch_core Setup.foldPin_round_le Setup.sample_round_le \
      Setup.query_round_le Setup.batch_round_le Setup.prob_Pin_le prob_pin_le prob_batch_le \
      prob_query_le Setup.goodPin_last_iff Setup.stateSwitch_full Setup.stateBatch_full \
      Setup.isExtractorSwitch_extAtSwitch Setup.isExtractorBatch_extAtBatch \
      Setup.honestSwitch_all Setup.honestBatch_all Setup.prob_EvE_le Setup.prob_EvE_mca_le; do
    echo "#print axioms BEEP.IORArkLib.$t"
  done
  # of its third part, the ten general theorems (from the definitions of Section 2.4 to ArkLib's), the
  # theorem behind the composition of Extra/Theorem.lean, and lemmas of the proof;
  for t in perfectCompleteness_of_complete_proof rbrKnowledgeSoundness_of_rbrKnowledgeSound_proof \
      rbrKnowledgeSoundnessWith_of_rbrErrors_proof \
      rbrKnowledgeSoundnessWith_of_forall_rbrErrors_proof \
      knowledgeSoundness_of_rbrKnowledgeSound_proof knowledgeSoundnessWith_of_rbrErrors_proof \
      knowledgeSoundnessWith_of_forall_rbrErrors_proof append_perfectCompleteness_proof \
      interaction_completeness_of_complete_proof \
      interaction_rbrKnowledgeSoundness_of_rbrKnowledgeSound_proof \
      append_rbrKnowledgeSoundness_proof \
      cast_eq_cast_of_heq msgOf_concat_lt chalOf_concat_lt msgOf_concat_last chalOf_concat_last \
      transcriptOf_concat transcriptOf_heq ksfFun_even ksfFun_odd ksf_empty_aux ksf_next_aux \
      ksf_full_aux ksf_event_aux prEvent_uniformSample_le_of_card extractMid_even \
      extractMid_odd even_of_dir odd_of_dir verifier_output ksf rbr_bound honest_concat \
      prover_heq eq_of_mem_support_pure transcriptOf_eq_honest honest_runToRound guardedForm \
      chalEquiv sum_rbrErrors; do
    echo "#print axioms BEEP.IORArkLib.$t"
  done
  # and the theorems of the examples.
  for t in setupFold_errorBound setupFold_listDecodable setupFold_rbr setupFold_error0 setupFold_error1 \
      setupFold_rbr_of_isExtractor listDecodable_trivial mcaError_trivial card_differ_ge \
      setupFold_ltMinDist errorBound_one setupFold2_ht setupFold2_ltMinDist \
      setupFold_listDecodable_level setupFold_rbrBatch setupFold_errorBatch0 \
      setupFold_errorBatch1 setupFold_errorBatch2 setupFold_rbrSwitch setupFold_errorSwitch0 \
      setupFold_errorSwitch1 setupFold_errorSwitch2 setupFold_errorSwitch3 \
      setupFold_rbrKnowledgeSoundness setupFold_challengeIdx setupFold_rbrError0 \
      setupFold_rbrError1 setupFold_rbrKnowledgeSoundnessWith setupFold_knowledgeSoundness \
      setupFold_knowledgeError setupFold_knowledgeSoundnessWith \
      setupFold_rbrKnowledgeSoundnessBatch setupFold_rbrErrorBatch \
      setupFold_rbrKnowledgeSoundnessSwitch setupFold_rbrErrorSwitch \
      setupFold_interaction_rbrKnowledgeSoundness setupFold_rbrError_cases; do
    echo "#print axioms BEEP.IORArkLib.$t"
  done
} > "$OUT/ExamplesIORArkLib.lean"
run_examples "$OUT/ExamplesIORArkLib.lean"
echo "== the statements of Theorem.lean and of Extra/Theorem.lean mention only their files of definitions, ArkLib, VCVio and Mathlib, and their axioms (file $OUT/StatementsIORArkLib.lean)"
cat > "$OUT/StatementsIORArkLib.lean" <<'EOF'
import BEEP.IORArkLib.Theorem
import BEEP.IORArkLib.Extra.Theorem
open Lean

-- For every declaration of the module `thms`: it is a theorem, each constant in its statement is
-- declared by one of the modules `defs` or by a module outside `BEEP` (ArkLib, VCVio, Mathlib,
-- Lean), and it depends on no axiom other than `propext`, `Classical.choice` and `Quot.sound`.
-- The module declares `count` theorems and nothing else. It is an error otherwise. (The function
-- of check.sh, with the number of the theorems.)
def checkStatements (defs : List Name) (thms : Name) (count : Nat) : CoreM Unit := do
  let env ← getEnv
  let some idx := env.getModuleIdx? thms | throwError "the module {thms} is not imported"
  let names := env.header.moduleData[idx.toNat]!.constNames
  if names.isEmpty then throwError "{thms} declares nothing"
  for n in names do
    let some ci := env.find? n | throwError "unknown declaration {n}"
    unless ci matches .thmInfo _ do
      throwError "{thms} declares {n}, which is not a theorem"
    for c in ci.type.getUsedConstants do
      if let some i := env.getModuleIdxFor? c then
        let m := env.header.moduleNames[i.toNat]!
        if (`BEEP).isPrefixOf m && !defs.contains m then
          throwError "the statement of {n} mentions {c}, which {m} declares"
    for a in (← collectAxioms n) do
      unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
        throwError "{n} depends on the axiom {a}"
  unless names.size == count do
    throwError "{thms} has {names.size} theorems, and not {count}"
  let sorted := names.qsort fun a b => a.toString < b.toString
  IO.println s!"{thms}: the statements of its {names.size} theorems mention only {defs} and declarations outside BEEP (ArkLib, VCVio, Mathlib), and the theorems depend on no axiom other than propext, Classical.choice and Quot.sound: {sorted.toList}"

-- The three statements of Theorem.lean: nothing of Extra/Defs.lean.
#eval checkStatements [`BEEP.IORArkLib.Defs, `BEEP.Scalar.Defs] `BEEP.IORArkLib.Theorem 3
-- The 43 statements of Extra/Theorem.lean.
#eval checkStatements [`BEEP.IORArkLib.Defs, `BEEP.IORArkLib.Extra.Defs, `BEEP.Scalar.Defs]
  `BEEP.IORArkLib.Extra.Theorem 43
EOF
lean_with_beep "$OUT/StatementsIORArkLib.lean"
echo "== every declaration of Defs.lean and of Extra/Defs.lean is needed by a statement of Theorem 4.6 of its file of statements (file $OUT/NeededIORArkLib.lean)"
cat > "$OUT/NeededIORArkLib.lean" <<'EOF'
import BEEP.IORArkLib.Theorem
import BEEP.IORArkLib.Extra.Theorem
open Lean

-- The statements of Theorem 4.6: the theorems `BEEP.IORArkLib.x` of Theorem.lean and of
-- Extra/Theorem.lean whose name `x` starts with `beep_`, `beepBatch_` or `beepSwitch_`.
def isStatementOfTheorem46 (n : Name) : Bool :=
  match n with
  | .str (.str (.str .anonymous "BEEP") "IORArkLib") s =>
    s.startsWith "beep_" || s.startsWith "beepBatch_" || s.startsWith "beepSwitch_"
  | _ => false

-- A declaration that a person wrote (a definition, a theorem, a structure, an instance), and not
-- what Lean generates for it (constructors, projections, recursors, auxiliary declarations): the
-- line of the file at which it starts. A structure counts with its fields.
def writtenAt (n : Name) : CoreM (Option Nat) := do
  let env ← getEnv
  if n.isInternalDetail || env.isProjectionFn n then return none
  match env.find? n with
  | none | some (.ctorInfo _) | some (.recInfo _) => return none
  | _ => pure ()
  if isAuxRecursor env n || isNoConfusion env n then return none
  let some r ← findDeclarationRanges? n | return none
  return some r.range.pos.line

-- Every declaration that a person wrote in the module `defs` is mentioned in the statement of
-- one of the `count` statements of Theorem 4.6 of the module `thms`, or in the type or in the
-- value of a declaration of `defs` that is, and there are `decls` of them. It is an error
-- otherwise.
def checkDefsNeeded (defs thms : Name) (count decls : Nat) : CoreM Unit := do
  let env ← getEnv
  let some dIdx := env.getModuleIdx? defs | throwError "the module {defs} is not imported"
  let some tIdx := env.getModuleIdx? thms | throwError "the module {thms} is not imported"
  let inDefs (n : Name) : Bool := env.getModuleIdxFor? n == some dIdx
  let stmts := env.header.moduleData[tIdx.toNat]!.constNames.filter isStatementOfTheorem46
  unless stmts.size == count do
    throwError "{thms} has {stmts.size} statements of Theorem 4.6, and not {count}"
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[]
  for n in stmts do
    let some ci := env.find? n | throwError "unknown declaration {n}"
    todo := todo ++ ci.type.getUsedConstants
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n || !inDefs n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    todo := todo ++ ci.type.getUsedConstants
    match ci with
    | .defnInfo v => todo := todo ++ v.value.getUsedConstants
    | .thmInfo v => todo := todo ++ v.value.getUsedConstants
    | .opaqueInfo v => todo := todo ++ v.value.getUsedConstants
    | .inductInfo v => todo := todo ++ v.ctors.toArray
    | .ctorInfo v => todo := todo.push v.induct
    | _ => pure ()
  let mut written : Array (Nat × Name) := #[]
  for n in env.header.moduleData[dIdx.toNat]!.constNames do
    if let some l ← writtenAt n then written := written.push (l, n)
  if written.isEmpty then throwError "{defs} declares nothing"
  let missing := (written.filter fun x => !seen.contains x.2).qsort fun a b => a.1 < b.1
  unless missing.isEmpty do
    let lines := missing.toList.map fun x => s!"{x.2} (line {x.1})"
    throwError "{defs} declares what no statement of Theorem 4.6 needs: {lines}"
  unless written.size == decls do
    throwError "{defs} has {written.size} declarations, and not {decls}"
  IO.println s!"{defs}: each of its {written.size} declarations is needed by one of the {stmts.size} statements of Theorem 4.6 of {thms}"

-- Defs.lean: the three statements of Theorem.lean.
#eval checkDefsNeeded `BEEP.IORArkLib.Defs `BEEP.IORArkLib.Theorem 3 57
-- Extra/Defs.lean: the 24 statements of Theorem 4.6 that are in Extra/Theorem.lean.
#eval checkDefsNeeded `BEEP.IORArkLib.Extra.Defs `BEEP.IORArkLib.Extra.Theorem 24 35
EOF
lean_with_beep "$OUT/NeededIORArkLib.lean"
echo "== done"
