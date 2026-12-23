#!/bin/sh
# [AI-drafted (claude-opus-5-5), 2026-11-14, at the author's request; please review]
# [AI-revised (claude-opus-5-5), 2026-11-16: copied into the repository BEEP; the paper's numbers in the comments
# are those of its current numbering within sections (Theorem 5.3, Lemma 5.5); please review]
# [AI-revised (claude-fable-5-2), 2026-11-16, at the author's request: the script also checks the formalization of
# Theorem 3.4, with its own examples and axioms; the files are compiled once into a scratch folder, and the root
# file BEEP.lean and the examples import them from there; please review]
# [AI-revised (claude-fable-5-2), 2026-11-17, at the author's request: the two Lean files are now six, BEEP/Scalar
# (Theorem 3.4) and BEEP/Affine (Theorem 5.3), each with Defs.lean, Proof.lean and Theorem.lean. The script
# compiles them in the order of their imports. The examples are the same, in the namespaces BEEP.Scalar and
# BEEP.Affine. New: steps 1 and 5, and the script now stops with an error if a theorem depends on an axiom other
# than the three standard ones; please review]
# [AI-revised (claude-fable-5-2), 2026-11-17, later: in the examples, `hits` takes the pair `(b₁, b₂)`]
# [AI-revised (claude-fable-5-2), 2026-12-09, at the author's request ("update the Lean formalization so it matches
# the new Section 3"): the examples and the list of theorems of BEEP/Scalar are those of the new statements (the
# agreement loss, replies and bad folding challenges, the second part of the theorem, Lemma 3.13, Theorem 1.2, the
# example of Remark 3.7). Three changes are not about Section 3. First, Lean and Mathlib are now those of this
# Lake project (v4.36.0, the versions of lean-toolchain and lakefile.toml since December 6), or of the project
# given in BEEP_LAKE_DIR, and no longer the build of ~/math in lean (v4.30.0). Second, the root file BEEP.lean is
# no longer type-checked: since December 6 it also imports BEEP/IOP, which needs ArkLib. Third, step 5 also checks
# the axioms of every theorem of the two Theorem.lean; please review]
# [AI-revised (claude-fable-5-2), 2026-12-16, at the author's request, which was to check that the Lean statements
# are those of the paper and to follow the definitions of the paper: the examples and the lists of theorems are
# those of the statements of that day. In BEEP/Scalar: the proximity parameter δ, the MCA-bad elements with
# respect to a set of pairs of codewords, constraints and DEEP-MCA-bad challenges, Lemmas 3.7, 3.8 and 3.12 of
# the PDF of December 16. In BEEP/Affine: the proximity parameter δ in the definitions, and `affine_main` in
# place of `affine_main_delta`. The steps of the script are unchanged; please review]
# [AI-revised (claude-fable-5-2), 2026-12-16, later, at the author's request, which was to formalize Theorem 4.6:
# the script also checks BEEP/Fold (Theorem 4.6), which builds on BEEP/Scalar. Its three files are compiled after
# those of BEEP/Scalar; step 1 checks their imports, step 5 (new) has their examples, and the check of the
# statements (now step 6) takes a list of files of definitions, because the statements of BEEP/Fold also mention
# definitions of BEEP/Scalar/Defs.lean. In BEEP/Scalar the symbols of the code are now in any F-vector space and
# a message is indexed by any finite type: the examples of step 4 give these two types, and are otherwise
# unchanged; please review]
# [AI-revised (claude-fable-5-2), 2026-12-18, at the author's request, which was to update the formalization
# after the changes to the main results of Section 4: step 5 also has examples for the new statements of
# BEEP/Fold, namely Theorem 4.6 for Construction 4.3 as an IOR from R_Ĉ to R_C (`beepSwitch_*`) and for its case
# without a new oracle (`beepBatch_*`), and its list of theorems has the new statements and the new lemmas of the
# proof. The steps of the script and the examples of December 16 are unchanged; please review]
# [AI-revised (claude-fable-5-2), 2026-12-22, after the author renamed the folder BEEP/Fold to BEEP/IOR (commit
# 452e687): the script reads the three files from BEEP/IOR, the examples of step 5 are in the namespace
# BEEP.IOR and go to the file ExamplesIOR.lean (it was ExamplesFold.lean), and the description below has the
# new names. The steps and the examples are unchanged. The entries above keep the name of their day; please
# review]
# [AI-revised (claude-fable-5-2), 2026-12-23, at the author's request, which was to update this repository from
# the branch samples-once-list-free of recmo/BEEP without BEEP/IOP: the sentence on the root file BEEP.lean in
# step 2. The rest is the script of that branch (commit edd4cae); please review]
# Checks the Lean formalizations of Theorems 3.4, 4.6 and 5.3 of the BEEP paper (paper/main.typ), in about
# two minutes on an idle machine. It uses the Lean toolchain and the compiled Mathlib of a Lake project: by
# default this folder (Mathlib v4.36.0, see lakefile.toml; `lake exe cache get` downloads its compiled files), or
# the folder given in the environment variable BEEP_LAKE_DIR. Every `lean` call passes the options of
# lakefile.toml, `-DautoImplicit=false -DrelaxedAutoImplicit=false`, so that an undeclared name in a statement is
# an error instead of an automatically bound implicit variable.
#   1. BEEP/Scalar/Defs.lean and BEEP/Affine/Defs.lean, the files of definitions, import Mathlib only, and
#      BEEP/IOR/Defs.lean imports BEEP/Scalar/Defs.lean only (Theorem 4.6 is about the codes and the notions of
#      Section 3). Each Proof.lean imports the Defs.lean of its folder, and BEEP/IOR/Proof.lean also
#      BEEP/Scalar/Theorem.lean, for Theorem 3.4. The three Proof.lean contain definitions and theorems only (no
#      notation, no instance, no attribute, no axiom), so they cannot change how a statement of Theorem.lean is
#      read;
#   2. the nine files type-check, in the order Defs.lean, Proof.lean, Theorem.lean, with BEEP/Scalar before
#      BEEP/IOR (no output from Lean means success). The root file BEEP.lean is not checked: it also imports
#      BEEP/IORArkLib, which this script does not cover (`lake build` compiles everything, ArkLib included).
#      Step 6
#      imports the three Theorem.lean, so the formalizations can be used together;
#   3. examples for BEEP/Affine apply its theorems to concrete data, with every hypothesis proved: a `Setup` over
#      ZMod 5 with the weights (1, α), another with the weights (1 - α, α) of Section 4, and `affine_main` for
#      both, with δ = 1/4, three samples and the trivial list size. So the hypotheses can be met; with the
#      trivial list size the bounds are above 1, so the examples show that the theorem applies, not a useful
#      bound. They also apply `affine_main` with an assumed list decodability (the general case), and
#      `fold_challenge_le`;
#   4. examples for BEEP/Scalar do the same for Theorem 3.4: a Reed-Solomon code of dimension 2 on four points of
#      ZMod 5 (its symbols are in the field itself), the univariate zero evader with one sample and its error
#      bound 1/5 (proved), and the weights (1, α) and (1 - α, α). They apply the first part of the theorem
#      (`main_thm`) for both weights with δ = 1/4, for the threshold t = 7/2, and with δ = 1/2 and the agreement
#      loss 1; the second part (`main_thm_mca`) with δ = 1/4, without agreement loss and with the agreement loss
#      1; Lemmas 3.7, 3.8 and 3.12; and Theorem 1.2 with δ = 1/4 and with δ = 1/8, for which ⌊δ n⌋ = 0. They use
#      the trivial list sizes, the trivial MCA error 1 and the relative minimum distance 3/4 of the code
#      (proved). Again, the bounds are above 1. They also exhibit a pretender, a folding challenge of
#      Theorem 1.2 and a DEEP-MCA-bad challenge in a concrete case, so the definitions are not vacuous;
#   5. examples for BEEP/IOR do the same for Theorem 4.6 with k = 2 rows: the Reed-Solomon code of step 4, the
#      chain of zero evaders made of the univariate evader with one sample on the 2 × 2 messages and on their
#      rows (the link map is ψ(b, b') = b + z² b'), δ = 1/4 and no agreement loss. For the basic form of
#      Construction 4.3 they apply completeness; the
#      first part of the theorem with the list size L_1 = 1 (unique decoding, proved), the error bound 1/5
#      (proved) and t_1 = 5, and they prove that its errors are κ_sample = 5/12 and κ_fold,1 = 4/5, so here the
#      statement is not one that holds for every protocol; the same errors for every extractor that solves the
#      system of the paper's proof, and that such an extractor exists; the form of Definition 2.12 without an
#      extractor; the second part with the trivial MCA error 1, the trivial list sizes and the relative minimum
#      distance 3/4 (with these the errors are above 1: the hypotheses can be met); and the second line of the
#      system of the extractor. For Construction 4.3 without a new oracle (three linear constraints) and for
#      Construction 4.3 itself (the code Ĉ is C^{≡2} on its 8 entries, with two queries, three linear
#      constraints and δ̂ = 1/2) they apply completeness and the first part with L_0 = L_1 = 1 (proved), the
#      error bounds ε_0 = 1 (the trivial one) and ε_1 = 1/5 and t_1 = 5, and they prove that the errors are
#      κ_pin + κ_sample = 11/12, κ_query = 1/4, κ_batch = 1/5 and κ_fold,1 = 4/5; the same errors for every
#      extractor of the paper's proof, and that one exists; the numbers of rounds; the second part with the
#      trivial MCA error; and that the relations for instances with J linear constraints are those of the
#      paper. A second setup with k = 4 rows, the agreement loss 1 and p_2 = 1/2 shows that the hypotheses of
#      the statements can be met with two folds;
#   6. the statement of every theorem of the three Theorem.lean mentions only declarations of the Defs.lean of
#      its folder and of Mathlib, and in BEEP/IOR also of BEEP/Scalar/Defs.lean (to know what these theorems
#      say, it is enough to read these files of definitions and Theorem.lean), and each of these theorems
#      depends only on the axioms propext, Classical.choice and Quot.sound;
#   7. the axioms of the theorems listed in steps 3, 4 and 5 (those of the Theorem.lean of BEEP/Scalar and of
#      BEEP/IOR, lemmas of the paper and of the proofs, and the examples among them) are printed, and each must
#      depend only on these three axioms.
# The compiled files and the example files go to the folder $TMPDIR/beep-lean-check (or /tmp/beep-lean-check);
# nothing is written next to this script.
# Do not run it while a benchmark campaign holds /tmp/bitz-bench.lock.
set -e
HERE="$(cd "$(dirname "$0")" && pwd)"
# The Lake project whose Lean toolchain and compiled Mathlib are used.
LAKE_DIR="${BEEP_LAKE_DIR:-$HERE}"
OUT="${TMPDIR:-/tmp}/beep-lean-check"
if [ -e /tmp/bitz-bench.lock ]; then
  echo "a benchmark campaign holds /tmp/bitz-bench.lock; not checking now" >&2
  exit 1
fi
if ! command -v lake > /dev/null; then
  echo "lake is not on the PATH (elan installs it in ~/.elan/bin)" >&2
  exit 1
fi
echo "== the imports of the files of definitions and of proofs; the files of proofs have definitions and theorems only"
for d in Scalar IOR Affine; do
  # The `import` lines that Defs.lean and Proof.lean of this folder must have, one per line.
  if [ "$d" = IOR ]; then
    defs_imports="import BEEP.Scalar.Defs"
    proof_imports="import BEEP.IOR.Defs
import BEEP.Scalar.Theorem"
  else
    defs_imports="import Mathlib"
    proof_imports="import BEEP.$d.Defs"
  fi
  if [ "$(grep '^import' "$HERE/BEEP/$d/Defs.lean")" != "$defs_imports" ]; then
    echo "BEEP/$d/Defs.lean must have these imports and no other: $defs_imports" >&2
    exit 1
  fi
  if [ "$(grep '^import' "$HERE/BEEP/$d/Proof.lean")" != "$proof_imports" ]; then
    echo "BEEP/$d/Proof.lean must have these imports and no other: $proof_imports" >&2
    exit 1
  fi
  # A command of Proof.lean that could change the meaning of a later file: none is allowed.
  if grep -n -E '^[[:space:]]*(@\[|((local|scoped|private|protected|unsafe|partial)[[:space:]]+)*(notation|infix|infixl|infixr|prefix|postfix|macro|macro_rules|syntax|elab|elab_rules|instance|attribute|axiom|opaque|export|initialize|declare_syntax_cat|binder_predicate|unif_hint|deriving|abbrev|alias)([[:space:]]|$))' \
      "$HERE/BEEP/$d/Proof.lean"; then
    echo "BEEP/$d/Proof.lean must contain definitions and theorems only" >&2
    exit 1
  fi
done
# Start from an empty scratch folder, so that nothing compiled earlier is used.
rm -rf "$OUT"
mkdir -p "$OUT/BEEP/Scalar" "$OUT/BEEP/IOR" "$OUT/BEEP/Affine"
cd "$LAKE_DIR"
# `lean` with the options of lakefile.toml and with the compiled modules of $OUT on its search path, in front of
# those of Mathlib (and of those that `lake build` may have left in the folder .lake of this project).
lean_with_beep() {
  lake env sh -c 'out="$1"; shift; LEAN_PATH="$out:$LEAN_PATH" exec lean -DautoImplicit=false -DrelaxedAutoImplicit=false "$@"' sh "$OUT" "$@"
}
echo "== Mathlib can be imported from $LAKE_DIR"
echo "import Mathlib" > "$OUT/ImportMathlib.lean"
if ! lean_with_beep "$OUT/ImportMathlib.lean"; then
  echo "Mathlib is not compiled in $LAKE_DIR: run 'lake exe cache get' there, or set BEEP_LAKE_DIR" >&2
  exit 1
fi
# `-R` gives the folder from which the module name of a file is computed (BEEP.Scalar.Defs, ...), and `-o` writes
# the compiled module, which the later steps import.
for m in Scalar/Defs Scalar/Proof Scalar/Theorem IOR/Defs IOR/Proof IOR/Theorem \
    Affine/Defs Affine/Proof Affine/Theorem; do
  echo "== type-checking BEEP/$m.lean"
  lean_with_beep -R "$HERE" -o "$OUT/BEEP/$m.olean" "$HERE/BEEP/$m.lean"
done
# Runs a file of examples that ends with `#print axioms` commands, shows its output, and stops if a line of the
# output is not "... depends on axioms: [propext, Classical.choice, Quot.sound]".
run_examples() {
  lean_with_beep "$1" > "$1.out" 2>&1 || { cat "$1.out"; exit 1; }
  cat "$1.out"
  if grep -v -F -e "depends on axioms: [propext, Classical.choice, Quot.sound]" "$1.out" | grep -q .; then
    echo "unexpected output above: an error, a warning, or an axiom other than the three standard ones" >&2
    exit 1
  fi
}
echo "== examples and axioms of BEEP/Affine (file $OUT/ExamplesAffine.lean)"
{
  cat <<'EOF'
import BEEP.Affine.Theorem

namespace BEEP.Affine
open Finset Polynomial Classical

-- `ZMod 5` is a field, since 5 is prime.
instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

-- A setup over `F = ZMod 5`, with the points `0, 1, 2, 3`, the code dimension `ℓ = 1` and the
-- weights `(1, α)` of CWYZ26 (`a₁ = 1`, `d₁ = 0`, `a₂ = 0`, `d₂ = 1`).
def setupOneAlpha : Setup (ZMod 5) (Fin 4) where
  x := fun i => ((i : ℕ) : ZMod 5)
  x_inj := by decide
  ℓ := 1
  a₁ := 1
  d₁ := 0
  a₂ := 0
  d₂ := 1
  det_ne := by decide

-- The weights `(1 - α, α)` of Section 4 (`a₁ = 1`, `d₁ = -1`, `a₂ = 0`, `d₂ = 1`).
def setupBEEP : Setup (ZMod 5) (Fin 4) where
  x := fun i => ((i : ℕ) : ZMod 5)
  x_inj := by decide
  ℓ := 1
  a₁ := 1
  d₁ := -1
  a₂ := 0
  d₂ := 1
  det_ne := by decide

-- The list decodability of Theorem 5.3 always holds with the trivial list size, the number of
-- codewords of `C⁺` (`card_filter_le`: a filter has at most as many elements as the set it
-- filters).
theorem listDecodable_trivial {F ι : Type*} [Field F] [Fintype F] [Fintype ι] (R : Setup F ι)
    (δ : ℝ) : R.ListDecodable δ (R.rsWords (R.ℓ + 1)).card :=
  fun _ => card_filter_le _ _

-- Theorem 5.3 applies to both setups with every hypothesis proved: `m = 3` samples, `δ = 1/4` (so
-- `δ n = 1` and `N = max(5, 3 · 2/2) = 5`), `ℓ + 1 = 2 ≤ 4 = n`, the trivial list size, and
-- `t = 6 ≥ N + 1`.
example (u₁ u₂ : Fin 4 → ZMod 5) :=
  setupOneAlpha.affine_main u₁ u₂ (m := 3) (δ := 1 / 4) (by norm_num) _ 6
    (by simp [setupOneAlpha]) (listDecodable_trivial setupOneAlpha _)
    (by norm_num [boundN, max_def])
example (u₁ u₂ : Fin 4 → ZMod 5) :=
  setupBEEP.affine_main u₁ u₂ (m := 3) (δ := 1 / 4) (by norm_num) _ 6
    (by simp [setupBEEP]) (listDecodable_trivial setupBEEP _) (by norm_num [boundN, max_def])

-- The general case: any `δ ≥ 0`, an assumed list decodability, and any `t ≥ N + 1`.
example (u₁ u₂ : Fin 4 → ZMod 5) (δ : ℝ) (hδ : 0 ≤ δ) (L t : ℕ)
    (hL : setupOneAlpha.ListDecodable δ L)
    (ht : boundN (Fintype.card (ZMod 5)) (Fintype.card (Fin 4)) δ + 1 ≤ t) :=
  setupOneAlpha.affine_main u₁ u₂ (m := 3) hδ L t (by simp [setupOneAlpha]) hL ht

-- The error of the fold challenge, for any `z` and `b = (b₁, b₂)`.
example (u₁ u₂ : Fin 4 → ZMod 5) (z : Fin 3 → ZMod 5) (b : (Fin 3 → ZMod 5) × (Fin 3 → ZMod 5))
    (t : ℕ) (hz : setupBEEP.maxDeepBad u₁ u₂ (1 / 4) z < t) :=
  setupBEEP.fold_challenge_le u₁ u₂ (1 / 4) z b t hz

end BEEP.Affine
EOF
  for t in Setup.affine_main Setup.deepMCABad_iff Setup.le_maxDeepBad_iff Setup.fold_challenge_le \
      Setup.affine_line_pairs Setup.affine_line Setup.affine_main_gen_nat Setup.affine_main_gen \
      Setup.affine_main_count Setup.affine_main_int Setup.isPretender_iff Setup.maxDeepBad_eq \
      "Setup.listDecodable'_of_listDecodable" Setup.card_close_rsWords defect_eq_zero_of_onLine \
      pair_count_arith listDecodable_trivial; do
    echo "#print axioms BEEP.Affine.$t"
  done
} > "$OUT/ExamplesAffine.lean"
run_examples "$OUT/ExamplesAffine.lean"
echo "== examples and axioms of BEEP/Scalar (file $OUT/ExamplesScalar.lean)"
{
  cat <<'EOF'
import BEEP.Scalar.Theorem

namespace BEEP.Scalar
open Finset Polynomial Classical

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

-- Two messages whose codewords agree at two distinct positions are equal (the code has minimum
-- distance 3).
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

-- The encoding map is injective: the entries at the points 0 and 1 determine the message.
theorem encRS_injective : Function.Injective encRS := fun v w h =>
  encRS_eq_of_agree (i := 0) (j := 1) (by decide) (congrFun h 0) (congrFun h 1)

-- The univariate zero evader with one sample (Definition 2.4 with `m = 1`): `Z = ZMod 5` and
-- `φ_z(w₀, w₁) = w₀ + w₁ z`.
def evUni (z : ZMod 5) : (Fin 2 → ZMod 5) →ₗ[ZMod 5] (Fin 1 → ZMod 5) where
  toFun w := fun _ => w 0 + w 1 * z
  map_add' := by intro v w; funext _; simp only [Pi.add_apply]; ring
  map_smul' := by
    intro a w; funext _; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

-- A nonzero `(w₀, w₁)` has `w₀ + w₁ z = 0` for at most one `z` (Lemma 2.5 with `e = 2`, `m = 1`).
theorem evUni_eq_of_zero (v : Fin 2 → ZMod 5) (hv : v ≠ 0) {z z' : ZMod 5}
    (hz : evUni z v = 0) (hz' : evUni z' v = 0) : z = z' := by
  have e := congrFun hz 0
  have e' := congrFun hz' 0
  simp only [evUni, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at e e'
  by_contra hne
  apply hv
  have h1 : v 1 * (z - z') = 0 := by linear_combination e - e'
  have hv1 : v 1 = 0 := (mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hne)
  have hv0 : v 0 = 0 := by rw [hv1] at e; simpa using e
  funext j
  fin_cases j
  · exact hv0
  · exact hv1

-- A setup over `F = ZMod 5` with this code, this evader and the given weights. The symbols of the
-- code are in `F` itself, a message is indexed by `Fin 2` (so `ℓ = 2`), the positions are
-- `Fin 4`, and the set of DEEP sampling points is `ZMod 5`.
def setupRS (a₁ d₁ a₂ d₂ : ZMod 5) (h : a₁ * d₂ ≠ a₂ * d₁) :
    Setup (ZMod 5) (ZMod 5) (Fin 2) (Fin 4) (ZMod 5) where
  m := 1
  enc := encRS
  enc_inj := encRS_injective
  a₁ := a₁
  d₁ := d₁
  a₂ := a₂
  d₂ := d₂
  det_ne := h
  φ := evUni

-- The weights `(1, α)` (`a₁ = 1`, `d₁ = 0`, `a₂ = 0`, `d₂ = 1`).
def setupOneAlpha : Setup (ZMod 5) (ZMod 5) (Fin 2) (Fin 4) (ZMod 5) :=
  setupRS 1 0 0 1 (by decide)

-- The weights `(1 - α, α)` of Section 4 (`a₁ = 1`, `d₁ = -1`, `a₂ = 0`, `d₂ = 1`).
def setupBEEP : Setup (ZMod 5) (ZMod 5) (Fin 2) (Fin 4) (ZMod 5) :=
  setupRS 1 (-1) 0 1 (by decide)

-- `1/5` is an error bound of the evader of these setups.
theorem setupRS_errorBound (a₁ d₁ a₂ d₂ : ZMod 5) (h : a₁ * d₂ ≠ a₂ * d₁) :
    (setupRS a₁ d₁ a₂ d₂ h).IsErrorBound (1 / 5) := by
  refine ⟨by norm_num, fun v hv => ?_⟩
  -- `|Z| = 5`, and the goal becomes `#{z | φ_z(v) = 0} / 5 ≤ 1 / 5`.
  have hZ : (Fintype.card (ZMod 5) : ℝ) = 5 := by simp [ZMod.card]
  rw [hZ]
  -- Divide both sides by `5` (`gcongr`) and go back to `ℕ` (`norm_cast`). A set has at most one
  -- element when any two of its elements are equal (`card_le_one`).
  gcongr
  norm_cast
  rw [card_le_one]
  intro z hz z' hz'
  rw [mem_filter] at hz hz'
  exact evUni_eq_of_zero v hv hz.2 hz'.2

-- The list decodability of Theorem 3.4 always holds with the trivial list size, the number of
-- messages (`card_le_univ`: a set has at most as many elements as its type).
theorem listDecodable_trivial {F A κ ι Z : Type*} [Field F] [Fintype F] [AddCommGroup A]
    [Module F A] [Fintype κ] [Fintype ι] (R : Setup F A κ ι Z) (δ : ℝ) :
    R.ListDecodable δ (Fintype.card (κ → F)) :=
  fun _ => card_le_univ _

-- The same for `C^{≡2}`, with the number of pairs of messages.
theorem listDecodable₂_trivial {F A κ ι Z : Type*} [Field F] [Fintype F] [AddCommGroup A]
    [Module F A] [Fintype κ] [Fintype ι] (R : Setup F A κ ι Z) (δ : ℝ) :
    R.ListDecodable₂ δ (Fintype.card ((κ → F) × (κ → F))) :=
  fun _ _ => card_le_univ _

-- `1` is always an MCA error, with respect to any set `D` of pairs of codewords: there are at
-- most `|F|` MCA-bad elements.
theorem mcaError_trivial {F A κ ι Z : Type*} [Field F] [Fintype F] [AddCommGroup A]
    [Module F A] [Fintype κ] [Fintype ι] (R : Setup F A κ ι Z)
    (D : Set ((κ → F) × (κ → F))) (δ : ℝ) (s : ℕ) : R.MCAError D δ s 1 := by
  intro w₁ w₂
  rw [one_mul]
  exact_mod_cast card_le_univ _

-- Theorem 3.4, first part, applies to both setups with every hypothesis proved: `δ = 1/4` (so
-- `δ n = 1`), no agreement loss (so `N = max(2, 1 + 1) = 2`), the trivial list size, the error
-- bound `1/5`, and `t = 3 ≥ N + 1`.
example (u₁ u₂ : Fin 4 → ZMod 5) :=
  setupOneAlpha.main_thm u₁ u₂ (δ := 1 / 4) (ε := 1 / 5) (by norm_num) 0 _ 3
    (listDecodable_trivial setupOneAlpha _) (setupRS_errorBound _ _ _ _ _) (by norm_num [boundN])
example (u₁ u₂ : Fin 4 → ZMod 5) :=
  setupBEEP.main_thm u₁ u₂ (δ := 1 / 4) (ε := 1 / 5) (by norm_num) 0 _ 3
    (listDecodable_trivial setupBEEP _) (setupRS_errorBound _ _ _ _ _) (by norm_num [boundN])

-- The same for the threshold `t = 7/2`, which is not an integer.
example (u₁ u₂ : Fin 4 → ZMod 5) :=
  setupBEEP.main_thm u₁ u₂ (δ := 1 / 4) (ε := 1 / 5) (by norm_num) 0 _ (7 / 2)
    (listDecodable_trivial setupBEEP _) (setupRS_errorBound _ _ _ _ _) (by norm_num [boundN])

-- With an agreement loss: `δ = 1/2` (so `δ n = 2`) and `s = 1`, for which
-- `N = max(2, 1 + 2/2) = 2` and `t = 3` is allowed, while without agreement loss `N` would be `3`.
example (u₁ u₂ : Fin 4 → ZMod 5) :=
  setupBEEP.main_thm u₁ u₂ (δ := 1 / 2) (ε := 1 / 5) (by norm_num) 1 _ 3
    (listDecodable_trivial setupBEEP _) (setupRS_errorBound _ _ _ _ _) (by norm_num [boundN])

-- The hypotheses of the second part of the theorem. The code has minimum distance 3: two distinct
-- codewords agree on at most one of the four positions.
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

-- So its relative minimum distance is `Δ(C) = 3/4`, and `x < Δ(C)` holds for every `x < 3/4`:
-- the relative distance of two distinct codewords is the number of positions where they differ,
-- which is at least `3`, divided by `n = 4`.
theorem setupBEEP_ltMinDist {x : ℝ} (hx : x < 3 / 4) : setupBEEP.LtMinDist x := by
  intro c c' hne
  have h3 : (3 : ℝ) ≤ ((univ.filter fun i : Fin 4 => ¬ encRS c i = encRS c' i).card : ℝ) := by
    exact_mod_cast card_differ_ge c c' hne
  have h4 : relDist (setupBEEP.enc c) (setupBEEP.enc c') =
      ((univ.filter fun i : Fin 4 => ¬ encRS c i = encRS c' i).card : ℝ) / 4 := by
    -- Unfold the definition; `n = 4`; `norm_num` cancels the division by `4` on both sides. The
    -- two sets that remain are the same: the encoding map of the setup is `encRS` by definition,
    -- and it does not matter how `encRS c i = encRS c' i` is decided (`relDist`, stated for every
    -- alphabet, uses classical logic, and here it is the equality test of `ZMod 5`).
    unfold relDist
    rw [Fintype.card_fin]
    norm_num
    congr 2
  rw [h4]
  linarith

-- The second part of the theorem, with every hypothesis proved: `δ = 1/4`, no agreement loss
-- (`δ + s/n = 1/4 < 3/4`), the trivial MCA error `1`, the trivial list sizes, and `t = 3`.
example (u₁ u₂ : Fin 4 → ZMod 5) :=
  setupBEEP.main_thm_mca u₁ u₂ (δ := 1 / 4) (ε := 1 / 5) (εM := 1) (by norm_num) 0 _ _ 3
    (listDecodable_trivial setupBEEP _) (mcaError_trivial _ _ _ _)
    (setupBEEP_ltMinDist (by norm_num)) (listDecodable₂_trivial setupBEEP _)
    (setupRS_errorBound _ _ _ _ _) (by norm_num [boundN])

-- The same with the agreement loss `s = 1`, for which `δ + s/n = 1/2 < 3/4` and
-- `N = max(2, 1 + 1/2) = 2`, and with the threshold `t = 7/2`.
example (u₁ u₂ : Fin 4 → ZMod 5) :=
  setupBEEP.main_thm_mca u₁ u₂ (δ := 1 / 4) (ε := 1 / 5) (εM := 1) (by norm_num) 1 _ _ (7 / 2)
    (listDecodable_trivial setupBEEP _) (mcaError_trivial _ _ _ _)
    (setupBEEP_ltMinDist (by norm_num)) (listDecodable₂_trivial setupBEEP _)
    (setupRS_errorBound _ _ _ _ _) (by norm_num [boundN])

-- Lemma 3.7, for the set `D` of all the pairs of codewords, and Lemma 3.8, for any constraint.
example (u₁ u₂ : Fin 4 → ZMod 5) (c₁ c₂ : Fin 2 → ZMod 5) :=
  setupBEEP.card_pretenders_on_line_le u₁ u₂ (δ := 1 / 4) (by norm_num) 0 setupBEEP.allPairs
    c₁ c₂ (Set.mem_univ _)
example (u₁ u₂ : Fin 4 → ZMod 5) (ctt : setupBEEP.Constraint) (c₁ c₂ : Fin 2 → ZMod 5) :=
  setupBEEP.card_consistentPretenders_on_line_le u₁ u₂ (δ := 1 / 4) (by norm_num) 0 ctt c₁ c₂

-- Lemma 3.12, with its two hypotheses proved, for any constraint.
example (u₁ u₂ : Fin 4 → ZMod 5) (ctt : setupBEEP.Constraint) :=
  setupBEEP.card_deepBad_not_mcaBad_le u₁ u₂ (δ := 1 / 4) (by norm_num) 0 _
    (setupBEEP_ltMinDist (by norm_num)) (listDecodable₂_trivial setupBEEP _) ctt

-- Theorem 1.2, for `δ = 1/4`, for which `⌊δ n⌋ = 1` and the bound follows from the proof of
-- Theorem 3.4, ...
example (u₁ u₂ : Fin 4 → ZMod 5) :=
  setupOneAlpha.main_thm_informal u₁ u₂ (δ := 1 / 4) (ε := 1 / 5) (by norm_num) _
    (listDecodable_trivial setupOneAlpha _) (setupRS_errorBound _ _ _ _ _)
example (u₁ u₂ : Fin 4 → ZMod 5) :=
  setupOneAlpha.main_thm_informal_mca u₁ u₂ (δ := 1 / 4) (ε := 1 / 5) (εM := 1) (by norm_num) _
    (listDecodable_trivial setupOneAlpha _) (mcaError_trivial _ _ _ _)
    (setupRS_errorBound _ _ _ _ _)

-- ... and for `δ = 1/8`, for which `⌊δ n⌋ = 0`: the case that does not follow from Theorem 3.4.
example (u₁ u₂ : Fin 4 → ZMod 5) :=
  setupOneAlpha.main_thm_informal u₁ u₂ (δ := 1 / 8) (ε := 1 / 5) (by norm_num) _
    (listDecodable_trivial setupOneAlpha _) (setupRS_errorBound _ _ _ _ _)
example (u₁ u₂ : Fin 4 → ZMod 5) :=
  setupOneAlpha.main_thm_informal_mca u₁ u₂ (δ := 1 / 8) (ε := 1 / 5) (εM := 1) (by norm_num) _
    (listDecodable_trivial setupOneAlpha _) (mcaError_trivial _ _ _ _)
    (setupRS_errorBound _ _ _ _ _)

-- The definitions are not vacuous. Take the weights `(1, α)`, the words `u₁ = (0, 0, 1, 0)` and
-- `u₂ = (0, 0, -1, 0)`, `δ = 1/4` (agreement sets with at least `3` elements) and no agreement
-- loss. The fold at `α = 1` is `u₁ + u₂ = 0`, a codeword, while `u₁` agrees with no codeword on
-- `S = {0, 1, 2}` (its entries `0, 0, 1` there are not those of a polynomial of degree at most
-- one). So the zero codeword is a `1`-pretender with respect to `C^{≡2}`.
def w₁ : Fin 4 → ZMod 5 := ![0, 0, 1, 0]
def w₂ : Fin 4 → ZMod 5 := ![0, 0, -1, 0]

theorem zero_isPretender :
    setupOneAlpha.IsPretender w₁ w₂ setupOneAlpha.allPairs (1 / 4) 0 1 0 := by
  refine ⟨{0, 1, 2}, ?_, ?_, ?_⟩
  · -- `(1 - 1/4) · 4 = 3 ≤ |S|`.
    have hS : ({0, 1, 2} : Finset (Fin 4)).card = 3 := by decide
    rw [hS, Fintype.card_fin]
    norm_num
  · intro i hi
    rw [map_zero, Pi.zero_apply]
    fin_cases i <;>
      simp [setupOneAlpha, setupRS, Setup.fold, Setup.θ₁, Setup.θ₂, w₁, w₂] at hi ⊢
  · -- Without agreement loss, a subset `S'` of `S` with `|S| ≤ |S'| + 0` is `S` itself.
    -- (The type ascriptions say that the messages `c₁, c₂` are vectors of `F^2`.)
    rintro ⟨S', hsub, hcard, (c₁ : Fin 2 → ZMod 5), (c₂ : Fin 2 → ZMod 5), -, h⟩
    have hS' : S' = {0, 1, 2} := eq_of_subset_of_card_le hsub (by simpa using hcard)
    rw [hS'] at h
    have h0 := (h 0 (by decide)).1
    have h1 := (h 1 (by decide)).1
    have h2 := (h 2 (by decide)).1
    change w₁ 0 = encRS c₁ 0 at h0
    change w₁ 1 = encRS c₁ 1 at h1
    change w₁ 2 = encRS c₁ 2 at h2
    rw [encRS_apply] at h0 h1 h2
    simp [w₁] at h0 h1 h2
    -- Now `h0 : 0 = c₁ 0`, `h1 : 0 = c₁ 0 + c₁ 1` and `h2 : 1 = c₁ 0 + c₁ 1 * 2`, so `1 = 0`.
    have h10 : (1 : ZMod 5) = 0 := by linear_combination h2 - 2 * h1 + h0
    exact absurd h10 (by decide)

-- Hence `α = 1` is one of the folding challenges of Theorem 1.2 for every `z` and `b₁ = b₂ = 0`:
-- it is MCA-bad with respect to `C^{≡2}`, and `φ_z(0) = 0 = θ₁(1) · 0 + θ₂(1) · 0`.
theorem one_mem_pretChallenges (z : ZMod 5) :
    (1 : ZMod 5) ∈ setupOneAlpha.pretChallenges w₁ w₂ (1 / 4) 0 z 0 0 := by
  simp only [Setup.pretChallenges, mem_filter, mem_univ, true_and]
  refine ⟨⟨0, zero_isPretender⟩, 0, zero_isPretender, ?_⟩
  simp [Setup.fold]

-- So it is a DEEP-MCA-bad challenge with respect to the constraint `(z, 0, 0, 0, 0, 0)`
-- (`pretChallenges_subset`), and `|A_z| ≥ 1` for every `z` (`le_maxDeepBad_iff`).
theorem one_mem_deepBadChallenges (z : ZMod 5) :
    (1 : ZMod 5) ∈
      setupOneAlpha.deepBadChallenges w₁ w₂ (1 / 4) 0 (setupOneAlpha.constraintZero z 0 0) :=
  setupOneAlpha.pretChallenges_subset w₁ w₂ (1 / 4) 0 z 0 0 (one_mem_pretChallenges z)

example (z : ZMod 5) : 1 ≤ setupOneAlpha.maxDeepBad w₁ w₂ (1 / 4) 0 z :=
  (setupOneAlpha.le_maxDeepBad_iff w₁ w₂ (1 / 4) 0 z 1).mpr
    ⟨setupOneAlpha.constraintZero z 0 0, rfl, card_pos.mpr ⟨1, one_mem_deepBadChallenges z⟩⟩

end BEEP.Scalar
EOF
  for t in Setup.main_thm Setup.main_thm_mca Setup.line_eq_fold Setup.card_pretenders_on_line_le \
      Setup.card_consistentPretenders_on_line_le Setup.card_deepBad_not_mcaBad_le \
      Setup.main_thm_informal Setup.main_thm_informal_mca Setup.pretChallenges_subset \
      Setup.eval_pairPoly Setup.pairPoly_natDegree_le Setup.consistent_fold_of_mem \
      Setup.deepMCABad_iff Setup.le_maxDeepBad_iff Setup.isPretender_of_subset \
      Setup.mcaBad_of_subset Setup.mcaBad_zero_of_mcaBad Setup.mcaError_of_zero \
      Setup.fold_challenge_le Setup.few_pretenders_on_line Setup.card_collinear_le \
      defect_eq_zero_iff Setup.evader_defect_eq_zero Setup.third_moment_bound Setup.count_gen \
      Setup.card_bad_not_mcaBad_le Setup.main_thm_int Setup.main_thm_mca_int \
      Setup.mcaBad_eq_of_card_le setupRS_errorBound listDecodable_trivial listDecodable₂_trivial \
      mcaError_trivial card_differ_ge setupBEEP_ltMinDist zero_isPretender one_mem_pretChallenges \
      one_mem_deepBadChallenges; do
    echo "#print axioms BEEP.Scalar.$t"
  done
} > "$OUT/ExamplesScalar.lean"
run_examples "$OUT/ExamplesScalar.lean"
echo "== examples and axioms of BEEP/IOR (file $OUT/ExamplesIOR.lean)"
{
  cat <<'EOF'
import BEEP.IOR.Theorem

namespace BEEP.IOR
open Finset Polynomial Classical

-- `ZMod 5` is a field, since 5 is prime.
instance fact_prime_five : Fact (Nat.Prime 5) := ⟨by norm_num⟩

-- The Reed-Solomon code of dimension 2 on the points 0, 1, 2, 3 of `ZMod 5`, as in the examples
-- of BEEP/Scalar: the message `(w₀, w₁)` is encoded as the word with entries `w₀ + w₁ · i`.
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

-- Completeness, for this setup.
example : setupFold.beep.Complete setupFold.relIn (rel (setupFold.code setupFold.r)) :=
  setupFold.beep_complete (le_refl 1)

-- The first part of Theorem 4.6, with every hypothesis proved.
theorem setupFold_rbr :
    setupFold.beep.RBRKnowledgeSound setupFold.StateWit
      (setupFold.relInRelaxed (setupFold.δAt (1 / 4) 0 0))
      (relRelaxed (setupFold.code setupFold.r) (1 / 4))
      (setupFold.errors (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5))
        (fun _ => 1) (fun _ => 1 / 5) (fun _ => 5)) (fun _ => 5) (fun _ => 1)) :=
  setupFold.beep_rbr (le_refl 1) (δ := 1 / 4) (by norm_num) 0 (fun _ => 1) (fun _ => 1 / 5)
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
  setupFold.beep_rbr_of_isExtractor (le_refl 1) (δ := 1 / 4) (by norm_num) 0 (fun _ => 1)
    (fun _ => 1 / 5) (fun _ => 5) (fun _ => 1) setupFold_hL setupFold_hε
    (fun j _ _ => setupFold_ht 5 (by norm_num) j) setupFold_hp

example : ∃ ext, setupFold.IsExtractor (1 / 4) 0 ext := setupFold.exists_isExtractor (1 / 4) 0

-- Definition 2.12 does not bound the extractor: `setupFold_rbr` in the form without an extractor.
example := (setupFold.beep.rbrKnowledgeSound_iff setupFold.StateWit _ _ _).mp setupFold_rbr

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
  setupFold.beep_rbr_mca (le_refl 1) (δ := 1 / 4) (by norm_num) 0 _ (fun _ => 1 / 5)
    (fun _ => 1) (fun _ => 3) (fun _ => 1) setupFold_ltMinDist_δAt
    (fun j _ => listDecodable_trivial (setupFold.code j) _)
    (fun j _ _ => mcaError_trivial _ _ _ _) setupFold_hε
    (fun j _ _ => setupFold_ht 3 (le_refl 3) j) setupFold_hp

-- The same for every extractor that solves the system of the paper's proof.
example :=
  setupFold.beep_rbr_mca_of_isExtractor (le_refl 1) (δ := 1 / 4) (by norm_num) 0 _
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
  setupFold2.beep_complete (by decide)

-- The first part, with `p_2 = 1/2`.
example :=
  setupFold2.beep_rbr (by decide) (δ := 1 / 8) (by norm_num) 1 _ (fun _ => 1) (fun _ => 3)
    (fun _ => 1 / 2) (fun j _ _ => listDecodable_trivial (setupFold2.code j) _)
    (fun j _ _ => errorBound_one _) setupFold2_ht (fun _ _ _ => by norm_num)

-- The second part: `δ_0 = 5/8 < 3/4 = Δ(C)`.
example :=
  setupFold2.beep_rbr_mca (by decide) (δ := 1 / 8) (by norm_num) 1 _ (fun _ => 1)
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
  setupFold.beepBatch_complete 3

-- and the first part of the theorem, with every hypothesis proved, for `t_1 = 5`.
theorem setupFold_rbrBatch :
    (setupFold.beepBatch 3).RBRKnowledgeSound setupFold.StateWitBatch
      (relJRelaxed (setupFold.code 0).enc 3 (setupFold.δAt (1 / 4) 0 0))
      (relRelaxed (setupFold.code setupFold.r) (1 / 4))
      (setupFold.errorsBatch 1 1 (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5))
        (fun _ => 1) epsFold (fun _ => 5)) (fun _ => 5) (fun _ => 1)) :=
  setupFold.beepBatch_rbr 3 (δ := 1 / 4) (by norm_num) 0 (fun _ => 1) epsFold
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
  setupFold.beepBatch_rbr_of_isExtractor 3 (δ := 1 / 4) (by norm_num) 0 (fun _ => 1) epsFold
    (fun _ => 5) (fun _ => 1) setupFold_hL01 setupFold_hε01
    (fun j _ _ => setupFold_ht 5 (by norm_num) j) setupFold_hp

example : ∃ ext, setupFold.IsExtractorBatch 3 (1 / 4) 0 ext :=
  setupFold.exists_isExtractorBatch 3 (1 / 4) 0

example : (setupFold.beepBatch 3).rounds = 3 := setupFold.beepBatch_rounds 3

-- The second part, with the trivial MCA error `1` and `t_1 = 3` (so `t_1 + 2 L_0 = 5`).
example :=
  setupFold.beepBatch_rbr_mca 3 (δ := 1 / 4) (by norm_num) 0 (fun _ => 1) epsFold
    (fun _ => 1) (fun _ => 3) (fun _ => 1) setupFold_ltMinDist_δAt setupFold_hL01
    (fun j _ _ => mcaError_trivial _ _ _ _) setupFold_hε01
    (fun j _ _ => setupFold_ht 3 (le_refl 3) j) setupFold_hp

example :=
  setupFold.beepBatch_rbr_mca_of_isExtractor 3 (δ := 1 / 4) (by norm_num) 0 (fun _ => 1)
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
  setupFold.beepSwitch_complete encHatFold 2 3

-- The first part of the theorem, with every hypothesis proved, for `δ̂ = 1/2` and `t_1 = 5`.
theorem setupFold_rbrSwitch :
    (setupFold.beepSwitch encHatFold 2 3).RBRKnowledgeSound setupFold.StateWitSwitch
      (relJRelaxed encHatFold 3 (1 / 2)) (relRelaxed (setupFold.code setupFold.r) (1 / 4))
      (setupFold.errorsSwitch 1 1 (1 / 2) 2
        (setupFold.epsDeep (1 / 4) 0 (fun _ => Fintype.card (ZMod 5)) (fun _ => 1) epsFold
          (fun _ => 5)) (fun _ => 5) (fun _ => 1)) :=
  setupFold.beepSwitch_rbr encHatFold 2 3 (δ := 1 / 4) (by norm_num) 0 (δh := 1 / 2)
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
-- system of the paper's proof; such an extractor exists; the number of rounds; and the form of
-- Definition 2.12 without an extractor.
example :=
  setupFold.beepSwitch_rbr_of_isExtractor encHatFold 2 3 (δ := 1 / 4) (by norm_num) 0
    (δh := 1 / 2) (by norm_num) (fun _ => 1) epsFold (fun _ => 5) (fun _ => 1) setupFold_hL01
    setupFold_hε01 (fun j _ _ => setupFold_ht 5 (by norm_num) j) setupFold_hp

example : ∃ ext, setupFold.IsExtractorSwitch encHatFold 2 3 (1 / 4) 0 ext :=
  setupFold.exists_isExtractorSwitch encHatFold 2 3 (1 / 4) 0

example : (setupFold.beepSwitch encHatFold 2 3).rounds = 4 :=
  setupFold.beepSwitch_rounds encHatFold 2 3

example :=
  ((setupFold.beepSwitch encHatFold 2 3).rbrKnowledgeSound_iff setupFold.StateWitSwitch _ _
    _).mp setupFold_rbrSwitch

-- The second part, with the trivial MCA error `1` and `t_1 = 3`.
example :=
  setupFold.beepSwitch_rbr_mca encHatFold 2 3 (δ := 1 / 4) (by norm_num) 0 (δh := 1 / 2)
    (by norm_num) (fun _ => 1) epsFold (fun _ => 1) (fun _ => 3) (fun _ => 1)
    setupFold_ltMinDist_δAt setupFold_hL01 (fun j _ _ => mcaError_trivial _ _ _ _)
    setupFold_hε01 (fun j _ _ => setupFold_ht 3 (le_refl 3) j) setupFold_hp

example :=
  setupFold.beepSwitch_rbr_mca_of_isExtractor encHatFold 2 3 (δ := 1 / 4) (by norm_num) 0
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
  setupFold2.beepBatch_rbr 2 (δ := 1 / 8) (by norm_num) 1 _ (fun _ => 1) (fun _ => 3)
    (fun _ => 1 / 2) (fun j _ => listDecodable_trivial (setupFold2.code j) _)
    (fun j _ => errorBound_one _) setupFold2_ht (fun _ _ _ => by norm_num)

example :=
  setupFold2.beepSwitch_rbr encHatFold2 5 0 (δ := 1 / 8) (by norm_num) 1 (δh := 1 / 3)
    (by norm_num) _ (fun _ => 1) (fun _ => 3) (fun _ => 1 / 2)
    (fun j _ => listDecodable_trivial (setupFold2.code j) _)
    (fun j _ => errorBound_one _) setupFold2_ht (fun _ _ _ => by norm_num)

example :=
  setupFold2.beepSwitch_rbr_mca encHatFold2 5 0 (δ := 1 / 8) (by norm_num) 1 (δh := 1 / 3)
    (by norm_num) _ (fun _ => 1) (fun _ => 1) (fun _ => 3) (fun _ => 1 / 2)
    (by rw [setupFold2_δAt0]; exact setupFold2_ltMinDist (by norm_num))
    (fun j _ => listDecodable_trivial (setupFold2.code j) _)
    (fun j _ _ => mcaError_trivial _ _ _ _) (fun j _ => errorBound_one _)
    setupFold2_ht (fun _ _ _ => by norm_num)

end BEEP.IOR
EOF
  for t in Setup.beepSwitch_complete Setup.beepSwitch_rbr Setup.beepSwitch_rbr_mca \
      Setup.beepSwitch_rounds Setup.beepSwitch_rbr_of_isExtractor \
      Setup.beepSwitch_rbr_mca_of_isExtractor Setup.exists_isExtractorSwitch \
      Setup.beepBatch_complete Setup.beepBatch_rbr Setup.beepBatch_rbr_mca Setup.beepBatch_rounds \
      Setup.beepBatch_rbr_of_isExtractor Setup.beepBatch_rbr_mca_of_isExtractor \
      Setup.exists_isExtractorBatch \
      Setup.beep_complete Setup.beep_rbr Setup.beep_rbr_mca Setup.beep_rounds \
      Setup.beep_rbr_of_isExtractor Setup.beep_rbr_mca_of_isExtractor Setup.exists_isExtractor \
      Setup.foldM_eq_of_caUpTo IOR.rbrKnowledgeSound_iff relJ_iff relJRelaxed_iff card_row \
      Setup.code_enc_apply \
      Setup.code_fold Setup.foldW_eq_fold Setup.rbr_core Setup.fold_round_le Setup.good_extr \
      Setup.isExtractor_extAt Setup.stateAt_full Setup.prob_Dev_le Setup.prob_Bad_zero_le \
      Setup.card_Bad_next_le Setup.honest_all caUpTo_of_not_deepMCABad relDist_le_of_caUpTo \
      Setup.rbrSwitch_core Setup.rbrBatch_core Setup.foldPin_round_le Setup.sample_round_le \
      Setup.query_round_le Setup.batch_round_le Setup.prob_Pin_le prob_pin_le prob_batch_le \
      prob_query_le Setup.goodPin_last_iff Setup.stateSwitch_full Setup.stateBatch_full \
      Setup.isExtractorSwitch_extAtSwitch Setup.isExtractorBatch_extAtBatch \
      Setup.honestSwitch_all Setup.honestBatch_all Setup.prob_EvE_le Setup.prob_EvE_mca_le \
      setupFold_errorBound setupFold_listDecodable setupFold_rbr setupFold_error0 setupFold_error1 \
      setupFold_rbr_of_isExtractor listDecodable_trivial mcaError_trivial card_differ_ge \
      setupFold_ltMinDist errorBound_one setupFold2_ht setupFold2_ltMinDist \
      setupFold_listDecodable_level setupFold_rbrBatch setupFold_errorBatch0 \
      setupFold_errorBatch1 setupFold_errorBatch2 setupFold_rbrSwitch setupFold_errorSwitch0 \
      setupFold_errorSwitch1 setupFold_errorSwitch2 setupFold_errorSwitch3; do
    echo "#print axioms BEEP.IOR.$t"
  done
} > "$OUT/ExamplesIOR.lean"
run_examples "$OUT/ExamplesIOR.lean"
echo "== the statements of Theorem.lean mention only Defs.lean and Mathlib, and their axioms (file $OUT/Statements.lean)"
cat > "$OUT/Statements.lean" <<'EOF'
import BEEP.Scalar.Theorem
import BEEP.IOR.Theorem
import BEEP.Affine.Theorem
open Lean

-- For every declaration of the module `thms`: it is a theorem, each constant in its statement is
-- declared by one of the modules `defs` or by a module outside `BEEP` (Mathlib, Lean), and it
-- depends on no axiom other than `propext`, `Classical.choice` and `Quot.sound`. It is an error
-- otherwise.
def checkStatements (defs : List Name) (thms : Name) : CoreM Unit := do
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
  let sorted := names.qsort fun a b => a.toString < b.toString
  IO.println s!"{thms}: the statements of its {names.size} theorems mention only {defs} and Mathlib, and the theorems depend on no axiom other than propext, Classical.choice and Quot.sound: {sorted.toList}"

#eval checkStatements [`BEEP.Scalar.Defs] `BEEP.Scalar.Theorem
#eval checkStatements [`BEEP.IOR.Defs, `BEEP.Scalar.Defs] `BEEP.IOR.Theorem
#eval checkStatements [`BEEP.Affine.Defs] `BEEP.Affine.Theorem
EOF
lean_with_beep "$OUT/Statements.lean"
echo "== done"
