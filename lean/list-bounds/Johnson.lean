import Parameters
import bound

open scoped BigOperators

-- With L words, the diagonal contributes Ln and the off-diagonal at most L(L−1)s.
private theorem johnsonAgreementProduct {ι F : Type*} [Fintype ι] [DecidableEq F]
    (T : Finset (ι → F)) (y : ι → F) (a s : ℕ)
    (ha : ∀ c ∈ T, a ≤ Code.agree c y)
    (hs : ∀ c ∈ T, ∀ c' ∈ T, c ≠ c' → Code.agree c c' ≤ s)
    (hsn : s ≤ Fintype.card ι) (hgap : Fintype.card ι * s ≤ a ^ 2) :
    T.card * (a ^ 2 - Fintype.card ι * s) ≤ Fintype.card ι * (Fintype.card ι - s) := by
  classical
  by_cases hT : T.Nonempty
  · let L : ℝ := T.card
    let n : ℝ := Fintype.card ι
    have hL : 0 < L := by
      dsimp [L]
      exact_mod_cast Finset.card_pos.mpr hT
    have hlower : L * a ≤ ∑ c ∈ T, (Code.agree c y : ℝ) := by
      simpa [L, nsmul_eq_mul] using
        (Finset.sum_le_sum fun c hc => (by exact_mod_cast ha c hc : (a : ℝ) ≤ Code.agree c y))
    have hrow (c : ι → F) (hc : c ∈ T) :
        (∑ c' ∈ T, (Code.agree c c' : ℝ)) ≤ n + (L - 1) * s := by
      rw [← Finset.sum_erase_add T (fun c' => (Code.agree c c' : ℝ)) hc, Code.agree_self]
      have hoff : (∑ c' ∈ T.erase c, (Code.agree c c' : ℝ)) ≤ ↑(T.erase c).card * s := by
        simpa [nsmul_eq_mul] using (Finset.sum_le_sum fun c' hc' =>
          (by exact_mod_cast hs c hc c' (Finset.mem_of_mem_erase hc')
                (Finset.ne_of_mem_erase hc').symm : (Code.agree c c' : ℝ) ≤ s))
      rw [Finset.card_erase_of_mem hc, Nat.cast_sub (Finset.card_pos.mpr hT), Nat.cast_one] at hoff
      linarith [hoff]
    have hupper : (∑ c ∈ T, ∑ c' ∈ T, (Code.agree c c' : ℝ)) ≤ L * (n + (L - 1) * s) := by
      simpa only [Finset.sum_const, nsmul_eq_mul, L] using Finset.sum_le_sum hrow
    have hcount : (L * a) ^ 2 ≤ n * (L * (n + (L - 1) * s)) :=
      (pow_le_pow_left₀ (by positivity : 0 ≤ L * a) hlower 2).trans
        ((Code.sq_sum_agree_le (T := T) (u := y)).trans
          (mul_le_mul_of_nonneg_left hupper (by positivity)))
    have hscaled : L * (L * ((a : ℝ) ^ 2 - n * s)) ≤ L * (n * (n - s)) := by
      nlinarith only [hcount]
    have hfinal := le_of_mul_le_mul_left hscaled hL
    exact_mod_cast (show (T.card : ℝ) * ↑(a ^ 2 - Fintype.card ι * s) ≤
        (Fintype.card ι : ℝ) * ↑(Fintype.card ι - s) by
      push_cast [Nat.cast_sub hgap, Nat.cast_sub hsn]
      exact hfinal)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hT]

private def blockLength : ℕ := 2 ^ 21
private def maxAgreement : ℕ := 2 ^ 20 - 1

-- (n−r)² − n(k−1) = nd − 2nr + r², avoiding intermediate truncated subtraction.
private def johnsonDenominator (r : ℕ) : ℕ :=
  (blockLength - r) ^ 2 - blockLength * maxAgreement

private theorem ghashRSJohnsonSound (r : ℕ) (h : 0 < johnsonDenominator r) :
    ghashRSListDecodable r
      (blockLength * (blockLength - maxAgreement) / johnsonDenominator r) := by
  letI : Fintype ↥domainSpace := Fintype.ofFinite _
  classical
  have hn : Fintype.card ↥domainSpace = blockLength :=
    (Nat.card_eq_fintype_card (α := ↥domainSpace)).symm.trans ghashRSLength
  intro y
  let S := Code.closeCodewords (ghashRSCode : Set (↥domainSpace → GhashField)) y r
  let hS : S.Finite := Set.toFinite S
  let T := hS.toFinset
  change S.encard ≤ _
  rw [hS.encard_eq_coe_toFinset_card]
  apply ENat.coe_le_coe.mpr
  apply (Nat.le_div_iff_mul_le h).mpr
  have hmem (c : ↥domainSpace → GhashField) (hc : c ∈ T) :
      c ∈ ghashRSCode ∧ c ∈ Code.hammingBall y r := hS.mem_toFinset.mp hc
  have ha (c : ↥domainSpace → GhashField) (hc : c ∈ T) :
      blockLength - r ≤ Code.agree c y := by
    have hdist := (Code.mem_hammingBall_iff y c r).mp (hmem c hc).2
    have hagree := Code.agree_add_hammingDist (u := c) (v := y)
    rw [hammingDist_comm c y, hn] at hagree
    omega
  have hs (c : ↥domainSpace → GhashField) (hc : c ∈ T)
      (c' : ↥domainSpace → GhashField) (hc' : c' ∈ T) (hne : c ≠ c') :
      Code.agree c c' ≤ maxAgreement := by
    have hlt := ReedSolomon.agree_lt_of_mem_code (hmem c hc).1 (hmem c' hc').1 hne
    exact Nat.le_sub_one_of_lt hlt
  have hsn : maxAgreement ≤ Fintype.card ↥domainSpace := by rw [hn]; decide
  have hgap : Fintype.card ↥domainSpace * maxAgreement ≤ (blockLength - r) ^ 2 := by
    rw [hn]
    exact (Nat.le_of_lt (Nat.sub_pos_iff_lt.mp h))
  simpa only [hn, johnsonDenominator] using
    johnsonAgreementProduct T y (blockLength - r) maxAgreement ha hs hsn hgap

-- Outside the strict Johnson radius, use the global code-size bound q^k.
def ghashRSJohnsonBound : GhashRSBound where
  bound r :=
    if 0 < johnsonDenominator r.val then
      blockLength * (blockLength - maxAgreement) / johnsonDenominator r.val
    else ghashRSTrivialBound.bound r
  sound r := by
    split
    · exact ghashRSJohnsonSound r.val (by assumption)
    · exact ghashRSTrivialBound.sound r
