import definition

theorem ghashRSLength : Nat.card ↥domainSpace = 2 ^ 21 := by
  let pb := AdjoinRoot.powerBasis' BF128Ghash.ghashPoly_monic
  have hdim : 21 ≤ pb.dim := by
    rw [show pb.dim = 128 from
      (AdjoinRoot.powerBasis'_dim _).trans BF128Ghash.ghashPoly_natDegree]
    decide
  let e := Fin.castLEEmb hdim
  have heq : (fun j : Fin 21 => BF128Ghash.root ^ j.val) = pb.basis ∘ e := by
    funext j
    have hgen : pb.gen = BF128Ghash.root := rfl
    have hval : (e j).val = j.val := Fin.val_castLE hdim j
    rw [Function.comp_apply, pb.basis_eq_pow, hgen, hval]
  have h := pb.basis.linearIndependent.comp e e.injective
  rw [← heq] at h
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2)]
  change Nat.card (ZMod 2) ^ Module.finrank (ZMod 2) domainSpace = 2 ^ 21
  rw [domainSpace, finrank_span_eq_card h]
  simp [Nat.card_eq_fintype_card]
