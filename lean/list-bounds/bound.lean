import definition

-- A decoding list is a subset of a code with at most q^k codewords.
def ghashRSTrivialBound : GhashRSBound where
  bound := fun _ => (2 ^ 128) ^ (2 ^ 20)
  sound := by
    intro r
    letI : Fintype ↥domainSpace := Fintype.ofFinite _
    have hdim : Module.finrank GhashField ghashRSCode ≤ 2 ^ 20 := by
      change LinearCode.dim ghashRSCode ≤ 2 ^ 20
      rw [ghashRSCode, ReedSolomon.dim_eq_min_deg_card]
      exact min_le_left _ _
    have hcard : Nat.card ↥ghashRSCode ≤ (2 ^ 128) ^ (2 ^ 20) := by
      rw [Module.natCard_eq_pow_finrank (K := GhashField), Nat.card_eq_fintype_card,
        BF128Ghash.BF128Ghash_card]
      exact Nat.pow_le_pow_right (by decide) hdim
    intro y
    let C : Set (↥domainSpace → GhashField) := ghashRSCode
    calc
      (Code.closeCodewords C y r.val).encard ≤ C.encard :=
        Set.encard_mono fun _ hc => hc.1
      _ = (Nat.card ↥ghashRSCode : ENat) := (Set.toFinite C).cast_ncard_eq.symm
      _ ≤ ((2 ^ 128) ^ (2 ^ 20) : ℕ) := by exact_mod_cast hcard
