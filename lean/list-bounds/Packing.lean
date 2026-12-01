import Parameters

open scoped BigOperators

section

local notation "n" => (2 ^ 21 : ℕ)
local notation "k" => (2 ^ 20 : ℕ)
local notation "q" => (2 ^ 128 : ℕ)
local notation "Coord" => (Subtype fun x : GhashField => x ∈ domainSpace)

noncomputable local instance : Fintype Coord := Fintype.ofFinite _

private theorem card_coord : Fintype.card Coord = n := by
  rw [← Nat.card_eq_fintype_card, ghashRSLength]

private theorem k_le_n : k ≤ n := by decide

private abbrev close (y : Coord → GhashField) (r : ℕ) : Set (Coord → GhashField) :=
  Code.closeCodewords (ghashRSCode : Set (Coord → GhashField)) y r

private noncomputable def agreements (c d : Coord → GhashField) : Finset Coord := by
  classical
  exact Finset.univ.filter (fun i => c i = d i)

private theorem mem_agreements {c d : Coord → GhashField} {i : Coord} :
    i ∈ agreements c d ↔ c i = d i := by
  classical
  simp [agreements]

private theorem enough_agreements {y c : Coord → GhashField} {r : ℕ}
    (hc : c ∈ close y r) : n - r ≤ (agreements c y).card := by
  classical
  have hd : hammingDist y c ≤ r := (Code.mem_hammingBall_iff y c r).mp hc.2
  rw [hammingDist_comm] at hd
  have h := Code.agree_add_hammingDist (u := c) (v := y)
  change (agreements c y).card + hammingDist c y = Fintype.card Coord at h
  rw [card_coord] at h
  omega

-- Any k coordinates form an information set: distinct RS words agree in fewer than k places.
private theorem eq_of_agree_on {c d : Coord → GhashField} (hc : c ∈ ghashRSCode)
    (hd : d ∈ ghashRSCode) {T : Finset Coord} (hT : T.card = k)
    (h : ∀ i ∈ T, c i = d i) : c = d := by
  classical
  by_contra hne
  have hlt := ReedSolomon.agree_lt_of_mem_code hc hd hne
  change (agreements c d).card < k at hlt
  have hle := Finset.card_le_card (show T ⊆ agreements c d from
    fun i hi => mem_agreements.mpr (h i hi))
  exact (not_lt_of_ge (hT ▸ hle)) hlt

private theorem encard_eq_card {S : Set (Coord → GhashField)} [Fintype S] :
    S.encard = (Fintype.card S : ENat) := by
  rw [← Nat.card_eq_fintype_card]
  exact (Set.toFinite S).cast_ncard_eq.symm

private theorem fallback_sound (r : ℕ) : ghashRSListDecodable r (q ^ k) := by
  intro y
  have hdim : Module.finrank GhashField ghashRSCode ≤ k := by
    change LinearCode.dim ghashRSCode ≤ k
    rw [ghashRSCode, ReedSolomon.dim_eq_min_deg_card]
    exact min_le_left _ _
  have hcard : Nat.card ↥ghashRSCode ≤ q ^ k := by
    rw [Module.natCard_eq_pow_finrank (K := GhashField), Nat.card_eq_fintype_card,
      BF128Ghash.BF128Ghash_card]
    exact Nat.pow_le_pow_right (by decide) hdim
  calc
    (close y r).encard ≤ (ghashRSCode : Set (Coord → GhashField)).encard :=
      Set.encard_mono fun _ hc => hc.1
    _ = (Nat.card ↥ghashRSCode : ENat) := (Set.toFinite _).cast_ncard_eq.symm
    _ ≤ (q ^ k : ℕ) := by exact_mod_cast hcard

-- Count pairs (codeword, agreeing k-subset). Forgetting the codeword is injective.
private theorem packing_sound (r : ℕ) (hr : k ≤ n - r) :
    ghashRSListDecodable r (Nat.choose n k / (n - r).choose k) := by
  classical
  intro y
  let L := close y r
  letI : Fintype L := Fintype.ofFinite _
  let subsets (c : L) := (agreements c.val y).powersetCard k
  let pairs := Σ c : L, ↥(subsets c)
  let forget (p : pairs) : ↥((Finset.univ : Finset Coord).powersetCard k) :=
    ⟨p.2.val, Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, (Finset.mem_powersetCard.mp p.2.property).2⟩⟩
  have hinj : Function.Injective forget := by
    rintro ⟨c, T⟩ ⟨d, U⟩ heq
    have hTU : T.val = U.val := congrArg Subtype.val heq
    have hT := Finset.mem_powersetCard.mp T.property
    have hU := Finset.mem_powersetCard.mp U.property
    have hcd : c = d := Subtype.ext (eq_of_agree_on c.property.1 d.property.1 hT.2
      fun i hi => (mem_agreements.mp (hT.1 hi)).trans
        (mem_agreements.mp (hU.1 (hTU ▸ hi))).symm)
    subst d
    have hsub : T = U := Subtype.ext hTU
    cases hsub
    rfl
  have hcount : Fintype.card L * (n - r).choose k ≤ Nat.choose n k := calc
    _ = ∑ _c : L, (n - r).choose k := by simp
    _ ≤ ∑ c : L, Fintype.card ↥(subsets c) := by
      apply Finset.sum_le_sum
      intro c _
      rw [Fintype.card_coe, Finset.card_powersetCard]
      exact Nat.choose_le_choose k (enough_agreements c.property)
    _ = Fintype.card pairs := Fintype.card_sigma.symm
    _ ≤ Fintype.card ↥((Finset.univ : Finset Coord).powersetCard k) :=
      Fintype.card_le_of_injective forget hinj
    _ = Nat.choose n k := by rw [Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, card_coord]
  change L.encard ≤ _
  rw [encard_eq_card]
  exact_mod_cast (Nat.le_div_iff_mul_le (Nat.choose_pos hr)).mpr hcount

-- Choose t agreeing coordinates, then complete them to an information set in a way
-- that depends only on the chosen subset. Only the k - t new values need recording.
private theorem singleton_sound (r t : ℕ) (htk : t ≤ k) (htr : t ≤ n - r) :
    ghashRSListDecodable r (Nat.choose n t * q ^ (k - t)) := by
  classical
  intro y
  let L := close y r
  letI : Fintype L := Fintype.ofFinite _
  let choices := (Finset.univ : Finset Coord).powersetCard t
  have hex (c : L) : ∃ T : choices, T.val ⊆ agreements c.val y := by
    obtain ⟨T, hsub, hcard⟩ := Finset.exists_subset_card_eq
      (htr.trans (enough_agreements c.property))
    exact ⟨⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩⟩, hsub⟩
  choose A hA using hex
  have hsize (T : choices) : T.val.card = t := (Finset.mem_powersetCard.mp T.property).2
  have hext (T : choices) : ∃ E : Finset Coord, T.val ⊆ E ∧ E.card = k :=
    Finset.exists_superset_card_eq ((hsize T).trans_le htk) (card_coord.symm ▸ k_le_n)
  choose E hE hEcard using hext
  let index (T : choices) : Fin (k - t) ≃ ↥(E T \ T.val) :=
    (Fintype.equivFinOfCardEq (by
      rw [Fintype.card_coe, Finset.card_sdiff_of_subset (hE T), hEcard, hsize])).symm
  let record (c : L) : choices × (Fin (k - t) → GhashField) :=
    (A c, fun i => c.val (index (A c) i).val)
  have hinj : Function.Injective record := by
    intro c d heq
    have hfirst : A c = A d := congrArg Prod.fst heq
    have hvalues : (fun i => c.val (index (A c) i).val) =
        (fun i => d.val (index (A d) i).val) := congrArg Prod.snd heq
    rw [hfirst] at hvalues
    apply Subtype.ext
    refine eq_of_agree_on c.property.1 d.property.1 (hEcard (A d)) ?_
    intro i hi
    by_cases hmem : i ∈ (A d).val
    · exact (mem_agreements.mp (hA c (hfirst.symm ▸ hmem))).trans
        (mem_agreements.mp (hA d hmem)).symm
    · obtain ⟨j, hj⟩ := (index (A d)).surjective ⟨i, Finset.mem_sdiff.mpr ⟨hi, hmem⟩⟩
      simpa only [hj] using congrFun hvalues j
  have hcount := Fintype.card_le_of_injective record hinj
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    BF128Ghash.BF128Ghash_card, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ, card_coord] at hcount
  change L.encard ≤ _
  rw [encard_eq_card]
  exact_mod_cast hcount

-- Keep the count on the natural numbers: division rounds down. If there are
-- fewer than k guaranteed agreements, use the size of the entire code instead.
def ghashRSPackingBound : GhashRSBound where
  bound r := if k ≤ n - r.val then Nat.choose n k / (n - r.val).choose k else q ^ k
  sound r := by
    split_ifs with h
    · exact packing_sound r.val h
    · exact fallback_sound r.val

-- Use t = min(k, n - r) so the information-set argument applies at every radius.
-- Cap the resulting bound by the trivial count when it is smaller.
def ghashRSSingletonBound : GhashRSBound where
  bound r :=
    let t := min k (n - r.val)
    min (Nat.choose n t * q ^ (k - t)) (q ^ k)
  sound r := by
    dsimp only
    rw [Nat.min_def]
    split_ifs
    · exact singleton_sound r.val _ (min_le_left _ _) (min_le_right _ _)
    · exact fallback_sound r.val

end
