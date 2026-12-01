import bound
import Johnson
import Packing

-- Two codewords in a radius-r ball are at distance at most 2r from each other.
def ghashRSUniqueBound : GhashRSBound where
  bound r := if 2 * r.val < 2 ^ 20 + 1 then 1 else ghashRSTrivialBound.bound r
  sound r := by
    split_ifs with hr
    · classical
      letI : Fintype ↥domainSpace := Fintype.ofFinite _
      have hn : Fintype.card ↥domainSpace = 2 ^ 21 := by
        rw [← Nat.card_eq_fintype_card, ghashRSLength]
      let C : Set (↥domainSpace → GhashField) := ghashRSCode
      have hd : Code.minDist C = 2 ^ 20 + 1 := by
        change Code.minDist (ghashRSCode : Set (↥domainSpace → GhashField)) = _
        rw [ghashRSCode, ReedSolomon.minDist_of_le, hn]
        · decide
        · rw [hn]; decide
      intro y
      change (Code.closeCodewords C y r.val).encard ≤ 1
      apply Set.encard_le_one_iff.mpr
      intro u v hu hv
      by_contra hne
      have hu' : hammingDist y u ≤ r.val := (Code.mem_hammingBall_iff y u r.val).mp hu.2
      have hv' : hammingDist y v ≤ r.val := (Code.mem_hammingBall_iff y v r.val).mp hv.2
      have huv := hammingDist_triangle u y v
      rw [hammingDist_comm u y] at huv
      have hmin := Code.minDist_le_dist hu.1 hv.1 hne
      rw [hd] at hmin
      omega
    · exact ghashRSTrivialBound.sound r

-- Taking the tighter of two certified bounds preserves soundness at each radius.
def GhashRSBound.pointwiseMin (a b : GhashRSBound) : GhashRSBound where
  bound r := min (a.bound r) (b.bound r)
  sound r := by
    rw [Nat.min_def]
    split_ifs
    · exact a.sound r
    · exact b.sound r

private def ghashRSOtherBounds : GhashRSBound :=
  ghashRSTrivialBound.pointwiseMin
    (ghashRSJohnsonBound.pointwiseMin (ghashRSPackingBound.pointwiseMin ghashRSSingletonBound))

def ghashRSPiecewiseBound : GhashRSBound where
  bound r := if 2 * r.val < 2 ^ 20 + 1 then 1 else ghashRSOtherBounds.bound r
  sound r := by
    split_ifs with h
    · simpa only [ghashRSUniqueBound, if_pos h] using ghashRSUniqueBound.sound r
    · exact ghashRSOtherBounds.sound r

theorem ghashRSPiecewiseBound_better :
    ghashRSPiecewiseBound.Better ghashRSTrivialBound := by
  have hbase (r : GhashRSRadius) : 1 < ghashRSTrivialBound.bound r := by
    change 1 < (2 ^ 128) ^ (2 ^ 20 : ℕ)
    exact Nat.one_lt_pow (by decide) (by decide)
  constructor
  · intro r
    change (if 2 * r.val < 2 ^ 20 + 1 then 1 else ghashRSOtherBounds.bound r) ≤ _
    split_ifs
    · exact (hbase r).le
    · exact min_le_left _ _
  · refine ⟨0, ?_⟩
    change (if 2 * (0 : GhashRSRadius).val < 2 ^ 20 + 1 then 1
      else ghashRSOtherBounds.bound 0) < _
    rw [if_pos (by decide)]
    exact hbase 0
