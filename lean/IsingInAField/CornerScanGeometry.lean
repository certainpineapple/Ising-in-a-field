import IsingInAField.CornerCutGeometry

namespace IsingInAField

/-- During lower-half round b, layers at or above threshold k have
already moved from height b to b+1, unless capped by the diagonal. -/
def cornerLowerScan (b k i : ℕ) : ℕ :=
  if i < k then min i b else min i (b+1)

/-- Reflect the layer labels about the diagonal of the corner. -/
def cornerReflectScan (a : ℕ → ℕ) (i : ℕ) : ℕ :=
  2*i - a i

/-- An admissible move changes exactly one cut site to the next site of
its layer. -/
structure CornerOneSiteMove (a c : ℕ → ℕ) (i : ℕ) : Prop where
  oldCut : IsCornerCut a
  newCut : IsCornerCut c
  step : c i = a i + 1
  unchanged : ∀ j ≠ i, c j = a j

theorem cornerLowerScan_valid (b k : ℕ) : IsCornerCut (cornerLowerScan b k) := by
  constructor
  · intro i
    unfold cornerLayerWidth cornerLowerScan
    split <;> omega
  · intro i
    unfold cornerLowerScan
    split_ifs <;> omega

theorem cornerLowerScan_move (b i : ℕ) (hb : b < i) :
    CornerOneSiteMove (cornerLowerScan b (i+1)) (cornerLowerScan b i) i := by
  refine ⟨cornerLowerScan_valid _ _, cornerLowerScan_valid _ _, ?_, ?_⟩
  · simp [cornerLowerScan, min_eq_right hb.le, min_eq_right (Nat.succ_le_of_lt hb)]
  · intro j hj
    unfold cornerLowerScan
    split_ifs <;> omega

/-- The start of round zero is the bottom row on the finite corner. -/
theorem cornerLowerScan_bottom (N : ℕ) (i : Fin N) :
    cornerLowerScan 0 N i.val = 0 := by simp [cornerLowerScan, i.isLt]

/-- The end of each round matches the beginning of the next round on
every relevant layer. -/
theorem cornerLowerScan_round_join (N b : ℕ) (i : Fin N) :
    cornerLowerScan b (b+1) i.val = cornerLowerScan (b+1) N i.val := by
  unfold cornerLowerScan
  rw [if_pos i.isLt]
  split <;> omega

/-- Reaching the diagonal after the last round. -/
theorem cornerLowerScan_diagonal (N : ℕ) (i : Fin N) :
    cornerLowerScan (N-1) N i.val = i.val := by
  simp [cornerLowerScan, i.isLt, min_eq_left (show i.val ≤ N-1 by have := i.isLt; omega)]

theorem cornerReflectScan_valid (a : ℕ → ℕ) (ha : IsCornerCut a) :
    IsCornerCut (cornerReflectScan a) := by
  constructor
  · intro i
    unfold cornerReflectScan cornerLayerWidth
    omega
  · intro i
    have h₀ := ha.1 i
    have h₁ := ha.1 (i+1)
    unfold cornerLayerWidth at h₀ h₁
    obtain ⟨h₂,h₃,h₄,h₅⟩ := ha.2 i
    unfold cornerReflectScan
    refine ⟨by omega, by omega, ?_, ?_⟩
    · intro h; have := h₅ (by omega); omega
    · intro h; have := h₄ (by omega); omega

/-- The reverse of a lower-half move is a forward move after reflection. -/
theorem CornerOneSiteMove.reflect_reverse {a c : ℕ → ℕ} {i : ℕ}
    (h : CornerOneSiteMove a c i) :
    CornerOneSiteMove (cornerReflectScan c) (cornerReflectScan a) i := by
  refine ⟨cornerReflectScan_valid _ h.newCut,cornerReflectScan_valid _ h.oldCut,?_,?_⟩
  · have hi := h.newCut.1 i
    have hs := h.step
    unfold cornerLayerWidth at hi
    unfold cornerReflectScan
    omega
  · intro j hj
    simp [cornerReflectScan, h.unchanged j hj]

/-- The visited region consists exactly of the initial segment through
the current selected vertex on each layer. -/
def cornerScanVisited (a : ℕ → ℕ) (p : CornerGridVertex) : Prop :=
  cornerGridIndex p ≤ a (cornerGridLayer p)

theorem CornerOneSiteMove.visited_iff {a c : ℕ → ℕ} {i : ℕ}
    (h : CornerOneSiteMove a c i) (p : CornerGridVertex) :
    cornerScanVisited c p ↔ cornerScanVisited a p ∨ p = cornerLayerVertex i (c i) := by
  unfold cornerScanVisited
  have hc := h.newCut.1 i
  obtain ⟨hlev,hind⟩ := cornerLayerVertex_coordinates i (c i) hc
  constructor
  · intro hv
    by_cases hl : cornerGridLayer p = i
    · rw [hl, h.step] at hv
      by_cases hv' : cornerGridIndex p ≤ a i
      · exact Or.inl (by simpa [hl])
      · have he : cornerGridIndex p = c i := by have := h.step; omega
        exact Or.inr ((cornerLayerVertex_layer_index p).symm.trans (congrArg₂ cornerLayerVertex hl he))
    · rw [h.unchanged _ hl] at hv
      exact Or.inl hv
  · rintro (hv|rfl)
    · by_cases hl : cornerGridLayer p = i
      · rw [hl,h.step]
        rw [hl] at hv
        omega
      · rwa [h.unchanged _ hl]
    · simp [hlev,hind]

/-- An edge from the incoming site to a previously visited site must go
to an old frontier site, whose bit is still present during the update. -/
theorem CornerOneSiteMove.old_neighbor_on_cut {a c : ℕ → ℕ} {i : ℕ}
    (h : CornerOneSiteMove a c i) {p : CornerGridVertex}
    (hvisit : cornerScanVisited a p)
    (hedge : CornerGridAdj p (cornerLayerVertex i (c i))) : cornerCutOffset a p = 0 := by
  obtain ⟨hl,hi⟩ := cornerLayerVertex_coordinates i (c i) (h.newCut.1 i)
  have hnew : 0 < cornerCutOffset a (cornerLayerVertex i (c i)) := by
    unfold cornerCutOffset
    rw [hl, hi, h.step]
    omega
  by_cases hz : cornerCutOffset a p = 0
  · exact hz
  · have hv : cornerCutOffset a p < 0 := by
      unfold cornerScanVisited at hvisit
      unfold cornerCutOffset at hz ⊢
      omega
    exact ((not_lt_of_ge hnew.le) ((cornerGridAdj_offset_sign h.oldCut hedge hz hnew.ne').mp hv)).elim

/-- Two successive indices on a layer are actual neighboring grid sites. -/
theorem cornerLayerVertex_succ_adj (i b : ℕ) (hb : b+1 < cornerLayerWidth i) :
    CornerGridAdj (cornerLayerVertex i b) (cornerLayerVertex i (b+1)) := by
  unfold cornerLayerWidth at hb
  by_cases h : b < i
  · left
    unfold cornerLayerVertex
    rw [if_pos h.le, if_pos (Nat.succ_le_of_lt h)]
    exact CornerGridStep.up _ _
  · have hle : i ≤ b := by omega
    right
    have he : cornerLayerVertex i b = (2*i-b,i) := by
      unfold cornerLayerVertex
      split
      · have : 2*i-b = i := by omega
        have : b = i := by omega
        simp_all
      · rfl
    rw [he, cornerLayerVertex, if_neg (by omega : ¬ b+1 ≤ i)]
    rw [show 2*i-b = (2*i-(b+1))+1 by omega]
    exact CornerGridStep.right _ _

end IsingInAField
