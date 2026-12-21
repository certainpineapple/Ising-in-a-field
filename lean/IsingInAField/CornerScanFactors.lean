import IsingInAField.CornerScanGeometry
import IsingInAField.CornerPointUpdate

open Matrix
open scoped BigOperators

namespace IsingInAField

/-- Bond weight with open boundary convention: unlike spins contribute q. -/
def cornerSpinBond {K : Type*} [One K] (q : K) (s t : Bool) : K :=
  if s = t then 1 else q

/-- Allocating one q to each occupied endpoint leaves one interaction
factor q⁻² precisely on a bond with both endpoints occupied. -/
theorem cornerSpinBond_endpoint_split {K : Type*} [Field K]
    (q : K) (hq : q ≠ 0) (s t : Bool) :
    cornerSpinBond q s t = q^(if s then 1 else 0) * q^(if t then 1 else 0) *
      (if s && t then (q^2)⁻¹ else 1) := by
  cases s <;> cases t <;> simp [cornerSpinBond, ← pow_two, pow_ne_zero 2 hq]

/-- Before any moves, the bottom cut contains exactly the bottom-row
sites and the horizontal bonds between successive sites. All other
site factors, including fixed exterior bonds, can be included in site. -/
noncomputable def cornerBottomInitial {K : Type*} [CommSemiring K]
    (N : ℕ) (q : K) (site : ℕ → Bool → K) (S T : Finset ℕ) : K :=
  if S = T then
    (∏ i ∈ Finset.range N, site i (decide (i ∈ S))) *
      (∏ i ∈ Finset.range (N-1), cornerSpinBond q (decide (i ∈ S)) (decide (i+1 ∈ S)))
  else 0

@[simp] theorem cornerBottomInitial_eq_zero_off_diagonal {K : Type*} [CommSemiring K]
    {N : ℕ} {q : K} {site : ℕ → Bool → K} {S T : Finset ℕ} (h : S ≠ T) :
    cornerBottomInitial N q site S T = 0 := by simp [cornerBottomInitial, h]

@[simp] theorem cornerBottomInitial_diagonal {K : Type*} [CommSemiring K]
    (N : ℕ) (q : K) (site : ℕ → Bool → K) (S : Finset ℕ) :
    cornerBottomInitial N q site S S =
      (∏ i ∈ Finset.range N, site i (decide (i ∈ S))) *
        ∏ i ∈ Finset.range (N-1), cornerSpinBond q (decide (i ∈ S)) (decide (i+1 ∈ S)) := by
  simp [cornerBottomInitial]

/-- Layers of previously visited neighbors of the incoming site other
than the updated layer. The old site at the moving layer is charged
separately. -/
noncomputable def cornerScanNeighbors (N : ℕ) (a c : ℕ → ℕ) (i : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter fun j =>
    j ≠ i ∧ CornerGridAdj (cornerLayerVertex j (a j)) (cornerLayerVertex i (c i))

/-- The incoming site has a bond to the old site at the moving layer. -/
theorem CornerOneSiteMove.active_bond {a c : ℕ → ℕ} {i : ℕ}
    (h : CornerOneSiteMove a c i) :
    CornerGridAdj (cornerLayerVertex i (a i)) (cornerLayerVertex i (c i)) := by
  have hc := h.newCut.1 i
  rw [h.step] at hc ⊢
  exact cornerLayerVertex_succ_adj i (a i) hc

/-- Every previously visited neighbor is either the old same-layer site
or the current site on a different layer listed in the local factors. -/
theorem CornerOneSiteMove.visited_neighbor_classification {N i : ℕ} {a c : ℕ → ℕ}
    (h : CornerOneSiteMove a c i) {p : CornerGridVertex}
    (hwithin : cornerGridLayer p < N) (hvisit : cornerScanVisited a p)
    (hedge : CornerGridAdj p (cornerLayerVertex i (c i))) :
    p = cornerLayerVertex i (a i) ∨
      ∃ j ∈ cornerScanNeighbors N a c i, p = cornerLayerVertex j (a j) := by
  classical
  have hz := h.old_neighbor_on_cut hvisit hedge
  have hidx : cornerGridIndex p = a (cornerGridLayer p) := by
    unfold cornerCutOffset at hz
    omega
  have he : p = cornerLayerVertex (cornerGridLayer p) (a (cornerGridLayer p)) := by
    rw [← hidx, cornerLayerVertex_layer_index]
  by_cases hi : cornerGridLayer p = i
  · exact Or.inl (by rw [he, hi])
  · refine Or.inr ⟨cornerGridLayer p, ?_, he⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hwithin,hi,he ▸ hedge⟩

/-- The scan update after assigning all endpoint weights to their own
sites. The active bond couples the old and incoming bit, and the
other incident bonds involve unchanged bits. -/
noncomputable def cornerScanReducedUpdate {K : Type*} [CommRing K]
    (N : ℕ) (a c : ℕ → ℕ) (i : ℕ) (u : K) (site : Bool → K) (S T : Finset ℕ) : K :=
  if S.erase i = T.erase i then
    site (decide (i ∈ T)) *
      (∏ j ∈ cornerScanNeighbors N a c i, (if j ∈ S ∧ i ∈ T then u else 1)) *
      (if i ∈ S ∧ i ∈ T then u else 1)
  else 0

/-- Interactions of the incoming bit with unchanged sites are column
factors, leaving only the old/new interaction in the block. -/
theorem cornerScanReducedUpdate_eq_pointUpdate {K : Type*} [CommRing K]
    (N : ℕ) (a c : ℕ → ℕ) (i : ℕ) (u : K) (site : Bool → K) (S T : Finset ℕ) :
    cornerScanReducedUpdate N a c i u site S T =
      cornerPointUpdate i u (fun W => site (decide (i ∈ W)) *
        ∏ j ∈ cornerScanNeighbors N a c i, (if j ∈ W ∧ i ∈ W then u else 1)) S T := by
  classical
  unfold cornerScanReducedUpdate cornerPointUpdate
  by_cases h : S.erase i = T.erase i
  · simp only [if_pos h]
    congr 2
    apply Finset.prod_congr rfl
    intro j hj
    have hji := (Finset.mem_filter.mp hj).2.1
    have hjS : j ∈ S ↔ j ∈ T := by
      simpa [Finset.mem_erase, hji] using
        (show j ∈ S.erase i ↔ j ∈ T.erase i from h ▸ Iff.rfl)
    simp only [hjS]
  · simp only [if_neg h]

/-- The pair of strings in one full block, ordered by the varying bit. -/
def cornerUpdateBlockString (i : ℕ) (S : Finset ℕ) (b : Fin 2) : Finset ℕ :=
  if b = 0 then S.erase i else insert i (S.erase i)

/-- The actual two-string minor of the factored update, with the two column
factors retained. -/
theorem det_cornerPointUpdate_full_block {K : Type*} [CommRing K]
    (i : ℕ) (u : K) (f : Finset ℕ → K) (S : Finset ℕ) :
    (Matrix.of (fun s t : Fin 2 =>
      cornerPointUpdate i u f (cornerUpdateBlockString i S s) (cornerUpdateBlockString i S t))).det =
      f (S.erase i) * f (insert i (S.erase i)) * (u-1) := by
  rw [Matrix.det_fin_two]
  simp [cornerUpdateBlockString, cornerPointUpdate]
  ring

end IsingInAField
