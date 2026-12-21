import IsingInAField.CornerScanCharges
import IsingInAField.CornerScanContraction
import Mathlib.Algebra.BigOperators.Fin

open Matrix MvPolynomial
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

variable {N m : ℕ} {K : Type*} [CommRing K]

abbrev V (N : ℕ) := FiniteCornerVertex N
abbrev Bits (N : ℕ) := Fin N → Bool

private def layer (v : V N) : Fin N :=
  ⟨cornerGridLayer (finiteCornerVal v), max_lt v.1.isLt v.2.isLt⟩

private def coord (v : V N) : CornerScanSite N :=
  ⟨layer v,⟨cornerGridIndex (finiteCornerVal v), cornerGridIndex_lt_width (finiteCornerVal v)⟩⟩

private def point (s : CornerScanSite N) : V N :=
  let v := cornerLayerVertex s.1.val s.2.val
  have hL : max v.1 v.2 = s.1.val := (cornerLayerVertex_coordinates _ _ s.2.isLt).1
  (⟨v.1,lt_of_le_of_lt (le_max_left _ _) (hL.symm ▸ s.1.isLt)⟩,
    ⟨v.2,lt_of_le_of_lt (le_max_right _ _) (hL.symm ▸ s.1.isLt)⟩)

private def coordEquiv (N : ℕ) : V N ≃ CornerScanSite N where
  toFun := coord
  invFun := point
  left_inv v := by
    have h : finiteCornerVal (point (coord v)) = finiteCornerVal v :=
      cornerLayerVertex_layer_index (finiteCornerVal v)
    exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  right_inv s := by
    obtain ⟨hl,hi⟩ := cornerLayerVertex_coordinates s.1.val s.2.val s.2.isLt
    apply Sigma.ext
    · exact Fin.ext hl
    · exact (Fin.heq_ext_iff (congrArg cornerLayerWidth hl)).mpr hi

private theorem coord_cutPoint {a : ℕ → ℕ} (ha : IsCornerCut a) (i : Fin N) :
    coord (finiteCornerCutPoint ha i) = (⟨i,⟨a i.val,ha.1 i.val⟩⟩ : CornerScanSite N) := by
  change coord (point ⟨i,⟨a i.val,ha.1 i.val⟩⟩) = _
  exact (coordEquiv N).right_inv _

private theorem layer_cutPoint {a : ℕ → ℕ} (ha : IsCornerCut a) (i : Fin N) :
    layer (finiteCornerCutPoint ha i) = i := congrArg Sigma.fst (coord_cutPoint ha i)

private theorem cornerCutPoint_bottom {N : ℕ} (hN : 0 < N)
    (ha : IsCornerCut (cornerBottomCut N)) (i : Fin N) :
    finiteCornerCutPoint ha i = (i,⟨0,hN⟩) := by
  have hb : cornerBottomCut N i.val = 0 := by
    change (if i.val < N then 0 else 0+(i.val-(N-1))) = 0
    simp [i.isLt]
  have h : finiteCornerVal (finiteCornerCutPoint ha i) = (i.val,0) := by
    rw [finiteCornerVal_cutPoint, hb]
    simp [cornerLayerVertex]
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

private theorem cornerCutPoint_left {N : ℕ} (hN : 0 < N)
    (ha : IsCornerCut (cornerLeftCut N)) (i : Fin N) :
    finiteCornerCutPoint ha i = (⟨0,hN⟩,i) := by
  have hb : cornerBottomCut N i.val = 0 := by
    change (if i.val < N then 0 else 0+(i.val-(N-1))) = 0
    simp [i.isLt]
  have h : finiteCornerVal (finiteCornerCutPoint ha i) = (0,i.val) := by
    rw [finiteCornerVal_cutPoint, cornerLeftCut, cornerReflectScan, hb, Nat.sub_zero]
    unfold cornerLayerVertex
    split <;> (apply Prod.ext <;> omega)
  exact Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

private theorem visited_bottom_cutPoint {N : ℕ} (ha : IsCornerCut (cornerBottomCut N))
    {v : V N} (hv : v ∈ finiteCornerVisited N (cornerBottomCut N)) :
    finiteCornerCutPoint ha (layer v) = v := by
  classical
  have hb : cornerBottomCut N (layer v).val = 0 := by
    change (if (layer v).val < N then 0 else 0+((layer v).val-(N-1))) = 0
    simp [(layer v).isLt]
  have hidx : cornerGridIndex (finiteCornerVal v) ≤ cornerBottomCut N (layer v).val :=
    (Finset.mem_filter.mp hv).2
  have hv₀ : cornerGridIndex (finiteCornerVal v) = 0 := by omega
  have he : finiteCornerVal (finiteCornerCutPoint ha (layer v)) = finiteCornerVal v := by
    rw [finiteCornerVal_cutPoint, hb, ← hv₀]
    exact cornerLayerVertex_layer_index _
  exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))

private theorem visited_left_univ (N : ℕ) : finiteCornerVisited N (cornerLeftCut N) = Finset.univ := by
  classical
  ext v
  have hb : cornerBottomCut N (layer v).val = 0 := by
    change (if (layer v).val < N then 0 else 0+((layer v).val-(N-1))) = 0
    simp [(layer v).isLt]
  simp only [finiteCornerVisited, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
    cornerScanVisited]
  change cornerGridIndex (finiteCornerVal v) ≤ cornerLeftCut N (layer v).val
  rw [cornerLeftCut, cornerReflectScan, hb, Nat.sub_zero]
  have h := cornerGridIndex_lt_width (finiteCornerVal v)
  change cornerGridIndex (finiteCornerVal v) < cornerLayerWidth (layer v).val at h
  unfold cornerLayerWidth at h
  omega

/-- The spin used when a factor is charged is read from the old cut for
old vertices and from the new cut for the incoming vertex. -/
noncomputable def stepSpin (a : ℕ → ℕ) (old new : Bits N) (v : V N) : Bool := by
  classical exact if v ∈ finiteCornerVisited N a then old (layer v) else new (layer v)

private noncomputable def stepSiteWeight (site : V N → Bool → K) (σ : V N → Bool) (v : V N) :
    MvPolynomial (V N) K := CornerSeparated.siteActivity v (site v (σ v)) (σ v)

private noncomputable def stepEdgeWeight (edge : V N → V N → Bool → Bool → K)
    (σ : V N → Bool) (e : V N × V N) : MvPolynomial (V N) K := C (edge e.1 e.2 (σ e.1) (σ e.2))

/-- The actual update on one physical cut. Only newly visited site and
bond factors are charged. Every unchanged bit must be copied. -/
noncomputable def physicalScanStep (a c : ℕ → ℕ) (site : V N → Bool → K)
    (edge : V N → V N → Bool → Bool → K) :
    Matrix (Bits N) (Bits N) (MvPolynomial (V N) K) := by
  classical
  exact Matrix.of fun old new =>
    if ∀ i : Fin N, a i.val = c i.val → old i = new i then
      (∏ v ∈ SDiff.sdiff (finiteCornerVisited N c) (finiteCornerVisited N a),
        stepSiteWeight site (stepSpin a old new) v) *
      (∏ e ∈ SDiff.sdiff (finiteCornerVisitedEdges N c) (finiteCornerVisitedEdges N a),
        stepEdgeWeight edge (stepSpin a old new) e)
    else 0

/-- The diagonal initial weight evaluated on the actual visited bottom
vertices and the bonds already internal to that initial frontier. -/
noncomputable def physicalScanInitial (site : V N → Bool → K)
    (edge : V N → V N → Bool → Bool → K) (row : Bits N) : MvPolynomial (V N) K :=
  (∏ v ∈ finiteCornerVisited N (cornerBottomCut N), stepSiteWeight site (row ∘ layer) v) *
  (∏ e ∈ finiteCornerVisitedEdges N (cornerBottomCut N), stepEdgeWeight edge (row ∘ layer) e)

private def bitRow {a : ℕ → ℕ} (ha : IsCornerCut a) (σ : V N → Bool) (i : Fin N) : Bool :=
  σ (finiteCornerCutPoint ha i)

private theorem stepSpin_incoming {a c : ℕ → ℕ} {v : V N} (hc : IsCornerCut c)
    (i : Fin N) (hv : v = finiteCornerCutPoint hc i) (hnew : v ∉ finiteCornerVisited N a)
    (old : Bits N) (σ : V N → Bool) :
    stepSpin a old (bitRow hc σ) v = σ v := by
  classical
  rw [stepSpin, if_neg hnew, hv, layer_cutPoint]
  rfl

private theorem stepSpin_old {a : ℕ → ℕ} {v : V N} (ha : IsCornerCut a)
    (hvisit : v ∈ finiteCornerVisited N a) (hcut : ∃ i, v = finiteCornerCutPoint ha i)
    (new : Bits N) (σ : V N → Bool) :
    stepSpin a (bitRow ha σ) new v = σ v := by
  classical
  obtain ⟨i,hi⟩ := hcut
  rw [stepSpin, if_pos hvisit, hi, layer_cutPoint]
  rfl

/-- On any history coming from a global assignment, the physical update
charges its exact site and bond factors, with no omitted older neighbors. -/
theorem physicalScanStep_eval_of_assignment {a c : ℕ → ℕ} (h : CornerFiniteMove N a c)
    (site : V N → Bool → K) (edge : V N → V N → Bool → Bool → K) (σ : V N → Bool) :
    physicalScanStep a c site edge (bitRow h.1 σ) (bitRow h.2.1 σ) =
      (∏ v ∈ SDiff.sdiff (finiteCornerVisited N c) (finiteCornerVisited N a), stepSiteWeight site σ v) *
      (∏ e ∈ SDiff.sdiff (finiteCornerVisitedEdges N c) (finiteCornerVisitedEdges N a), stepEdgeWeight edge σ e) := by
  classical
  have heq : ∀ i : Fin N, a i.val = c i.val → bitRow h.1 σ i = bitRow h.2.1 σ i := by
    intro i hi
    unfold bitRow
    apply congrArg σ
    have he : finiteCornerVal (finiteCornerCutPoint h.1 i) = finiteCornerVal (finiteCornerCutPoint h.2.1 i) := by
      rw [finiteCornerVal_cutPoint, finiteCornerVal_cutPoint, hi]
    exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))
  simp only [physicalScanStep, Matrix.of_apply, if_pos heq]
  obtain ⟨i,hc,hs,hrest,hnew,hvis⟩ := h.visited_insert
  congr 1
  · apply Finset.prod_congr rfl
    intro v hv
    obtain ⟨hm,hn⟩ := Finset.mem_sdiff.mp hv
    have hv' : v = finiteCornerCutPoint hc i := by
      rw [hvis] at hm
      exact (Finset.mem_insert.mp hm).resolve_right hn
    simp only [stepSiteWeight, stepSpin_incoming hc i hv' hn]
  · apply Finset.prod_congr rfl
    intro e he
    obtain ⟨i',hc',ha',hcase⟩ := h.charged_edge_on_frontier he
    obtain ⟨hec,hea⟩ := Finset.mem_sdiff.mp he
    obtain ⟨hE,h₁,h₂⟩ := Finset.mem_filter.mp hec
    have hnot_both : ¬(e.1 ∈ finiteCornerVisited N a ∧ e.2 ∈ finiteCornerVisited N a) :=
      fun hh => hea (Finset.mem_filter.mpr ⟨hE,hh.1,hh.2⟩)
    rcases hcase with ⟨h₁c,j,h₂a⟩ | ⟨h₂c,j,h₁a⟩
    · have h₂v : e.2 ∈ finiteCornerVisited N a := by
        obtain ⟨hL,hI⟩ := cornerLayerVertex_coordinates j.val (a j.val) (ha'.1 j.val)
        simp [finiteCornerVisited, h₂a, cornerScanVisited, hL, hI]
      have h₁n : e.1 ∉ finiteCornerVisited N a := fun hh => hnot_both ⟨hh,h₂v⟩
      rw [stepEdgeWeight, stepSpin_incoming hc' i' h₁c h₁n,
        stepSpin_old ha' h₂v ⟨j,h₂a⟩]
      rfl
    · have h₁v : e.1 ∈ finiteCornerVisited N a := by
        obtain ⟨hL,hI⟩ := cornerLayerVertex_coordinates j.val (a j.val) (ha'.1 j.val)
        simp [finiteCornerVisited, h₁a, cornerScanVisited, hL, hI]
      have h₂n : e.2 ∉ finiteCornerVisited N a := fun hh => hnot_both ⟨h₁v,hh⟩
      rw [stepEdgeWeight, stepSpin_incoming hc' i' h₂c h₂n,
        stepSpin_old ha' h₁v ⟨j,h₁a⟩]
      rfl

private theorem prod_scan_differences {A R : Type*} [DecidableEq A] [CommMonoid R]
    (n : ℕ) (S : Fin (n+1) → Finset A) (hS : ∀ t : Fin n, S t.castSucc ⊆ S t.succ)
    (f : A → R) :
    (∏ v ∈ S 0, f v) *
      (∏ t : Fin n, ∏ v ∈ SDiff.sdiff (S t.succ) (S t.castSucc), f v) =
        ∏ v ∈ S (Fin.last n), f v := by
  induction n with
  | zero => simp [show Fin.last 0 = (0 : Fin 1) by decide]
  | succ n ih =>
    rw [Fin.prod_univ_castSucc, ← mul_assoc]
    have hPrev := ih (fun t => S t.castSucc)
      (fun t => by simpa [Fin.succ_castSucc] using hS t.castSucc)
    change _ = _ at hPrev
    simp only [Fin.succ_castSucc]
    simp only [show (0 : Fin (n+1)).castSucc = 0 by rfl] at hPrev
    rw [hPrev, mul_comm, Finset.prod_sdiff (hS (Fin.last n)), Fin.succ_last]

private theorem visitedEdges_left_univ (N : ℕ) :
    finiteCornerVisitedEdges N (cornerLeftCut N) = CornerPhysical.edges N := by
  classical
  simp [finiteCornerVisitedEdges, visited_left_univ]

private theorem physicalScanInitial_eval_of_assignment (ha : IsCornerCut (cornerBottomCut N))
    (site : V N → Bool → K) (edge : V N → V N → Bool → Bool → K) (σ : V N → Bool) :
    physicalScanInitial site edge (bitRow ha σ) =
      (∏ v ∈ finiteCornerVisited N (cornerBottomCut N), stepSiteWeight site σ v) *
        (∏ e ∈ finiteCornerVisitedEdges N (cornerBottomCut N), stepEdgeWeight edge σ e) := by
  classical
  unfold physicalScanInitial
  congr 1
  · apply Finset.prod_congr rfl
    intro v hv
    simp [stepSiteWeight, bitRow, visited_bottom_cutPoint ha hv]
  · apply Finset.prod_congr rfl
    intro e he
    obtain ⟨_,h₁,h₂⟩ := Finset.mem_filter.mp he
    simp [stepEdgeWeight, bitRow, visited_bottom_cutPoint ha h₁, visited_bottom_cutPoint ha h₂]

/-- Evaluating all charges in a scan on any fixed assignment includes
every physical site and bond factor exactly once. -/
theorem physicalScan_charge_product (p : Fin (m+1) → ℕ → ℕ)
    (h₀ : p 0 = cornerBottomCut N) (h₁ : p (Fin.last m) = cornerLeftCut N)
    (hp : ∀ t, IsCornerCut (p t))
    (hstep : ∀ t : Fin m, CornerFiniteMove N (p t.castSucc) (p t.succ))
    (site : V N → Bool → K) (edge : V N → V N → Bool → Bool → K) (σ : V N → Bool) :
    physicalScanInitial site edge (bitRow (h₀ ▸ hp 0) σ) *
      (∏ t : Fin m, physicalScanStep (p t.castSucc) (p t.succ) site edge
        (bitRow (hp t.castSucc) σ) (bitRow (hp t.succ) σ)) =
      (∏ v : V N, stepSiteWeight site σ v) * ∏ e ∈ CornerPhysical.edges N, stepEdgeWeight edge σ e := by
  classical
  rw [physicalScanInitial_eval_of_assignment]
  simp_rw [physicalScanStep_eval_of_assignment (hstep _)]
  rw [Finset.prod_mul_distrib]
  have hs := prod_scan_differences m (fun t => finiteCornerVisited N (p t))
    (fun t => (hstep t).visited_subset) (stepSiteWeight site σ)
  have he := prod_scan_differences m (fun t => finiteCornerVisitedEdges N (p t))
    (fun t => (hstep t).visitedEdges_subset) (stepEdgeWeight edge σ)
  simp only [h₀, h₁, visited_left_univ, visitedEdges_left_univ] at hs he
  rw [mul_mul_mul_comm, hs, he]

/-- For the manuscript scan the product of the initial diagonal and the
successive physical transfer matrices is the original corner matrix entry.
Each factor only charges the new site and new bonds, and every admissible
history is counted once. -/
theorem physicalScan_product_eq_cornerMinor (hN : 0 < N)
    (p : Fin (m+1) → ℕ → ℕ)
    (h₀ : p 0 = cornerBottomCut N) (h₁ : p (Fin.last m) = cornerLeftCut N)
    (hp : ∀ t, IsCornerCut (p t))
    (hstep : ∀ t : Fin m, CornerFiniteMove N (p t.castSucc) (p t.succ))
    (hmono : ∀ i : Fin N, Monotone (fun t => p t i.val))
    (hcover : ∀ i : Fin N, ∀ b < cornerLayerWidth i.val, ∃ t, p t i.val = b)
    (site : V N → Bool → K) (edge : V N → V N → Bool → Bool → K)
    (a b : Bits N) :
    (diagonal (physicalScanInitial site edge) *
      scanMatrixProduct m (fun t => physicalScanStep (p t.castSucc) (p t.succ) site edge)) a b =
      (CornerPhysical.cornerMinor hN id id site edge) a b := by
  classical
  let labels (t : Fin (m+1)) (i : Fin N) : Fin (cornerLayerWidth i.val) :=
    ⟨p t i.val,(hp t).1 i.val⟩
  have hml : ∀ i, Monotone (fun t => labels t i) := hmono
  have hcl (i : Fin N) (j : Fin (cornerLayerWidth i.val)) : ∃ t, labels t i = j := by
    obtain ⟨t,ht⟩ := hcover i j.val j.isLt
    exact ⟨t,Fin.ext ht⟩
  let M := fun t : Fin m => physicalScanStep (p t.castSucc) (p t.succ) site edge
  have hzero (t : Fin m) (x y : Bits N) (i : Fin N)
      (he : labels t.castSucc i = labels t.succ i) (hn : x i ≠ y i) : M t x y = 0 := by
    have hh : ¬∀ j : Fin N, p t.castSucc j.val = p t.succ j.val → x j = y j :=
      fun hh => hn (hh i (congrArg Fin.val he))
    simp [M, physicalScanStep, hh]
  rw [scanMatrixProduct_eq_cornerAssignments labels hml hcl M hzero]
  let E : (V N → Bool) ≃ (CornerScanSite N → Bool) :=
    (coordEquiv N).arrowCongr (Equiv.refl Bool)
  rw [← E.sum_comp]
  unfold CornerPhysical.cornerMinor
  simp only [Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro σ _
  have hbits (t : Fin (m+1)) :
      (fun i => E σ ⟨i, labels t i⟩) = bitRow (hp t) σ := by
    funext i
    change σ ((coordEquiv N).symm ⟨i,labels t i⟩) = σ (finiteCornerCutPoint (hp t) i)
    congr 1
  simp_rw [hbits]
  have hfirst (i : Fin N) : bitRow (hp 0) σ i = σ (i,⟨0,hN⟩) := by
    let hb : IsCornerCut (cornerBottomCut N) := h₀ ▸ hp 0
    have he : finiteCornerCutPoint (hp 0) i = finiteCornerCutPoint hb i := by
      apply (coordEquiv N).injective
      change coord _ = coord _
      rw [coord_cutPoint, coord_cutPoint]
      exact congrArg (fun j : Fin (cornerLayerWidth i.val) => (⟨i,j⟩ : CornerScanSite N))
        (Fin.ext (congr_fun h₀ i.val))
    simp [bitRow, he, cornerCutPoint_bottom hN hb]
  have hlast (i : Fin N) : bitRow (hp (Fin.last m)) σ i = σ (⟨0,hN⟩,i) := by
    let hl : IsCornerCut (cornerLeftCut N) := h₁ ▸ hp (Fin.last m)
    have he : finiteCornerCutPoint (hp (Fin.last m)) i = finiteCornerCutPoint hl i := by
      apply (coordEquiv N).injective
      change coord _ = coord _
      rw [coord_cutPoint, coord_cutPoint]
      exact congrArg (fun j : Fin (cornerLayerWidth i.val) => (⟨i,j⟩ : CornerScanSite N))
        (Fin.ext (congr_fun h₁ i.val))
    simp [bitRow, he, cornerCutPoint_left hN hl]
  have hRow : bitRow (hp 0) σ = a ↔ ∀ i, σ (i,⟨0,hN⟩) = a i := by
    rw [funext_iff]
    simp_rw [hfirst]
  have hCol : bitRow (hp (Fin.last m)) σ = b ↔ ∀ i, σ (⟨0,hN⟩,i) = b i := by
    rw [funext_iff]
    simp_rw [hlast]
  change _ = C (((if ∀ i : Fin N, σ (i,⟨0,hN⟩) = a i then 1 else 0) : K) *
    (if ∀ i : Fin N, σ (⟨0,hN⟩,i) = b i then 1 else 0) *
      ∏ e ∈ CornerPhysical.edges N, edge e.1 e.2 (σ e.1) (σ e.2)) *
    ∏ v : V N, CornerSeparated.siteActivity v (site v (σ v)) (σ v)
  by_cases hA : bitRow (hp 0) σ = a
  · by_cases hB : bitRow (hp (Fin.last m)) σ = b
    · have hpA : bitRow (h₀ ▸ hp 0) σ = a := by
        funext i
        rw [← congr_fun hA i, hfirst, bitRow, cornerCutPoint_bottom hN]
      simp only [if_pos hA, if_pos hB, if_pos (hRow.mp hA), if_pos (hCol.mp hB), id_eq,
        one_mul, mul_one]
      rw [show physicalScanInitial site edge a = physicalScanInitial site edge (bitRow (h₀ ▸ hp 0) σ) by rw [hpA],
        physicalScan_charge_product p h₀ h₁ hp hstep site edge σ]
      simp only [stepEdgeWeight, stepSiteWeight, map_prod]
      rw [mul_comm]
    · have hBad : ¬∀ i : Fin N, σ (⟨0,hN⟩,i) = b i := fun h => hB (hCol.mpr h)
      simp [hA, hB, hRow.mp hA, hBad]
  · have hBad : ¬∀ i : Fin N, σ (i,⟨0,hN⟩) = a i := fun h => hA (hRow.mpr h)
    simp [hA, hBad]

/-- There is a concrete lower-half then reflected upper-half scan whose
physical transfer product exactly equals the full corner matrix C_N. -/
theorem exists_physicalScan_factorization (hN : 0 < N)
    (site : V N → Bool → K) (edge : V N → V N → Bool → Bool → K) :
    ∃ (m : ℕ) (p : Fin (m+1) → ℕ → ℕ),
      p 0 = cornerBottomCut N ∧ p (Fin.last m) = cornerLeftCut N ∧
      (∀ t : Fin m, CornerFiniteMove N (p t.castSucc) (p t.succ)) ∧
      diagonal (physicalScanInitial site edge) *
        scanMatrixProduct m (fun t => physicalScanStep (p t.castSucc) (p t.succ) site edge) =
        CornerPhysical.cornerMinor hN id id site edge := by
  obtain ⟨m,p,h₀,h₁,hstep,hp,hmono,hcover⟩ := exists_cornerFiniteScan_complete N hN
  refine ⟨m,p,h₀,h₁,hstep,?_⟩
  apply Matrix.ext
  exact physicalScan_product_eq_cornerMinor hN p h₀ h₁ hp hstep hmono hcover site edge

end CornerActualScan
end IsingInAField
