import IsingInAField.CornerPointUpdate
import IsingInAField.CornerScanLeadingPath
import IsingInAField.CornerCutTheorem

open Matrix MvPolynomial
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

variable {N : ℕ} {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K]

private theorem erase_cornerCutBitSet_eq_of_agree (j : Fin N) (x y : Bits N)
    (h : ∀ i, i ≠ j → x i = y i) :
    (cornerCutBitSet x).erase j.val = (cornerCutBitSet y).erase j.val := by
  ext k
  simp only [Finset.mem_erase]
  by_cases hk : k = j.val
  · simp [hk]
  · have hh : ∀ z : Bits N, k ∈ cornerCutBitSet z ↔ ∃ i : Fin N, i.val = k ∧ z i = true := by
      intro z
      simp only [cornerCutBitSet, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨i,rfl,hi⟩
      · rintro ⟨i, rfl, hi⟩
        exact ⟨i,hi,rfl⟩
    constructor
    · rintro ⟨hkj,hx⟩
      obtain ⟨i,hi,hz⟩ := (hh x).mp hx
      have hij : i ≠ j := by intro he; subst i; exact hk hi.symm
      exact ⟨hkj,(hh y).mpr ⟨i,hi,(h i hij).symm.trans hz⟩⟩
    · rintro ⟨hkj,hy⟩
      obtain ⟨i,hi,hz⟩ := (hh y).mp hy
      have hij : i ≠ j := by intro he; subst i; exact hk hi.symm
      exact ⟨hkj,(hh x).mpr ⟨i,hi,(h i hij).trans hz⟩⟩

private theorem scanFamily_eq_of_cornerFamilyOfBits_eq (F G : ScanFamily N n)
    (h : cornerFamilyOfBits F.embedding = cornerFamilyOfBits G.embedding) : F = G := by
  apply Subtype.ext
  ext x
  have hm (H : ScanFamily N n) :
      cornerCutBitSet x ∈ cornerFamilyOfBits H.embedding ↔ x ∈ H.val := by
    constructor
    · intro hx
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hx
      have he : H.embedding i = x := cornerCutBitSet_injective N hi
      rw [← he]
      exact (H.enumeration i).property
    · intro hx
      let i := H.enumeration.symm ⟨x,hx⟩
      apply Finset.mem_map.mpr
      refine ⟨i,Finset.mem_univ _,?_⟩
      change cornerCutBitSet ((H.enumeration i).val) = cornerCutBitSet x
      rw [Equiv.apply_symm_apply]
  rw [← hm F, ← hm G, h]

theorem same_minimum_family_of_physical_step {a c : ℕ → ℕ}
    (h : CornerFiniteMove N a c) (site : V N → Bool → K)
    (edge : V N → V N → Bool → Bool → K) (F G : ScanFamily N n)
    (hF : IsMinimumCornerFamily N (cornerFamilyOfBits F.embedding))
    (hG : IsMinimumCornerFamily N (cornerFamilyOfBits G.embedding))
    (hD : cornerExteriorMatrix (n := n) (physicalScanStep a c site edge) F G ≠ 0) :
    F = G := by
  obtain ⟨j,hc,D,_,hrest,hzero,hmono⟩ := physicalScanStep_eq_scalar_mul_monomial h site edge
  apply scanFamily_eq_of_cornerFamilyOfBits_eq
  apply cornerUpdate_minimum_families_eq (j := j.val) _ _
    ((physicalScanStep a c site edge).submatrix F.embedding G.embedding) hF hG _ hD
  intro i l hne
  change physicalScanStep a c site edge (F.embedding i) (G.embedding l) = 0
  by_contra hn
  apply hne
  apply erase_cornerCutBitSet_eq_of_agree
  intro v hv
  by_contra ha
  have hz := hzero _ _ v (hrest _ v.isLt (fun he => hv (Fin.ext he))).symm ha
  exact hn (by rw [hmono,hz, map_zero, zero_mul])

private def scanLayerVertex {N : ℕ} (u : CornerScanSite N) : V N :=
  let v := cornerLayerVertex u.1.val u.2.val
  have hl : max v.1 v.2 = u.1.val := (cornerLayerVertex_coordinates _ _ u.2.isLt).1
  (⟨v.1,lt_of_le_of_lt (le_max_left _ _) (hl.symm ▸ u.1.isLt)⟩,
    ⟨v.2,lt_of_le_of_lt (le_max_right _ _) (hl.symm ▸ u.1.isLt)⟩)

private def scanLayerPosition {N : ℕ} (v : V N) : CornerScanSite N :=
  ⟨⟨cornerGridLayer (finiteCornerVal v),max_lt v.1.isLt v.2.isLt⟩,
    ⟨cornerGridIndex (finiteCornerVal v),cornerGridIndex_lt_width _⟩⟩

def scanLayerEquiv (N : ℕ) : CornerScanSite N ≃ V N where
  toFun := scanLayerVertex
  invFun := scanLayerPosition
  left_inv u := by
    obtain ⟨hl,hi⟩ := cornerLayerVertex_coordinates u.1.val u.2.val u.2.isLt
    change (⟨_,_⟩ : CornerScanSite N) = u
    apply Sigma.ext
    · exact Fin.ext hl
    · exact (Fin.heq_ext_iff (congrArg cornerLayerWidth hl)).mpr hi
  right_inv p := by
    have he : finiteCornerVal (scanLayerVertex (scanLayerPosition p)) = finiteCornerVal p :=
      cornerLayerVertex_layer_index (finiteCornerVal p)
    exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))

/-- The layer coordinate of the physical vertex reconstructed from a scan index. -/
theorem scanLayerEquiv_layer (N : ℕ) (u : CornerScanSite N) :
    cornerGridLayer (finiteCornerVal (scanLayerEquiv N u)) = u.1.val :=
  (cornerLayerVertex_coordinates _ _ u.2.isLt).1

/-- At the finite odd-weight minimum, every nonzero coefficient of the actual
corner exterior matrix is diagonal and is indexed by a minimum family. -/
theorem cornerExteriorMatrix_leading_diagonal (hN : 0 < N)
    (site : V N → Bool → K) (edge : V N → V N → Bool → Bool → K)
    (S T : ScanFamily N n) (d : V N →₀ ℕ)
    (hdegree : (∑ v : V N, d v) = cornerFiniteMinimumWeight (Fintype.card n) N)
    (hd : coeff d (cornerExteriorMatrix (n := n) (cornerMatrix hN site edge) S T) ≠ 0) :
    S = T ∧ IsMinimumCornerFamily N (cornerFamilyOfBits S.embedding) := by
  have hconst := (cornerMatrix_minor_activity_bound hN S.embedding T.embedding site edge d hd).2
    hdegree.symm
  obtain ⟨steps,p,h₀,h₁,hs,hp,hmono,hcover⟩ := exists_cornerFiniteScan_complete N hN
  have hscan : diagonal (physicalScanInitial site edge) *
      scanMatrixProduct steps (fun t => physicalScanStep (p t.castSucc) (p t.succ) site edge) =
      cornerMatrix hN site edge :=
    Matrix.ext (physicalScan_product_eq_cornerMinor hN p h₀ h₁ hp hs hmono hcover site edge)
  rw [← hscan] at hd
  obtain ⟨F,hFs,hFt,hlocal,hcounts⟩ :=
    exists_physicalScan_leadingPath_counts hN p h₀ hp hs site edge S T d hd
  have hmin (t : Fin (steps+1)) : IsMinimumCornerFamily N (cornerFamilyOfBits (F t).embedding) := by
    let a (i : Fin N) : Fin (cornerLayerWidth i.val) := ⟨p t i.val,(hp t).1 _⟩
    apply cornerFamilyOfBits_minimum_of_layerProfile (F t).embedding a (d ∘ scanLayerEquiv N)
    · intro i r s
      apply hconst
      exact ((cornerLayerVertex_coordinates _ _ r.isLt).1).trans
        ((cornerLayerVertex_coordinates _ _ s.isLt).1).symm
    · exact (Fintype.sum_equiv (scanLayerEquiv N) _ _ (fun _ => rfl)).trans hdegree
    · exact hcounts t
  have hfixed (t : Fin steps) : F t.castSucc = F t.succ :=
    same_minimum_family_of_physical_step (hs t) site edge _ _
      (hmin t.castSucc) (hmin t.succ) (hlocal t)
  have hall (k : ℕ) (hk : k < steps+1) : F ⟨k,hk⟩ = F 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      let t : Fin steps := ⟨k,by omega⟩
      exact (hfixed t).symm.trans (ih t.castSucc.isLt)
  exact ⟨hFs.symm.trans ((hall steps (by omega)).symm.trans hFt),hFs ▸ hmin 0⟩

end CornerActualScan
end IsingInAField
