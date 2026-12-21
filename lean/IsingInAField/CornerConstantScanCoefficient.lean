import IsingInAField.CornerScanLeadingDiagonal
import IsingInAField.CornerScanPathCoefficient

open Matrix MvPolynomial
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

variable {N m : ℕ} {K n : Type*} [CommRing K] [Fintype n] [DecidableEq n]

/-- A constant exterior family selects the same multiplicity for every
site on each layer of the corner. -/
noncomputable def cornerFamilyExponent (F : ScanFamily N n) : V N →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v =>
    cornerFamilyBitCount F.embedding
      ⟨cornerGridLayer (finiteCornerVal v), max_lt v.1.isLt v.2.isLt⟩

omit [DecidableEq n] in
@[simp] theorem cornerFamilyExponent_cutPoint (F : ScanFamily N n)
    {a : ℕ → ℕ} (ha : IsCornerCut a) (i : Fin N) :
    cornerFamilyExponent F (finiteCornerCutPoint ha i) = cornerFamilyBitCount F.embedding i := by
  change cornerFamilyBitCount F.embedding ⟨cornerGridLayer (finiteCornerVal
    (finiteCornerCutPoint ha i)),_⟩ = cornerFamilyBitCount F.embedding i
  congr 1
  apply Fin.ext
  change cornerGridLayer (finiteCornerVal (finiteCornerCutPoint ha i)) = i.val
  rw [finiteCornerVal_cutPoint]
  exact (cornerLayerVertex_coordinates _ _ (ha.1 _)).1

private theorem scan_covers_points {p : Fin (m+1) → ℕ → ℕ}
    (hp : ∀ t, IsCornerCut (p t))
    (hcover : ∀ i : Fin N, ∀ b < cornerLayerWidth i.val, ∃ t, p t i.val = b)
    (v : V N) : ∃ t i, finiteCornerCutPoint (hp t) i = v := by
  let i : Fin N := ⟨cornerGridLayer (finiteCornerVal v),max_lt v.1.isLt v.2.isLt⟩
  obtain ⟨t,ht⟩ := hcover i (cornerGridIndex (finiteCornerVal v))
    (cornerGridIndex_lt_width _)
  have he : finiteCornerVal (finiteCornerCutPoint (hp t) i) = finiteCornerVal v := by
    rw [finiteCornerVal_cutPoint, ht]
    exact cornerLayerVertex_layer_index (finiteCornerVal v)
  exact ⟨t,i,Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))⟩

/-- The actual C_N coefficient at a minimum family's exponent is the
product of the constant family's scalar scan factors, with no cancellation
from other paths. Each scalar factor is its physical determinant evaluated
at site variables equal to one. -/
theorem coeff_cornerMatrix_eq_constantPhysicalScan (hN : 0 < N)
    (p : Fin (m+1) → ℕ → ℕ)
    (h₀ : p 0 = cornerBottomCut N) (h₁ : p (Fin.last m) = cornerLeftCut N)
    (hp : ∀ t, IsCornerCut (p t))
    (hs : ∀ t : Fin m, CornerFiniteMove N (p t.castSucc) (p t.succ))
    (hmono : ∀ i : Fin N, Monotone (fun t => p t i.val))
    (hcover : ∀ i : Fin N, ∀ b < cornerLayerWidth i.val, ∃ t, p t i.val = b)
    (site : V N → Bool → K) (edge : V N → V N → Bool → Bool → K)
    (S : ScanFamily N n) (hS : IsMinimumCornerFamily N (cornerFamilyOfBits S.embedding)) :
    coeff (cornerFamilyExponent S) (cornerExteriorMatrix (n := n) (cornerMatrix hN site edge) S S) =
      (∏ i : n, eval (fun _ => 1) (physicalScanInitial site edge (S.embedding i))) *
      ∏ t : Fin m, eval (fun _ => 1) (cornerExteriorMatrix (n := n)
        (physicalScanStep (p t.castSucc) (p t.succ) site edge) S S) := by
  classical
  let d := cornerFamilyExponent S
  choose initScalar hinit using fun row => physicalScanInitial_eq_bottom_monomial hN site edge row
  choose j A hmove hfixed hnew hnow hz hmonoStep using fun t =>
    physicalScanStep_monomial_with_visit (hs t) site edge
  let v (t : Fin m) : V N := finiteCornerCutPoint (hp t.succ) (j t)
  let C₀ (F : ScanFamily N n) : K := ∏ i : n, initScalar (F.embedding i)
  let E₀ (F : ScanFamily N n) : V N →₀ ℕ := ∑ i : n, physicalBottomExponent hN (F.embedding i)
  let C₁ (t : Fin m) (F G : ScanFamily N n) : K :=
    ((A t).submatrix F.embedding G.embedding).det
  let E₁ (t : Fin m) (F : ScanFamily N n) : V N →₀ ℕ :=
    ∑ i : n, Finsupp.single (v t) (bitOccupation (F.embedding i (j t)))
  have hinit' (F : ScanFamily N n) :
      (∏ i : n, physicalScanInitial site edge (F.embedding i)) = monomial (E₀ F) (C₀ F) := by
    simp_rw [hinit, Finset.prod_mul_distrib, ← map_prod, ← monomial_sum_one]
    rw [C_mul_monomial, mul_one]
  have hstep (t : Fin m) (F G : ScanFamily N n) :
      cornerExteriorMatrix (n := n) (physicalScanStep (p t.castSucc) (p t.succ) site edge) F G =
        monomial (E₁ t G) (C₁ t F G) := by
    change ((physicalScanStep (p t.castSucc) (p t.succ) site edge).submatrix
      F.embedding G.embedding).det = _
    have he : (physicalScanStep (p t.castSucc) (p t.succ) site edge).submatrix
        F.embedding G.embedding =
        Matrix.of (fun i l => C ((A t).submatrix F.embedding G.embedding i l) *
          monomial (Finsupp.single (v t) (bitOccupation (G.embedding l (j t)))) 1) :=
      Matrix.ext fun i l => hmonoStep t (F.embedding i) (G.embedding l)
    rw [he, det_column_monomials]
  have hmat :
      (fun t => cornerExteriorMatrix (n := n) (physicalScanStep (p t.castSucc) (p t.succ) site edge)) =
      fun t => Matrix.of fun F G => monomial (E₁ t G) (C₁ t F G) :=
    funext fun t => Matrix.ext (hstep t)
  have hscan : diagonal (physicalScanInitial site edge) *
      scanMatrixProduct m (fun t => physicalScanStep (p t.castSucc) (p t.succ) site edge) =
      cornerMatrix hN site edge :=
    Matrix.ext (physicalScan_product_eq_cornerMinor hN p h₀ h₁ hp hs hmono hcover site edge)
  rw [← hscan, cornerExteriorMatrix_mul, cornerExteriorMatrix_diagonal,
    cornerExteriorMatrix_scanMatrixProduct, hmat]
  simp_rw [hinit', hstep]
  have hscalar : (∏ i : n, eval (fun _ => 1) (physicalScanInitial site edge (S.embedding i))) = C₀ S := by
    simp [hinit,C₀,eval_monomial,Finsupp.prod]
  simp only [hscalar, eval_monomial, one_pow, Finsupp.prod, Finset.prod_const_one, mul_one]
  apply coeff_scanMonomialPath_eq_constant m C₀ E₀ C₁ (fun t _ => E₁ t) S d
  · let d' : V N →₀ ℕ := E₀ S + ∑ t : Fin m, E₁ t S
    have hcount := physicalScanPath_counts hN p h₀ hp hs j hfixed hnew hnow
      (fun _ => S) d' (fun _ _ _ => rfl) rfl
    ext x
    obtain ⟨t,i,rfl⟩ := scan_covers_points hp hcover x
    exact (cornerFamilyExponent_cutPoint S (hp t) i).trans (hcount t i)
  · intro F hF₀ _ hFd hFn
    have hD (t : Fin m) : C₁ t (F t.castSucc) (F t.succ) ≠ 0 := by
      intro hzero
      have hprod : (∏ s : Fin m, C₁ s (F s.castSucc) (F s.succ)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ t) hzero
      exact hFn (by rw [hprod,mul_zero])
    have hcount := physicalScanPath_counts hN p h₀ hp hs j hfixed hnew hnow F d
      (fun t i hi => cornerFamilyBitCount_eq_of_sparse_det_ne_zero
        (F t.castSucc).embedding (F t.succ).embedding i
        ((A t).submatrix (F t.castSucc).embedding (F t.succ).embedding)
        (fun x y hne => hz t _ _ i hi hne) (hD t)) (by simpa only [hF₀] using hFd)
    have hmin (t : Fin (m+1)) : IsMinimumCornerFamily N (cornerFamilyOfBits (F t).embedding) := by
      apply (isMinimumCornerFamily_iff_bitCounts _).mpr
      simp_rw [hcount t]
      change (∑ i : Fin N, (2*i.val+1) *
        cornerFamilyExponent S (finiteCornerCutPoint (hp t) i)) = _
      simpa only [cornerFamilyExponent_cutPoint] using
        (isMinimumCornerFamily_iff_bitCounts _).mp hS
    have hfixedFamily (t : Fin m) : F t.castSucc = F t.succ := by
      apply same_minimum_family_of_physical_step (hs t) site edge _ _
        (hmin t.castSucc) (hmin t.succ)
      rw [hstep]
      intro hzero
      have he := congrArg (coeff (E₁ t (F t.succ))) hzero
      exact hD t (by simpa using he)
    have hall (k : ℕ) (hk : k < m+1) : F ⟨k,hk⟩ = F 0 := by
      induction k with
      | zero => rfl
      | succ k ih =>
        let t : Fin m := ⟨k,by omega⟩
        exact (hfixedFamily t).symm.trans (ih t.castSucc.isLt)
    exact fun t => (hall t.val t.isLt).trans hF₀

omit [DecidableEq n] in
/-- The exact physical degree of a constant family's exponent is its
total odd weight. -/
theorem sum_cornerFamilyExponent (S : ScanFamily N n) :
    (∑ v : V N, cornerFamilyExponent S v) = oddFamilyWeight (cornerFamilyOfBits S.embedding) := by
  rw [oddFamilyWeight_cornerFamilyOfBits]
  let d := cornerFamilyExponent S
  have hl : (∑ v : V N, d v) = ∑ u : CornerScanSite N, d (scanLayerEquiv N u) :=
    Fintype.sum_equiv (scanLayerEquiv N).symm _ _ (fun _ => by simp)
  rw [hl, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  have he (b : Fin (cornerLayerWidth i.val)) :
      d (scanLayerEquiv N ⟨i,b⟩) = cornerFamilyBitCount S.embedding i := by
    change cornerFamilyBitCount S.embedding ⟨cornerGridLayer (finiteCornerVal
      (scanLayerEquiv N ⟨i,b⟩)),_⟩ = cornerFamilyBitCount S.embedding i
    congr 1
    exact Fin.ext (scanLayerEquiv_layer N ⟨i,b⟩)
  simp [he,cornerLayerWidth, Nat.nsmul_eq_mul]

/-- A nonzero minimum-degree coefficient has exactly its row family's
layer exponent. -/
theorem eq_cornerFamilyExponent_of_minimum_coeff (hN : 0 < N)
    (site : V N → Bool → K) (edge : V N → V N → Bool → Bool → K)
    (S T : ScanFamily N n) (d : V N →₀ ℕ)
    (hdegree : (∑ v : V N, d v) = cornerFiniteMinimumWeight (Fintype.card n) N)
    (hd : coeff d (cornerExteriorMatrix (n := n) (cornerMatrix hN site edge) S T) ≠ 0) :
    d = cornerFamilyExponent S := by
  have hconst := (cornerMatrix_minor_activity_bound hN S.embedding T.embedding site edge d hd).2
    hdegree.symm
  obtain ⟨steps,p,h₀,h₁,hs,hp,hmono,hcover⟩ := exists_cornerFiniteScan_complete N hN
  have hscan : diagonal (physicalScanInitial site edge) *
      scanMatrixProduct steps (fun t => physicalScanStep (p t.castSucc) (p t.succ) site edge) =
      cornerMatrix hN site edge :=
    Matrix.ext (physicalScan_product_eq_cornerMinor hN p h₀ h₁ hp hs hmono hcover site edge)
  rw [← hscan] at hd
  obtain ⟨F,hFs,_,_,hcounts⟩ :=
    exists_physicalScan_leadingPath_counts hN p h₀ hp hs site edge S T d hd
  ext v
  let i : Fin N := ⟨cornerGridLayer (finiteCornerVal v),max_lt v.1.isLt v.2.isLt⟩
  have he : cornerGridLayer (finiteCornerVal (finiteCornerCutPoint (hp 0) i)) = i.val := by
    rw [finiteCornerVal_cutPoint]
    exact (cornerLayerVertex_coordinates _ _ ((hp 0).1 _)).1
  have hEq := hconst v (finiteCornerCutPoint (hp 0) i) he.symm
  rw [← hcounts 0 i, hFs] at hEq
  exact hEq

end CornerActualScan
end IsingInAField
