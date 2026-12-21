import IsingInAField.CornerExteriorScan
import IsingInAField.CornerScanInitialMonomial
import IsingInAField.CornerScanMinimumProfile

open Matrix MvPolynomial
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

variable {n K : Type*}
-- Use the manuscript's finite number of layers and moves.

variable {layers steps : ℕ} [Fintype n] [DecidableEq n] [CommRing K]

abbrev ScanFamily (layers : ℕ) (n : Type*) [Fintype n] :=
  CornerExteriorFamily (Bits layers) n

theorem physicalScanStep_monomial_with_visit {a c : ℕ → ℕ} (h : CornerFiniteMove layers a c)
    (site : V layers → Bool → K) (edge : V layers → V layers → Bool → Bool → K) :
    ∃ (i : Fin layers) (D : Matrix (Bits layers) (Bits layers) K),
      c i.val = a i.val+1 ∧ (∀ j < layers, j ≠ i.val → c j = a j) ∧
      finiteCornerCutPoint h.2.1 i ∉ finiteCornerVisited layers a ∧
      finiteCornerCutPoint h.2.1 i ∈ finiteCornerVisited layers c ∧
      (∀ x y j, a j.val = c j.val → x j ≠ y j → D x y = 0) ∧
      ∀ x y, physicalScanStep a c site edge x y =
        C (D x y) * monomial (Finsupp.single (finiteCornerCutPoint h.2.1 i)
          (bitOccupation (y i))) 1 := by
  obtain ⟨i,hc,D,hi,hrest,hzero,hmono⟩ := physicalScanStep_eq_scalar_mul_monomial h site edge
  obtain ⟨j,hd,hj,hrest',hn,hvis⟩ := h.visited_insert
  have hij : i = j := by
    apply Fin.ext
    by_contra hne
    have he' := hrest' i.val i.isLt hne
    omega
  subst j
  exact ⟨i,D,hi,hrest,hn,by rw [hvis]; exact Finset.mem_insert_self _ _,hzero,hmono⟩

private theorem scanVertexMono {p : Fin (steps+1) → ℕ → ℕ}
    (hs : ∀ t : Fin steps, CornerFiniteMove layers (p t.castSucc) (p t.succ)) :
    Monotone fun t => finiteCornerVisited layers (p t) :=
  Fin.monotone_iff_le_succ.mpr (fun t => (hs t).visited_subset)

omit [DecidableEq n] in
/-- For any path with surviving local weights, the exponent at each
physical frontier vertex equals the occupation count of that family. -/
theorem physicalScanPath_counts
    (hN : 0 < layers) (p : Fin (steps+1) → ℕ → ℕ)
    (h₀ : p 0 = cornerBottomCut layers) (hp : ∀ t, IsCornerCut (p t))
    (hs : ∀ t : Fin steps, CornerFiniteMove layers (p t.castSucc) (p t.succ))
    (j : Fin steps → Fin layers)
    (hfixed : ∀ t i, i < layers → i ≠ (j t).val → p t.succ i = p t.castSucc i)
    (hnew : ∀ t : Fin steps, finiteCornerCutPoint (hp t.succ) (j t) ∉ finiteCornerVisited layers (p t.castSucc))
    (hnow : ∀ t : Fin steps, finiteCornerCutPoint (hp t.succ) (j t) ∈ finiteCornerVisited layers (p t.succ))
    (f : Fin (steps+1) → ScanFamily layers n) (d : V layers →₀ ℕ)
    (hkeep : ∀ (t : Fin steps) (i : Fin layers), p t.castSucc i.val = p t.succ i.val →
      cornerFamilyBitCount (f t.castSucc).embedding i = cornerFamilyBitCount (f t.succ).embedding i)
    (hfd : d = (∑ i : n, physicalBottomExponent hN ((f 0).embedding i)) +
      ∑ t : Fin steps, ∑ i : n, Finsupp.single (finiteCornerCutPoint (hp t.succ) (j t))
        (bitOccupation ((f t.succ).embedding i (j t)))) :
    ∀ t i, cornerFamilyBitCount (f t).embedding i = d (finiteCornerCutPoint (hp t) i) := by
  classical
  let v (t : Fin steps) : V layers := finiteCornerCutPoint (hp t.succ) (j t)
  let E₀ (F : ScanFamily layers n) : V layers →₀ ℕ := ∑ i : n, physicalBottomExponent hN (F.embedding i)
  let E₁ (t : Fin steps) (F : ScanFamily layers n) : V layers →₀ ℕ :=
    ∑ i : n, Finsupp.single (v t) (bitOccupation (F.embedding i (j t)))
  change d = E₀ (f 0) + ∑ t : Fin steps, E₁ t (f t.succ) at hfd
  have hv₀ (i : Fin layers) : physicalBottomEmbedding hN i ∈ finiteCornerVisited layers (p 0) := by
    rw [h₀, finiteCornerVisited_bottom_eq hN]
    exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
  have hUnequalBottom (t : Fin steps) (i : Fin layers) : v t ≠ physicalBottomEmbedding hN i := by
    intro he
    apply hnew t
    change v t ∈ _
    rw [he]
    exact scanVertexMono hs (Fin.zero_le _) (hv₀ i)
  have hUnequal (s t : Fin steps) (hne : s ≠ t) : v s ≠ v t := by
    intro he
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · apply hnew t
      change v t ∈ _
      rw [← he]
      exact scanVertexMono hs (show s.succ ≤ t.castSucc by exact hlt) (hnow s)
    · apply hnew s
      change v s ∈ _
      rw [he]
      exact scanVertexMono hs (show t.succ ≤ s.castSucc by exact hlt) (hnow t)
  have hbottom (i : Fin layers) :
      d (physicalBottomEmbedding hN i) = cornerFamilyBitCount (f 0).embedding i := by
    rw [hfd, Finsupp.add_apply]
    conv_lhs => rhs; rw [Finsupp.finset_sum_apply]
    have hz' : (∑ t : Fin steps, E₁ t (f t.succ) (physicalBottomEmbedding hN i)) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      simp [E₁, Finsupp.finset_sum_apply, Finsupp.single_apply, hUnequalBottom t i,
        (hUnequalBottom t i).symm]
    rw [hz', add_zero]
    simp [E₀, Finsupp.finset_sum_apply, cornerFamilyBitCount, bitOccupation]
  have hentry (t : Fin steps) :
      d (v t) = cornerFamilyBitCount (f t.succ).embedding (j t) := by
    rw [hfd, Finsupp.add_apply]
    conv_lhs => rhs; rw [Finsupp.finset_sum_apply]
    have hz0 : E₀ (f 0) (v t) = 0 := by
      simp [E₀, physicalBottomExponent, Finsupp.finset_sum_apply, Finsupp.single_apply,
        fun i => (hUnequalBottom t i).symm]
    rw [hz0, zero_add, Finset.sum_eq_single t]
    · simp [E₁, Finsupp.finset_sum_apply, cornerFamilyBitCount, bitOccupation]
    · intro s _ hst
      simp [E₁, Finsupp.finset_sum_apply, Finsupp.single_apply, hUnequal s t hst,
        (hUnequal s t hst).symm]
    · simp
  have hcount (t : Fin (steps+1)) : ∀ i,
      cornerFamilyBitCount (f t).embedding i = d (finiteCornerCutPoint (hp t) i) := by
    have aux (k : ℕ) : ∀ hk : k < steps+1, ∀ i,
        cornerFamilyBitCount (f ⟨k,hk⟩).embedding i = d (finiteCornerCutPoint (hp ⟨k,hk⟩) i) := by
      induction k with
      | zero =>
        intro hk i
        have he : finiteCornerCutPoint (hp ⟨0,hk⟩) i = physicalBottomEmbedding hN i := by
          let hb : IsCornerCut (cornerBottomCut layers) := h₀ ▸ hp 0
          have hh : finiteCornerCutPoint (hp ⟨0,hk⟩) i = finiteCornerCutPoint hb i := by
            apply Prod.ext <;> apply Fin.ext
            · change (finiteCornerVal (finiteCornerCutPoint (hp ⟨0,hk⟩) i)).1 = (finiteCornerVal (finiteCornerCutPoint hb i)).1
              rw [finiteCornerVal_cutPoint, finiteCornerVal_cutPoint, show p ⟨0,hk⟩ i.val =
                cornerBottomCut layers i.val from congr_fun h₀ _]
            · change (finiteCornerVal (finiteCornerCutPoint (hp ⟨0,hk⟩) i)).2 = (finiteCornerVal (finiteCornerCutPoint hb i)).2
              rw [finiteCornerVal_cutPoint, finiteCornerVal_cutPoint, show p ⟨0,hk⟩ i.val =
                cornerBottomCut layers i.val from congr_fun h₀ _]
          rw [hh, finiteCornerCutPoint_bottom_embedding]
        rw [he]
        exact (hbottom i).symm
      | succ k ih =>
        intro hk i
        let t : Fin steps := ⟨k,by omega⟩
        change cornerFamilyBitCount (f t.succ).embedding i = d (finiteCornerCutPoint (hp t.succ) i)
        by_cases hit : i = j t
        · subst i
          exact (hentry t).symm
        · have hui := hfixed t i.val i.isLt (fun h => hit (Fin.ext h))
          have hcarry := hkeep t i hui.symm
          have hprev : cornerFamilyBitCount (f t.castSucc).embedding i =
              d (finiteCornerCutPoint (hp t.castSucc) i) := ih t.castSucc.isLt i
          have hPt : finiteCornerCutPoint (hp t.castSucc) i = finiteCornerCutPoint (hp t.succ) i := by
            apply Prod.ext <;> apply Fin.ext
            · change (finiteCornerVal (finiteCornerCutPoint (hp t.castSucc) i)).1 = (finiteCornerVal (finiteCornerCutPoint (hp t.succ) i)).1
              rw [finiteCornerVal_cutPoint, finiteCornerVal_cutPoint, hui]
            · change (finiteCornerVal (finiteCornerCutPoint (hp t.castSucc) i)).2 = (finiteCornerVal (finiteCornerCutPoint (hp t.succ) i)).2
              rw [finiteCornerVal_cutPoint, finiteCornerVal_cutPoint, hui]
          rw [← hcarry,hprev,hPt]
    exact aux t.val t.isLt
  exact hcount

/-- From a surviving polynomial coefficient of the actual scan, extract a
path of exterior families with nonzero local determinants. Every family
has exactly the occupation counts of the coefficient at that physical cut. -/
theorem exists_physicalScan_leadingPath_counts (hN : 0 < layers)
    (p : Fin (steps+1) → ℕ → ℕ) (h₀ : p 0 = cornerBottomCut layers)
    (hp : ∀ t, IsCornerCut (p t))
    (hs : ∀ t : Fin steps, CornerFiniteMove layers (p t.castSucc) (p t.succ))
    (site : V layers → Bool → K) (edge : V layers → V layers → Bool → Bool → K)
    (S T : ScanFamily layers n) (d : V layers →₀ ℕ)
    (hd : coeff d (cornerExteriorMatrix (n := n)
      (diagonal (physicalScanInitial site edge) *
        scanMatrixProduct steps (fun t => physicalScanStep (p t.castSucc) (p t.succ) site edge)) S T) ≠ 0) :
    ∃ F : Fin (steps+1) → ScanFamily layers n,
      F 0 = S ∧ F (Fin.last steps) = T ∧
      (∀ t : Fin steps, cornerExteriorMatrix (n := n)
        (physicalScanStep (p t.castSucc) (p t.succ) site edge) (F t.castSucc) (F t.succ) ≠ 0) ∧
      ∀ t i, cornerFamilyBitCount (F t).embedding i = d (finiteCornerCutPoint (hp t) i) := by
  classical
  choose initScalar hinit using fun row => physicalScanInitial_eq_bottom_monomial hN site edge row
  choose j A hmove hfixed hnew hnow hz hmono using fun t => physicalScanStep_monomial_with_visit (hs t) site edge
  let v (t : Fin steps) : V layers := finiteCornerCutPoint (hp t.succ) (j t)
  let C₀ (F : ScanFamily layers n) : K := ∏ i : n, initScalar (F.embedding i)
  let E₀ (F : ScanFamily layers n) : V layers →₀ ℕ := ∑ i : n, physicalBottomExponent hN (F.embedding i)
  let C₁ (t : Fin steps) (F G : ScanFamily layers n) : K :=
    ((A t).submatrix F.embedding G.embedding).det
  let E₁ (t : Fin steps) (F : ScanFamily layers n) : V layers →₀ ℕ :=
    ∑ i : n, Finsupp.single (v t) (bitOccupation (F.embedding i (j t)))
  have hinit' (F : ScanFamily layers n) :
      (∏ i : n, physicalScanInitial site edge (F.embedding i)) = monomial (E₀ F) (C₀ F) := by
    simp only [hinit, Finset.prod_mul_distrib, ← map_prod, ← monomial_sum_one, E₀, C₀]
    rw [C_mul_monomial, mul_one]
  have hstep (t : Fin steps) (F G : ScanFamily layers n) :
      cornerExteriorMatrix (n := n) (physicalScanStep (p t.castSucc) (p t.succ) site edge) F G =
        monomial (E₁ t G) (C₁ t F G) := by
    change ((physicalScanStep (p t.castSucc) (p t.succ) site edge).submatrix
      F.embedding G.embedding).det = _
    have he : (physicalScanStep (p t.castSucc) (p t.succ) site edge).submatrix
        F.embedding G.embedding =
        Matrix.of (fun i l => C ((A t).submatrix F.embedding G.embedding i l) *
          monomial (Finsupp.single (v t) (bitOccupation (G.embedding l (j t)))) 1) := by
      apply Matrix.ext
      intro i l
      exact hmono t _ _
    rw [he, det_column_monomials]
  rw [cornerExteriorMatrix_mul, cornerExteriorMatrix_diagonal, cornerExteriorMatrix_scanMatrixProduct] at hd
  have hmat : (fun t => cornerExteriorMatrix (n := n)
      (physicalScanStep (p t.castSucc) (p t.succ) site edge)) =
      fun t => Matrix.of fun F G => monomial (E₁ t G) (C₁ t F G) := by
    funext t
    exact Matrix.ext (fun F G => hstep t F G)
  rw [hmat] at hd
  simp_rw [hinit'] at hd
  obtain ⟨f,hf₀,hf₁,_,hfD,hfd⟩ :=
    scanMonomialPath_of_coeff_ne_zero steps C₀ E₀ C₁ (fun t _ G => E₁ t G) S T d hd
  have hlocal (t : Fin steps) : cornerExteriorMatrix (n := n)
      (physicalScanStep (p t.castSucc) (p t.succ) site edge) (f t.castSucc) (f t.succ) ≠ 0 := by
    rw [hstep]
    intro h
    have hh := congrArg (coeff (E₁ t (f t.succ))) h
    exact hfD t (by simpa using hh)
  refine ⟨f,hf₀,hf₁,hlocal,?_⟩
  apply physicalScanPath_counts hN p h₀ hp hs j hfixed hnew hnow f d
  · intro t i hi
    exact cornerFamilyBitCount_eq_of_sparse_det_ne_zero
      (f t.castSucc).embedding (f t.succ).embedding i
      ((A t).submatrix (f t.castSucc).embedding (f t.succ).embedding)
      (fun x y hne => hz t _ _ i hi hne) (hfD t)
  · rw [hfd, hf₀]

end CornerActualScan
end IsingInAField
