import IsingInAField.CornerScanMonomials

open Matrix MvPolynomial
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

variable {N : ℕ} {K : Type*} [CommRing K]

/-- Embedding of the actual bottom-row vertices. -/
def physicalBottomEmbedding (hN : 0 < N) : Fin N ↪ V N :=
  ⟨fun i => (i,⟨0,hN⟩), fun _ _ h => congrArg Prod.fst h⟩

theorem finiteCornerCutPoint_bottom_embedding (hN : 0 < N)
    (ha : IsCornerCut (cornerBottomCut N)) (i : Fin N) :
    finiteCornerCutPoint ha i = physicalBottomEmbedding hN i := by
  have h₀ : cornerBottomCut N i.val = 0 := by
    change (if i.val < N then 0 else 0 + (i.val-(N-1))) = 0
    simp [i.isLt]
  have he : finiteCornerVal (finiteCornerCutPoint ha i) =
      finiteCornerVal (physicalBottomEmbedding hN i) := by
    rw [finiteCornerVal_cutPoint, h₀]
    simp [cornerLayerVertex, physicalBottomEmbedding, finiteCornerVal]
  exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))

theorem finiteCornerVisited_bottom_eq (hN : 0 < N) :
    finiteCornerVisited N (cornerBottomCut N) = Finset.univ.map (physicalBottomEmbedding hN) := by
  classical
  ext v
  change _ ↔ v ∈ _
  have h₀ : cornerBottomCut N (cornerGridLayer (finiteCornerVal v)) = 0 := by
    have hl : cornerGridLayer (finiteCornerVal v) < N := max_lt v.1.isLt v.2.isLt
    change (if cornerGridLayer (finiteCornerVal v) < N then 0
      else 0+(cornerGridLayer (finiteCornerVal v)-(N-1))) = 0
    simp [hl]
  simp only [finiteCornerVisited, Finset.mem_filter, Finset.mem_univ, true_and, cornerScanVisited, h₀,
    Nat.le_zero, Finset.mem_map]
  constructor
  · intro hv
    refine ⟨v.1, Prod.ext rfl (Fin.ext ?_)⟩
    have h₂ : v.2.val = 0 := by
      unfold cornerGridIndex finiteCornerVal at hv
      split at hv <;> omega
    exact h₂.symm
  · rintro ⟨i,rfl⟩
    simp [physicalBottomEmbedding, finiteCornerVal, cornerGridIndex]

/-- The exact monomial for the bits charged by the physical bottom row. -/
noncomputable def physicalBottomExponent (hN : 0 < N) (row : Bits N) : V N →₀ ℕ :=
  ∑ i : Fin N, Finsupp.single (physicalBottomEmbedding hN i) (bitOccupation (row i))

@[simp] theorem physicalBottomExponent_apply (hN : 0 < N) (row : Bits N) (i : Fin N) :
    physicalBottomExponent hN row (physicalBottomEmbedding hN i) = bitOccupation (row i) := by
  simp [physicalBottomExponent, Finsupp.finset_sum_apply, Finsupp.single_apply,
    (physicalBottomEmbedding hN).injective.eq_iff]

private def layerRead (row : Bits N) (v : V N) : Bool :=
  row ⟨cornerGridLayer (finiteCornerVal v), max_lt v.1.isLt v.2.isLt⟩

private theorem layerRead_bottom (hN : 0 < N) (row : Bits N) (i : Fin N) :
    layerRead row (physicalBottomEmbedding hN i) = row i := by
  unfold layerRead
  congr 1
  exact Fin.ext (by simp [physicalBottomEmbedding, finiteCornerVal, cornerGridLayer])

/-- The initial physical diagonal entry is the bottom-row occupation
monomial times its actual site and edge scalar weight. -/
theorem physicalScanInitial_eq_bottom_monomial (hN : 0 < N)
    (site : V N → Bool → K) (edge : V N → V N → Bool → Bool → K) (row : Bits N) :
    ∃ d : K, physicalScanInitial site edge row = C d * monomial (physicalBottomExponent hN row) 1 := by
  classical
  let d : K := (∏ i : Fin N, site (physicalBottomEmbedding hN i) (row i)) *
    ∏ e ∈ finiteCornerVisitedEdges N (cornerBottomCut N),
      edge e.1 e.2 (layerRead row e.1) (layerRead row e.2)
  refine ⟨d,?_⟩
  unfold physicalScanInitial
  change (∏ v ∈ finiteCornerVisited N (cornerBottomCut N),
    CornerSeparated.siteActivity v (site v (layerRead row v)) (layerRead row v)) *
    (∏ e ∈ finiteCornerVisitedEdges N (cornerBottomCut N),
      C (edge e.1 e.2 (layerRead row e.1) (layerRead row e.2))) = _
  rw [finiteCornerVisited_bottom_eq hN, Finset.prod_map, ← map_prod]
  simp only [CornerSeparated.siteActivity, layerRead_bottom, Finset.prod_mul_distrib,
    ← map_prod, d, map_mul, physicalBottomExponent, monomial_sum_one]
  have he : ∀ i : Fin N, (X (physicalBottomEmbedding hN i) : MvPolynomial (V N) K) ^
      (if row i then 1 else 0) =
      monomial (Finsupp.single (physicalBottomEmbedding hN i) (bitOccupation (row i))) 1 := by
    intro i
    cases hr : row i <;> simp [hr, bitOccupation, X]
  simp_rw [he]
  ring

end CornerActualScan
end IsingInAField
