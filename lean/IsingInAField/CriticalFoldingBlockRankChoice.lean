import IsingInAField.CriticalFoldingPhysicalSupportNesting

open Matrix
namespace IsingInAField
namespace CornerActualScan

/-- The next supported subspace is the span of the projected columns
of a rank-D approximation to the original, not the current, state. -/
theorem criticalFolding_block_rank_choice
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (A : Matrix X Y ℂ) (D : ℕ) (hA : A.rank≤D)
    (H : Submodule ℂ (EuclideanSpace ℂ X))
    [H.HasOrthogonalProjection]
    [(criticalFoldingBlockSupport (Y:=Y) H).HasOrthogonalProjection] :
    ∃ K : Submodule ℂ (EuclideanSpace ℂ X), K≤H ∧ Module.finrank ℂ K≤D ∧
      ((criticalFoldingBlockSupport (Y:=Y) H).orthogonalProjection
        (fun p => A p.1 p.2)).val ∈ criticalFoldingBlockSupport (Y:=Y) K := by
  classical
  let e := (EuclideanSpace.equiv X ℂ).toLinearEquiv
  let P : (X→ℂ) →ₗ[ℂ] (X→ℂ) := e.toLinearMap.comp
    (H.subtype.comp (H.orthogonalProjection.toLinearMap.comp e.symm.toLinearMap))
  have hP (v : X→ℂ) : P v ∈ criticalFoldingCoordinateSupport H := by
    exact (criticalFolding_coordinate_mem H _).2 (H.orthogonalProjection (e.symm v)).property
  obtain ⟨J,hJ,hD,hcol⟩ := criticalFolding_projected_approx_support A D hA
    (criticalFoldingCoordinateSupport H) P hP
  let K := J.comap e.toLinearMap
  refine ⟨K,?_,?_,?_⟩
  · intro v hv
    exact (criticalFolding_coordinate_mem H _).1 (hJ hv)
  · have hm : K.map e.toLinearMap = J := Submodule.map_comap_eq_of_surjective e.surjective J
    rw [← hm,LinearEquiv.finrank_map_eq] at hD
    exact hD
  · apply (criticalFoldingBlockSupport_mem K _).2
    intro j
    rw [criticalFolding_block_projection]
    exact hcol j

end CornerActualScan
end IsingInAField
