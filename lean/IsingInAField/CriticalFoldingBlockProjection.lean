import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.Data.Fintype.BigOperators

open scoped BigOperators InnerProductSpace
namespace IsingInAField
namespace CornerActualScan

/-- Extract a column from a finite bipartite vector in Euclidean metric. -/
def criticalFoldingEuclideanColumn {X Y : Type*} [Fintype X] [Fintype Y] (j : Y) :
    EuclideanSpace ℂ (X×Y) →ₗ[ℂ] EuclideanSpace ℂ X :=
  { toFun := fun v => fun i => v (i,j)
    map_add' := by intros; rfl
    map_smul' := by intros; rfl }

noncomputable def criticalFoldingBlockSupport {X Y : Type*} [Fintype X] [Fintype Y]
    (K : Submodule ℂ (EuclideanSpace ℂ X)) : Submodule ℂ (EuclideanSpace ℂ (X×Y)) :=
  ⨅ j : Y, K.comap (criticalFoldingEuclideanColumn j)

theorem criticalFoldingBlockSupport_mem {X Y : Type*} [Fintype X] [Fintype Y]
    (K : Submodule ℂ (EuclideanSpace ℂ X)) (v : EuclideanSpace ℂ (X×Y)) :
    v ∈ criticalFoldingBlockSupport (Y:=Y) K ↔
      ∀ j, (criticalFoldingEuclideanColumn j) v ∈ K := by
  simp only [criticalFoldingBlockSupport,Submodule.mem_iInf,Submodule.mem_comap]

/-- The whole-state projection onto a left support acts separately on
each right column. The proof uses Euclidean inner products, not the
sup norm on ordinary functions. -/
theorem criticalFolding_block_projection
    {X Y : Type*} [Fintype X] [Fintype Y]
    (K : Submodule ℂ (EuclideanSpace ℂ X)) [K.HasOrthogonalProjection]
    [(criticalFoldingBlockSupport (Y:=Y) K).HasOrthogonalProjection]
    (v : EuclideanSpace ℂ (X×Y)) (j : Y) :
    criticalFoldingEuclideanColumn j
      ((criticalFoldingBlockSupport (Y:=Y) K).orthogonalProjection v).val =
        (K.orthogonalProjection (criticalFoldingEuclideanColumn j v)).val := by
  classical
  let C := criticalFoldingEuclideanColumn (X:=X) (Y:=Y)
  let u : EuclideanSpace ℂ (X×Y) := fun p => (K.orthogonalProjection (C p.2 v)).val p.1
  have hu : u ∈ criticalFoldingBlockSupport (Y:=Y) K := by
    apply (criticalFoldingBlockSupport_mem K u).2
    intro j'
    exact (K.orthogonalProjection (C j' v)).property
  have he : ((criticalFoldingBlockSupport (Y:=Y) K).orthogonalProjection v).val=u := by
    apply Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero hu
    intro w hw
    rw [PiLp.inner_apply,Fintype.sum_prod_type,Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j' _
    have hh := K.orthogonalProjection_inner_eq_zero (C j' v) (C j' w)
      ((criticalFoldingBlockSupport_mem K w).1 hw j')
    rw [PiLp.inner_apply] at hh
    exact hh
  rw [he]
  rfl

end CornerActualScan
end IsingInAField
