import IsingInAField.CriticalFoldingBlockProjection
import IsingInAField.CornerActualScan

open scoped InnerProductSpace
namespace IsingInAField
namespace CornerActualScan

/-- Split a physical bit word at the indicated prefix without changing
the inner product. -/
noncomputable def criticalFoldingWordIso (m n : ℕ) :
    EuclideanSpace ℂ (Bits (m+n)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Bits m×Bits n) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Fin.appendEquiv m n).symm

noncomputable def criticalFoldingPhysicalSupport {m n : ℕ} (K : Submodule ℂ (EuclideanSpace ℂ (Bits m))) :
    Submodule ℂ (EuclideanSpace ℂ (Bits (m+n))) :=
  (criticalFoldingBlockSupport (Y:=Bits n) K).comap (criticalFoldingWordIso m n).toLinearMap

theorem criticalFolding_physical_projection_split
    {m n : ℕ} (K : Submodule ℂ (EuclideanSpace ℂ (Bits m)))
    [K.HasOrthogonalProjection]
    [(criticalFoldingBlockSupport (Y:=Bits n) K).HasOrthogonalProjection]
    [(criticalFoldingPhysicalSupport (m:=m) (n:=n) K).HasOrthogonalProjection]
    (v : EuclideanSpace ℂ (Bits (m+n))) :
    (criticalFoldingWordIso m n)
      ((criticalFoldingPhysicalSupport (m:=m) (n:=n) K).orthogonalProjection v).val =
      ((criticalFoldingBlockSupport (Y:=Bits n) K).orthogonalProjection
        ((criticalFoldingWordIso m n) v)).val := by
  let W := criticalFoldingWordIso m n
  let H := criticalFoldingPhysicalSupport (m:=m) (n:=n) K
  let J := criticalFoldingBlockSupport (Y:=Bits n) K
  let u := (H.orthogonalProjection v).val
  change W u=(J.orthogonalProjection (W v)).val
  symm
  apply J.eq_orthogonalProjection_of_mem_of_inner_eq_zero
  · exact (H.orthogonalProjection v).property
  · intro w hw
    have hz : W.symm w∈H := by
      change W (W.symm w) ∈ J
      simpa using hw
    have he := H.orthogonalProjection_inner_eq_zero v (W.symm w) hz
    have h : ⟪W (v-u), W (W.symm w)⟫_ℂ = 0 := by
      simpa only [W.inner_map_map] using he
    simpa only [map_sub,W.apply_symm_apply] using h

end CornerActualScan
end IsingInAField
