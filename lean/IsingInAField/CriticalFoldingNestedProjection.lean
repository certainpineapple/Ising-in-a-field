import Mathlib.Analysis.InnerProductSpace.Projection

open scoped ComplexOrder InnerProductSpace BigOperators
namespace IsingInAField
namespace CornerActualScan

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem folding_proj_inner {K : Submodule ℂ E} [K.HasOrthogonalProjection]
    (x : E) (z : K) : ⟪x,z.val⟫_ℂ = ⟪(K.orthogonalProjection x).val,z.val⟫_ℂ := by
  have h := K.orthogonalProjection_inner_eq_zero x z z.property
  rwa [inner_sub_left, sub_eq_zero] at h

/-- Projection onto a smaller subspace after a larger one has the same
result as projecting directly onto the smaller one. -/
theorem criticalFolding_nested_projection {K H : Submodule ℂ E}
    [K.HasOrthogonalProjection] [H.HasOrthogonalProjection] (hKH : K ≤ H) (x : E) :
    (K.orthogonalProjection ((H.orthogonalProjection x).val)).val =
      (K.orthogonalProjection x).val := by
  apply K.eq_orthogonalProjection_of_mem_of_inner_eq_zero
  · exact (K.orthogonalProjection x).property
  · intro z hz
    rw [inner_sub_left]
    rw [← folding_proj_inner x (⟨z,hKH hz⟩ : H), folding_proj_inner x (⟨z,hz⟩ : K)]
    exact sub_self _

/-- An original-state approximant suffices: project it to the previous larger
support, then require the new smaller support to contain that projection.
The squared loss at the smaller support is no worse than the original error. -/
theorem criticalFolding_nested_projection_loss {K H : Submodule ℂ E}
    [K.HasOrthogonalProjection] [H.HasOrthogonalProjection] (hKH : K ≤ H)
    (x a : E) (ha : (H.orthogonalProjection a).val ∈ K) :
    ‖(H.orthogonalProjection x).val‖^2-‖(K.orthogonalProjection x).val‖^2 ≤ ‖x-a‖^2 := by
  let y := (H.orthogonalProjection x).val
  let z := (K.orthogonalProjection x).val
  have hiz : ⟪y,z⟫_ℂ = ⟪z,z⟫_ℂ := by
    rw [← folding_proj_inner x (⟨z,hKH (K.orthogonalProjection x).property⟩ : H)]
    exact folding_proj_inner x (K.orthogonalProjection x)
  have hPy : (K.orthogonalProjection y).val = z :=
    criticalFolding_nested_projection hKH x
  have hmin : ‖y-z‖ ≤ ‖y-(H.orthogonalProjection a).val‖ := by
    rw [← hPy, Submodule.orthogonalProjection_minimal]
    exact ciInf_le ⟨0, Set.forall_mem_range.mpr (fun _ => norm_nonneg _)⟩ (⟨_,ha⟩ : K)
  have hcontract : ‖y-(H.orthogonalProjection a).val‖ ≤ ‖x-a‖ := by
    change ‖((H.orthogonalProjection x-H.orthogonalProjection a) : H)‖ ≤ _
    rw [← map_sub]
    exact (H.orthogonalProjection.le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) H.orthogonalProjection_norm_le)
  calc
    _ = ‖y-z‖^2 := by
      rw [@norm_sub_sq ℂ,hiz,← @norm_sq_eq_re_inner ℂ]
      ring
    _ ≤ ‖x-a‖^2 := pow_le_pow_left₀ (norm_nonneg _) (hmin.trans hcontract) 2

end CornerActualScan
end IsingInAField
