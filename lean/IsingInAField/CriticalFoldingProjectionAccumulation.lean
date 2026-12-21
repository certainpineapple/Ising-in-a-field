import IsingInAField.CriticalFoldingNestedProjection
import Mathlib.Tactic

open scoped InnerProductSpace BigOperators
namespace IsingInAField
namespace CornerActualScan

/-- A chain of nested orthogonal losses costs the sum of squared losses,
not the square of the sum of the distances. -/
theorem criticalFolding_projection_loss_telescopes (N : ℕ)
    (p : ℕ → ℝ) (t : ℝ) (h : ∀ i < N, p i-p (i+1) ≤ t) :
    p 0-p N ≤ (N : ℝ)*t := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h₁ := ih (fun i hi => h i (by omega))
    have h₂ := h N (by omega)
    push_cast
    linarith

/-- Normalizing the last orthogonal projection converts its retained mass
to the square of its overlap with the original vector. -/
theorem criticalFolding_projection_normalized_overlap
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (K : Submodule ℂ E) [K.HasOrthogonalProjection] (x : E)
    (h : 0<‖(K.orthogonalProjection x).val‖) :
    let z := (K.orthogonalProjection x).val
    let φ : E := ((‖z‖⁻¹ : ℝ) : ℂ) • z
    ‖φ‖ = 1 ∧ ‖⟪x,φ⟫_ℂ‖^2 = ‖z‖^2 ∧ φ ∈ K := by
  dsimp only
  let z := (K.orthogonalProjection x).val
  change ‖((‖z‖⁻¹ : ℝ) : ℂ) • z‖ = 1 ∧
    ‖⟪x, ((‖z‖⁻¹ : ℝ) : ℂ) • z⟫_ℂ‖^2 = ‖z‖^2 ∧
    (((‖z‖⁻¹ : ℝ) : ℂ) • z) ∈ K
  have hz : z ∈ K := (K.orthogonalProjection x).property
  have hinner : ⟪x,z⟫_ℂ = (‖z‖^2 : ℝ) := by
    have hz' := K.orthogonalProjection_inner_eq_zero x z hz
    rw [inner_sub_left,sub_eq_zero] at hz'
    rw [hz',inner_self_eq_norm_sq_to_K]
    norm_cast
  have hinv : 0 ≤ ‖z‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  refine ⟨?_,?_,K.smul_mem _ hz⟩
  · rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hinv,inv_mul_cancel₀ h.ne']
  · rw [inner_smul_right,hinner,norm_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hinv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    rw [show ‖z‖⁻¹*‖z‖^2=‖z‖ by rw [pow_two,← mul_assoc,inv_mul_cancel₀ h.ne',one_mul]]

end CornerActualScan
end IsingInAField
