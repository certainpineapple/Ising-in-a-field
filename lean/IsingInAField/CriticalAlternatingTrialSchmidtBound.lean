import IsingInAField.CriticalMPSLocalRotation

open Matrix
open scoped BigOperators ComplexOrder
namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalPhysicalAlternatingTensors {D L : ℕ}
    (A : Bool → Matrix (Fin D) (Fin D) ℂ) : Fin L → Bool → Matrix (Fin D) (Fin D) ℂ :=
  fun i b => if i.val % 2=0 then A b else (A b)ᴴ

/-- This is the original trial, in the actual physical site order.
Only its local tensors were separated before rotating both vectors. -/
theorem criticalPhysicalAlternatingTensors_eq_trial {D k : ℕ}
    (A : Bool → Matrix (Fin D) (Fin D) ℂ) :
    criticalSiteProductTrial (criticalPhysicalAlternatingTensors (L:=2*k) A) =
      criticalAlternatingTrial A k := rfl

private theorem criticalActualTraceTrial_norm_le {D L k : ℕ} [NeZero D]
    (A : Bool → Matrix (Fin D) (Fin D) ℂ) (hA : criticalTrialE_singularNorm A=1)
    (hL : L=2*(k+1)) :
    let v := criticalSiteProductTrial (criticalPhysicalAlternatingTensors (L:=L) A)
    (dotProduct (star v) v).re ≤ (D : ℝ)^2 := by
  subst L
  dsimp only
  rw [criticalPhysicalAlternatingTensors_eq_trial]
  have he (v : Bits (2*(k+1)) → ℂ) :
      (dotProduct (star v) v).re = ∑ i, Complex.normSq (v i) := by
    unfold dotProduct
    simp only [Complex.re_sum, Pi.star_apply]
    apply Finset.sum_congr rfl
    intro i _
    simp [Complex.normSq_apply,Complex.star_def,Complex.mul_re]
  rw [he]
  exact (criticalAlternatingTrial_normSq_bounds A hA k).2

/-- First inequality in revised E23 L248, with the physical normalized
alternating trial and the actual fermionic equal-arc entropy of the target. -/
theorem criticalAlternatingTrial_equalArc_overlap_le {m n D : ℕ} [NeZero D]
    (hm : 0<m) (hn : 0<n) (A : Bool → Matrix (Fin D) (Fin D) ℂ)
    (hA : criticalTrialE_singularNorm A=1)
    (w : Bits (m*n+m*n) → ℂ) (hw : dotProduct (star w) w = 1)
    {α : ℝ} (hα : 1<α) :
    let σ := (criticalEqualArcOldOrder m n).symm
    let w' := (physicalRotationComplex (m*n+m*n))ᴴ.mulVec w
    let v := criticalSiteProductTrial (criticalPhysicalAlternatingTensors (L:=m*n+m*n) A)
    Complex.normSq (dotProduct (star w) v) ≤
      (D : ℝ)^2 * Real.exp (((α-1)/α) *
        (2*(m : ℝ)*Real.log (D : ℝ) + (m : ℝ)*Real.log 2 - criticalPhysicalCutRenyi σ w' α)) := by
  have hmn : 0 < m*n := Nat.mul_pos hm hn
  have hL : m*n+m*n = 2*((m*n-1)+1) := by omega
  exact criticalEqualArc_rotated_siteProduct_overlap_le hm (Nat.pos_of_ne_zero (NeZero.ne D))
    _ w hw (criticalActualTraceTrial_norm_le A hA hL) hα

end CornerActualScan
end IsingInAField
