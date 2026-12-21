import IsingInAField.CriticalEqualArcSchmidtOverlap
import IsingInAField.CriticalPeriodicLocalTrace

open Matrix
open scoped BigOperators ComplexOrder
namespace IsingInAField
namespace CornerActualScan

/-- Pulling the physical local change of basis into the virtual tensors
leaves the bond dimension unchanged. -/
noncomputable def criticalMPS_rotateTensors {L D : ℕ}
    (U : Fin L → Bool → Matrix (Fin D) (Fin D) ℂ) :
    Fin L → Bool → Matrix (Fin D) (Fin D) ℂ :=
  fun i b => ∑ s : Bool,
    (criticalBitRotation (Real.exp (-2*criticalSquareCoupling)) s b : ℂ) • U i s

theorem criticalMPS_rotation_eq_siteProduct {L D : ℕ}
    (U : Fin L → Bool → Matrix (Fin D) (Fin D) ℂ) :
    (physicalRotationComplex L)ᴴ.mulVec (criticalSiteProductTrial U) =
      criticalSiteProductTrial (criticalMPS_rotateTensors U) := by
  classical
  funext b
  unfold criticalSiteProductTrial criticalMPS_rotateTensors
  rw [scanMatrixProduct_sum_choices,Matrix.trace_sum]
  simp_rw [scanMatrixProduct_scalar,Matrix.trace_smul,smul_eq_mul]
  change (∑ a : Bits L,
    star (((∏ i, criticalBitRotation (Real.exp (-2*criticalSquareCoupling)) (a i) (b i)) : ℝ) : ℂ) *
      Matrix.trace (scanMatrixProduct L (fun i => U i (a i)))) = _
  simp only [Complex.star_def,Complex.conj_ofReal]
  simp only [Complex.ofReal_prod]

theorem criticalEqualArc_rotated_siteProduct_overlap_le {m n D : ℕ}
    (hm : 0<m) (hD : 0<D) (U : Fin (m*n+m*n) → Bool → Matrix (Fin D) (Fin D) ℂ)
    (w : Bits (m*n+m*n) → ℂ) (hw : dotProduct (star w) w = 1)
    (hU : (dotProduct (star (criticalSiteProductTrial U)) (criticalSiteProductTrial U)).re ≤ (D : ℝ)^2)
    {α : ℝ} (hα : 1<α) :
    let σ := (criticalEqualArcOldOrder m n).symm
    let w' := (physicalRotationComplex (m*n+m*n))ᴴ.mulVec w
    Complex.normSq (dotProduct (star w) (criticalSiteProductTrial U)) ≤
      (D : ℝ)^2 * Real.exp (((α-1)/α) *
        (2*(m : ℝ)*Real.log (D : ℝ) + (m : ℝ)*Real.log 2 - criticalPhysicalCutRenyi σ w' α)) := by
  let L := m*n+m*n
  let R := physicalRotationComplex L
  have hR : Rᴴ*R=1 := physicalRotation_isUnitary _
  have hR' : (Rᴴ)ᴴ * Rᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact Matrix.mul_eq_one_comm.mp hR
  have hdot := criticalUnitary_dot_preserve Rᴴ hR'
  have hw' := (hdot w w).trans hw
  have hV := hdot (criticalSiteProductTrial U) (criticalSiteProductTrial U)
  rw [criticalMPS_rotation_eq_siteProduct] at hV
  have hNorm : (dotProduct (star (criticalSiteProductTrial (criticalMPS_rotateTensors U)))
      (criticalSiteProductTrial (criticalMPS_rotateTensors U))).re ≤ (D : ℝ)^2 :=
    (le_of_eq (congrArg Complex.re hV)).trans hU
  have hh := criticalEqualArc_schmidt_overlap_le hm hD (criticalMPS_rotateTensors U) _ hw' hNorm hα
  have hov := hdot w (criticalSiteProductTrial U)
  rw [criticalMPS_rotation_eq_siteProduct] at hov
  dsimp only at hh ⊢
  exact (le_of_eq (congrArg Complex.normSq hov.symm)).trans hh

end CornerActualScan
end IsingInAField
