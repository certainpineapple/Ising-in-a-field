import IsingInAField.CriticalHermitianOverlapWeights
import IsingInAField.CriticalHermitianTrialMoments

open Matrix
open scoped ComplexOrder BigOperators
namespace IsingInAField
namespace CornerActualScan

/-- The positive transfer expectation retains at least the selected
unit eigenvector's contribution. -/
theorem criticalFolding_rayleigh_lower {X : Type*} [Fintype X] [DecidableEq X]
    {M : Matrix X X ℂ} (hM : M.PosSemidef) (φ : X → ℂ) (i : X) :
    hM.isHermitian.eigenvalues i *
      Complex.normSq (dotProduct (star (⇑(hM.isHermitian.eigenvectorBasis i) : X→ℂ)) φ) ≤
        (dotProduct (star φ) (M.mulVec φ)).re := by
  have hh := criticalHermitianMoment_eq_spectral hM.isHermitian φ 1
  simp only [pow_one,criticalSpectralMoment] at hh
  have he : (dotProduct (star φ) (M.mulVec φ)).re =
      ∑ j, criticalHermitianWeights hM.isHermitian φ j*hM.isHermitian.eigenvalues j := by
    exact congrArg Complex.re hh
  rw [he]
  change hM.isHermitian.eigenvalues i * Complex.normSq (∑ j,
    star ((hM.isHermitian.eigenvectorBasis i) j)*φ j) ≤ _
  rw [← criticalHermitianWeights_eq_overlap,mul_comm]
  exact Finset.single_le_sum (fun j _ =>
    mul_nonneg (criticalHermitianWeights_nonneg hM.isHermitian φ j) (hM.eigenvalues_nonneg j))
    (Finset.mem_univ i)

/-- The upper Rayleigh estimate for the folded endpoint vector. -/
theorem criticalFolding_rayleigh_upper {X : Type*} [Fintype X] [DecidableEq X]
    {M : Matrix X X ℂ} (hM : M.IsHermitian) (φ : X → ℂ) (r : ℝ)
    (h : ∀ j, hM.eigenvalues j≤r) :
    (dotProduct (star φ) (M.mulVec φ)).re ≤ r*(∑ i, Complex.normSq (φ i)) := by
  have hh := criticalHermitianMoment_eq_spectral hM φ 1
  simp only [pow_one,criticalSpectralMoment] at hh
  have he : (dotProduct (star φ) (M.mulVec φ)).re =
      ∑ j, criticalHermitianWeights hM φ j*hM.eigenvalues j := by
    exact congrArg Complex.re hh
  rw [he,← criticalHermitianWeights_sum hM, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => by
    rw [mul_comm r]
    exact mul_le_mul_of_nonneg_left (h j) (criticalHermitianWeights_nonneg hM φ j)

end CornerActualScan
end IsingInAField
