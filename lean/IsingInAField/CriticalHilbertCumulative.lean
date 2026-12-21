import IsingInAField.CriticalHilbertCycleDensity
import Mathlib.LinearAlgebra.Matrix.Block

open Matrix MeasureTheory
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- From the initial position and successive increments to all positions
of the lifted cycle. -/
noncomputable def criticalHilbertCumulativeMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => if j ≤ i then 1 else 0

noncomputable def criticalHilbertCumulative (m : ℕ) : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
  Matrix.toLin' (criticalHilbertCumulativeMatrix m)

theorem criticalHilbertCumulative_det (m : ℕ) :
    LinearMap.det (criticalHilbertCumulative m) = 1 := by
  unfold criticalHilbertCumulative
  rw [← LinearMap.det_toMatrix',LinearMap.toMatrix'_toLin', Matrix.det_of_lowerTriangular]
  · simp [criticalHilbertCumulativeMatrix]
  · intro i j hij
    change i < j at hij
    simp [criticalHilbertCumulativeMatrix,not_le_of_gt hij]

theorem criticalHilbertCumulative_measurePreserving (m : ℕ) :
    MeasurePreserving (criticalHilbertCumulative m) volume volume := by
  refine ⟨(LinearMap.continuous_on_pi _).measurable,?_⟩
  rw [Real.map_linearMap_volume_pi_eq_smul_volume_pi
    (show LinearMap.det (criticalHilbertCumulative m) ≠ 0 by rw [criticalHilbertCumulative_det]; norm_num),
    criticalHilbertCumulative_det]
  simp

theorem criticalHilbertCumulative_apply (m : ℕ) (x : Fin m → ℝ) (i : Fin m) :
    criticalHilbertCumulative m x i = ∑ j ∈ Finset.univ.filter (fun j : Fin m => j ≤ i), x j := by
  rw [Finset.sum_filter]
  simp [criticalHilbertCumulative,Matrix.toLin'_apply',Matrix.mulVecLin_apply,
    Matrix.mulVec,dotProduct,criticalHilbertCumulativeMatrix,ite_mul]

end CornerActualScan
end IsingInAField
