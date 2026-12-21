import IsingInAField.CriticalSchmidtSupportBound
import Mathlib.Analysis.CStarAlgebra.Matrix

open Matrix
open scoped BigOperators Matrix.L2OpNorm
namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalFoldingFrobSq {I J : Type*} [Fintype I] [Fintype J]
    (X : Matrix I J ℂ) : ℝ := ∑ i, ∑ j, Complex.normSq (X i j)

theorem criticalFolding_frobSq_mul {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J ℂ) (B : Matrix J K ℂ) :
    criticalFoldingFrobSq (A*B) ≤ ‖A‖^2 * criticalFoldingFrobSq B := by
  unfold criticalFoldingFrobSq
  rw [Finset.sum_comm,Finset.sum_comm (s:=Finset.univ (α:=J)) (t:=Finset.univ (α:=K))]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  let x := (EuclideanSpace.equiv J ℂ).symm (fun j => B j k)
  let y := (EuclideanSpace.equiv I ℂ).symm (fun i => (A*B) i k)
  have hh : ‖y‖ ≤ ‖A‖*‖x‖ := Matrix.l2_opNorm_mulVec A x
  have h2 := pow_le_pow_left₀ (norm_nonneg y) hh 2
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2] at h2
  simpa only [x,y,Complex.sq_norm] using h2

/-- Frobenius Cauchy--Schwarz after summing the horizontal seam, followed
by the operator norm for the entire middle product. No auxiliary factor
of two is introduced by the horizontal trace. -/
theorem criticalFolding_trace_normSq_le {H I J : Type*}
    [Fintype H] [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (U : Matrix H I ℂ) (B : Matrix I J ℂ) (V : Matrix J H ℂ) :
    Complex.normSq (Matrix.trace (U*B*V)) ≤
      criticalFoldingFrobSq U * (‖B‖^2 * criticalFoldingFrobSq V) := by
  classical
  rw [Matrix.mul_assoc]
  have hCS := criticalSchmidt_overlap_of_support
    (fun h i => star (U h i)) (fun h i => (B*V) i h)
    (Finset.univ : Finset H) (by simp)
  change Complex.normSq (∑ h, ∑ i, star (star (U h i))*(B*V) i h) ≤ _ at hCS
  simp only [star_star] at hCS
  simp only [Complex.star_def,Complex.normSq_conj] at hCS
  have htrace : Matrix.trace (U*(B*V)) = ∑ h, ∑ i, U h i*(B*V) i h := rfl
  rw [htrace]
  have hswap : (∑ h : H, ∑ i : I, Complex.normSq ((B*V) i h)) =
      criticalFoldingFrobSq (B*V) := Finset.sum_comm
  rw [hswap] at hCS
  apply hCS.trans
  exact mul_le_mul_of_nonneg_left (criticalFolding_frobSq_mul B V)
    (Finset.sum_nonneg fun h _ => Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (U h i))

end CornerActualScan
end IsingInAField
