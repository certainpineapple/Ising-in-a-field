import IsingInAField.CriticalPhaseKernelSplit
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Matrix.Rank

open Matrix
open scoped BigOperators Polynomial

namespace IsingInAField
namespace CornerActualScan

/-- Matrix samples of a polynomial in a row coordinate plus a column
coordinate have rank bounded by the number of polynomial coefficients. -/
theorem critical_polynomial_sample_rank {ι κ : Type*} [Fintype ι] [Fintype κ]
    (p : ℝ[X]) (x : ι → ℝ) (y : κ → ℝ) :
    (Matrix.of fun i j => p.eval (x i+y j)).rank ≤ p.natDegree+1 := by
  let U : Matrix ι (Fin (p.natDegree+1)) ℝ := Matrix.of fun i k => (x i)^k.val
  let V : Matrix (Fin (p.natDegree+1)) κ ℝ :=
    Matrix.of fun k j => (Polynomial.taylor (y j) p).coeff k.val
  have he : (Matrix.of fun i j => p.eval (x i+y j)) = U*V := by
    ext i j
    rw [Matrix.of_apply,Matrix.mul_apply]
    rw [← Polynomial.taylor_eval]
    rw [Polynomial.eval_eq_sum_range' (by rw [Polynomial.natDegree_taylor]; exact Nat.lt_succ_self _)]
    change _ = ∑ k : Fin (p.natDegree+1), (x i)^k.val*((Polynomial.taylor (y j) p).coeff k.val)
    rw [Fin.sum_univ_eq_sum_range (fun k => (x i)^k*((Polynomial.taylor (y j) p).coeff k))]
    simp [mul_comm]
  rw [he]
  exact (Matrix.rank_mul_le_left U V).trans (by simpa using U.rank_le_card_width)

/-- The two endpoint poles in the cosecant contribution. -/
noncomputable def criticalCosecantRegularPart (t : ℝ) : ℝ :=
  1/Real.sin (Real.pi*t)-1/(Real.pi*t)-1/(Real.pi*(1-t))

theorem criticalCosecant_distance_split {L d : ℝ} (hL : 0 < L) :
    1/(L*Real.sin (Real.pi*d/L)) =
      1/(Real.pi*d)+1/(Real.pi*(L-d))+(1/L)*criticalCosecantRegularPart (d/L) := by
  unfold criticalCosecantRegularPart
  rw [show Real.pi*d/L = Real.pi*(d/L) by ring,
    show 1-d/L=(L-d)/L by field_simp]
  simp only [one_div_mul_one_div, mul_sub, add_sub_assoc]
  rw [show L*(Real.pi*(d/L)) = Real.pi*d by field_simp,
    show L*(Real.pi*((L-d)/L)) = Real.pi*(L-d) by field_simp]
  ring

end CornerActualScan
end IsingInAField
