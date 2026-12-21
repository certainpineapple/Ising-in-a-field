import IsingInAField.CriticalInterfaceApproximation

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- Entrywise integer powers of a factorized matrix have a factorization
indexed by all choices of one intermediary at each occurrence. -/
theorem critical_entrywise_pow_rank {ι κ : Type*} [Fintype ι] [Fintype κ] {d : ℕ}
    (U : Matrix ι (Fin d) ℝ) (V : Matrix (Fin d) κ ℝ) (p : ℕ) :
    (Matrix.of fun i j => ((U*V) i j)^p).rank ≤ d^p := by
  classical
  let A : Matrix ι (Fin p → Fin d) ℝ := Matrix.of fun i f => ∏ k, U i (f k)
  let B : Matrix (Fin p → Fin d) κ ℝ := Matrix.of fun f j => ∏ k, V (f k) j
  have h : (Matrix.of fun i j => ((U*V) i j)^p) = A*B := by
    ext i j
    rw [Matrix.of_apply,Matrix.mul_apply,Matrix.mul_apply]
    simp only [A,B,Matrix.of_apply]
    simp_rw [← Finset.prod_mul_distrib]
    simpa using (Fintype.prod_sum (fun (_ : Fin p) (l : Fin d) => U i l*V l j))
  rw [h]
  exact (Matrix.rank_mul_le_left A B).trans (by simpa [Fintype.card_fun] using A.rank_le_card_width)

/-- Integer powers inherit a relative geometric approximation error
when both entries are bounded by a fixed multiple of the target. -/
theorem critical_pow_error {x y ε : ℝ} (hx : 0 ≤ x) (hy : |y| ≤ 2*x)
    (he : |x-y| ≤ ε*x) (p : ℕ) :
    |x^p-y^p| ≤ (p : ℝ)*2^p*ε*x^p := by
  have hεx : 0 ≤ ε*x := (abs_nonneg _).trans he
  induction p with
  | zero => simp
  | succ p hp =>
    have h := abs_sub_le ((x^p-y^p)*x) (-y^p*(x-y)) 0
    calc
      _ = |(x^p-y^p)*x + y^p*(x-y)| := by rw [pow_succ,pow_succ]; congr 1; ring
      _ ≤ |(x^p-y^p)*x| + |y^p*(x-y)| := abs_add_le _ _
      _ ≤ ((p : ℝ)*2^p*ε*x^p)*x + (2*x)^p*(ε*x) := by
        rw [abs_mul,abs_of_nonneg hx,abs_mul,abs_pow]
        exact add_le_add (mul_le_mul_of_nonneg_right hp hx)
          (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hy _) he (abs_nonneg _) (pow_nonneg (by positivity) _))
      _ = ((p : ℝ)+1)*2^p*ε*x^(p+1) := by rw [mul_pow,pow_succ]; ring
      _ ≤ _ := by
        rw [Nat.cast_succ,pow_succ (2:ℝ)]
        have hh : 0 ≤ ((p : ℝ)+1)*2^p*x^p*(ε*x) := by positivity
        rw [pow_succ x]
        nlinarith

end CornerActualScan
end IsingInAField
