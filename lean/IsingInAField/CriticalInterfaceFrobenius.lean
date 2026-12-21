import IsingInAField.CriticalInterfaceApproximation
import IsingInAField.CriticalSingularRankApproximation

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem critical_shifted_inverse_square_sum {a : ℝ} (ha : 1 < a) (n : ℕ) :
    (∑ j : Fin n, 1/(a+j.val)^2) ≤ 1/(a-1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => 1/(a+j)^2)]
  have hh (j : ℕ) : 1/(a+j)^2 ≤ 1/(a+j-1)-1/(a+j) := by
    have hp : 0 < a+(j : ℝ) := by linarith [show (0:ℝ) ≤ j by positivity]
    have hq : 0 < a+(j : ℝ)-1 := by linarith [show (0:ℝ) ≤ j by positivity]
    rw [show 1/(a+(j : ℝ)-1)-1/(a+j) = 1/((a+j-1)*(a+j)) by
      field_simp [hp.ne',hq.ne']]
    apply one_div_le_one_div_of_le (mul_pos hq hp)
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (by linarith) hp.le
  have ht (n : ℕ) :
      (∑ j ∈ Finset.range n, (1/(a+j-1)-1/(a+j))) = 1/(a-1)-1/(a+n-1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,ih]
      push_cast
      rw [show a+((n : ℝ)+1)-1=a+n by ring]
      ring
  have hs := Finset.sum_le_sum fun j (_ : j ∈ Finset.range n) => hh j
  rw [ht] at hs
  apply hs.trans
  linarith [show 0 ≤ 1/(a+(n : ℝ)-1) by
    exact one_div_nonneg.mpr (by linarith [show (0:ℝ) ≤ n by positivity])]

/-- A distant rectangular portion of a Hilbert interface has a
geometric rank approximation with a uniform Frobenius error whenever
the number of rows is controlled by the nearest denominator. -/
theorem criticalInterfaceRectangle_frobenius {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ)
    (c : ℝ) (d : ℕ) {q a : ℝ} (ha : 1 < a) (hq : 0 ≤ q)
    (hL : ∀ i j, a+j.val ≤ x i+y j) (hC : ∀ j, 0 < c+y j)
    (hR : ∀ i j, |c-x i| ≤ q*(c+y j)) :
    let H : Matrix (Fin m) (Fin n) ℝ := Matrix.of fun i j => 1/(Real.pi*(x i+y j))
    let B := criticalInterfaceRectangleApproximation x y c d
    (∑ i, ∑ j, ((H-B) i j)^2) ≤
      ((q^d)/Real.pi)^2 * (m : ℝ)/(a-1) := by
  dsimp only
  have hE (i : Fin m) (j : Fin n) :
      (((Matrix.of fun i j => 1/(Real.pi*(x i+y j))) -
          criticalInterfaceRectangleApproximation x y c d) i j)^2 ≤
        (q^d/Real.pi)^2 * (1/(a+j.val)^2) := by
    have hA : 0 < a+(j.val : ℝ) := by linarith [show (0:ℝ) ≤ j.val by positivity]
    have hX := hA.trans_le (hL i j)
    rw [Matrix.sub_apply,Matrix.of_apply,← sq_abs]
    calc
      _ ≤ (q^d*(1/(Real.pi*(x i+y j))))^2 :=
        pow_le_pow_left₀ (abs_nonneg _)
          (criticalInterfaceRectangleApproximation_entry x y c d i j hX (hC j) (hR i j)) _
      _ = (q^d/Real.pi)^2*(1/(x i+y j)^2) := by
        rw [show 1/(Real.pi*(x i+y j)) =
          (1/Real.pi)*(1/(x i+y j)) from (one_div_mul_one_div _ _).symm]
        rw [← mul_assoc,mul_pow]
        simp [div_eq_mul_inv,inv_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (sq_pos_of_pos hA) (pow_le_pow_left₀ hA.le (hL i j) _))
        (sq_nonneg _)
  calc
    _ ≤ ∑ _ : Fin m, ∑ j : Fin n, (q^d/Real.pi)^2*(1/(a+j.val)^2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hE i j
    _ = (q^d/Real.pi)^2*(m : ℝ)*∑ j : Fin n, 1/(a+j.val)^2 := by
      simp [← Finset.mul_sum]
      ring
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left
        (by simpa [one_div] using critical_shifted_inverse_square_sum ha n) (by positivity)

end CornerActualScan
end IsingInAField
