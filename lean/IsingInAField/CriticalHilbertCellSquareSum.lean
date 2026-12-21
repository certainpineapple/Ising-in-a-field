import IsingInAField.CriticalHilbertCellKernel
import Mathlib.NumberTheory.ZetaValues

open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- The cellwise square errors have a uniformly summable majorant, even
when the representative points vary independently in each cell. -/
theorem criticalHilbertCorner_cell_square_sum (n : ℕ) (x y : Fin n → Fin n → ℝ)
    (hx : ∀ i j, (i.val : ℝ)+1/2 ≤ x i j ∧ x i j ≤ (i.val : ℝ)+3/2)
    (hy : ∀ i j, (j.val : ℝ)+1/2 ≤ y i j ∧ y i j ≤ (j.val : ℝ)+3/2) :
    (∑ i, ∑ j, (criticalHilbertCorner n i j - 1/(Real.pi*(x i j+y i j)))^2) ≤
      (2/Real.pi)^2 * (Real.pi^2/6)^2 := by
  let w (k : ℕ) := (1 : ℝ)/((k : ℝ)+1)^2
  have hw (k : ℕ) : 0 ≤ w k := by unfold w; positivity
  let z (k : ℕ) := (1 : ℝ)/(k : ℝ)^2
  have hz : Summable z := hasSum_zeta_two.summable
  have hs : Summable w := by
    have hs' := (summable_nat_add_iff (f := z) 1).2 hz
    simpa only [z,w,Nat.cast_add,Nat.cast_one] using hs'
  have ht : ∑' k, w k = Real.pi^2/6 := by
    have he := hz.sum_add_tsum_nat_add 1
    have hzval : ∑' k, z k = Real.pi^2/6 := hasSum_zeta_two.tsum_eq
    rw [hzval] at he
    simpa [z,w,Nat.cast_add] using he
  have hsum : (∑ i : Fin n, w i.val) ≤ Real.pi^2/6 := by
    rw [Fin.sum_univ_eq_sum_range,← ht]
    exact hs.sum_le_tsum _ (fun k _ => hw k)
  have he (i j : Fin n) :
      (criticalHilbertCorner n i j - 1/(Real.pi*(x i j+y i j)))^2 ≤
        (2/Real.pi)^2 * (w i.val*w j.val) := by
    let a : ℝ := (i.val : ℝ)+j.val+1
    let p : ℝ := i.val+1
    let q : ℝ := j.val+1
    have hp : 0 < p := by unfold p; positivity
    have hq : 0 < q := by unfold q; positivity
    have ha : 0 < a := by unfold a; positivity
    have hpa : p ≤ a := by
      unfold p a
      have : 0 ≤ (j.val : ℝ) := by positivity
      linarith
    have hqa : q ≤ a := by
      unfold q a
      have : 0 ≤ (i.val : ℝ) := by positivity
      linarith
    have hprod : p*q ≤ a^2 := by
      rw [pow_two]
      exact mul_le_mul hpa hqa hq.le ha.le
    have hden : p^2*q^2 ≤ (a^2)^2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hp.le hq.le) hprod _
    have hcell := criticalHilbertCorner_cell_error i j (x i j) (y i j)
      (hx i j).1 (hx i j).2 (hy i j).1 (hy i j).2
    calc
      _ = |criticalHilbertCorner n i j - 1/(Real.pi*(x i j+y i j))|^2 := (sq_abs _).symm
      _ ≤ (2/(Real.pi*a^2))^2 := pow_le_pow_left₀ (abs_nonneg _) hcell _
      _ = (2/Real.pi)^2 * (1/(a^2)^2) := by ring
      _ ≤ (2/Real.pi)^2 * (1/(p^2*q^2)) :=
        mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hden) (sq_nonneg _)
      _ = _ := by change _ = (2/Real.pi)^2 * ((1/p^2)*(1/q^2)); ring
  calc
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, (2/Real.pi)^2 * (w i.val*w j.val) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => he i j
    _ = (2/Real.pi)^2 * (∑ i : Fin n, w i.val)^2 := by
      simp_rw [← Finset.mul_sum,← Finset.sum_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hw i.val) hsum _) (sq_nonneg _)

end CornerActualScan
end IsingInAField
