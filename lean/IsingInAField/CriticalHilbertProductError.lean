import IsingInAField.CriticalHilbertCellKernel

open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- Dominate the difference between products of two nonnegative kernels
by replacing each factor in turn by its error majorant. -/
theorem critical_product_diff_le {ι : Type*} [DecidableEq ι]
    (a b e : ι → ℝ) (hb : ∀ i, 0 ≤ b i) (hba : ∀ i, b i ≤ a i)
    (he : ∀ i, a i-b i ≤ e i) (s : Finset ι) :
    (∏ i ∈ s, a i) - (∏ i ∈ s, b i) ≤
      ∑ r ∈ s, ∏ i ∈ s, if i = r then e i else a i := by
  have ha (i : ι) := (hb i).trans (hba i)
  have he₀ (i : ι) := (sub_nonneg.mpr (hba i)).trans (he i)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi,Finset.sum_insert hi]
    simp_rw [Finset.prod_insert hi]
    have hp : (∏ j ∈ s, if j = i then e j else a j) = ∏ j ∈ s, a j := by
      apply Finset.prod_congr rfl
      intro j hj
      rw [if_neg (show j ≠ i by intro h; subst j; exact hi hj)]
    have hterm (r : ι) (hr : r ∈ s) : ¬i = r := by
      intro h
      exact hi (h.symm ▸ hr)
    simp only [if_true,hp]
    rw [show (∑ r ∈ s, (if i = r then e i else a i) *
        (∏ j ∈ s, if j = r then e j else a j)) =
        a i * (∑ r ∈ s, ∏ j ∈ s, if j = r then e j else a j) by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r hr => by rw [if_neg (hterm r hr)]]
    have hsum : 0 ≤ ∑ r ∈ s, ∏ j ∈ s, if j = r then e j else a j :=
      Finset.sum_nonneg fun r _ => Finset.prod_nonneg fun j _ =>
        ite_nonneg (he₀ j) (ha j)
    calc
      _ = (a i-b i)*(∏ j ∈ s,a j)+b i*((∏ j ∈ s,a j)-(∏ j ∈ s,b j)) := by ring
      _ ≤ e i*(∏ j ∈ s,a j)+b i*(∑ r ∈ s,∏ j ∈ s, if j=r then e j else a j) :=
        add_le_add (mul_le_mul_of_nonneg_right (he i) (Finset.prod_nonneg fun j _ => ha j))
          (mul_le_mul_of_nonneg_left ih (hb i))
      _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_right (hba i) hsum) _

theorem criticalHilbertCorner_cell_rankOne_error {n : ℕ} (i j : Fin n) (x y : ℝ)
    (hx : (i.val : ℝ)+1/2 ≤ x) (hx' : x ≤ (i.val : ℝ)+3/2)
    (hy : (j.val : ℝ)+1/2 ≤ y) (hy' : y ≤ (j.val : ℝ)+3/2) :
    criticalHilbertCorner n i j - 1/(Real.pi*(x+y)) ≤
      (2/Real.pi) * (1/((i.val : ℝ)+1)) * (1/((j.val : ℝ)+1)) := by
  let a : ℝ := (i.val : ℝ)+j.val+1
  let p : ℝ := (i.val : ℝ)+1
  let q : ℝ := (j.val : ℝ)+1
  have h₁ : p ≤ a := by dsimp [p,a]; linarith [show 0 ≤ (j.val : ℝ) by positivity]
  have h₂ : q ≤ a := by dsimp [q,a]; linarith [show 0 ≤ (i.val : ℝ) by positivity]
  have hp : 0 < p := by dsimp [p]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have ha : 0 < a := hp.trans_le h₁
  have hprod : p*q ≤ a^2 := by
    rw [pow_two]
    exact mul_le_mul h₁ h₂ hq.le ha.le
  calc
    _ ≤ |criticalHilbertCorner n i j - 1/(Real.pi*(x+y))| := le_abs_self _
    _ ≤ 2/(Real.pi*a^2) := criticalHilbertCorner_cell_error i j x y hx hx' hy hy'
    _ = (2/Real.pi)*(1/a^2) := by ring
    _ ≤ (2/Real.pi)*(1/(p*q)) :=
      mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (mul_pos hp hq) hprod) (by positivity)
    _ = _ := by change _ = (2/Real.pi)*(1/p)*(1/q); ring

end CornerActualScan
end IsingInAField
