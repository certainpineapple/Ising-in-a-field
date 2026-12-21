import IsingInAField.CriticalHilbertCorner

open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- Error on a unit cell when the discrete Hilbert kernel is replaced by
the continuous Carleman kernel. -/
theorem criticalHilbertCorner_cell_error {n : ℕ} (i j : Fin n) (x y : ℝ)
    (hx : (i.val : ℝ)+1/2 ≤ x) (hx' : x ≤ (i.val : ℝ)+3/2)
    (hy : (j.val : ℝ)+1/2 ≤ y) (hy' : y ≤ (j.val : ℝ)+3/2) :
    |criticalHilbertCorner n i j - 1/(Real.pi*(x+y))| ≤
      2/(Real.pi*((i.val : ℝ)+j.val+1)^2) := by
  let a : ℝ := (i.val : ℝ)+j.val+1
  have ha : 0 < a := by dsimp [a]; positivity
  have hl : a ≤ x+y := by dsimp [a]; linarith
  have hu : x+y-a ≤ 2 := by dsimp [a]; linarith
  have hb : 0 < x+y := ha.trans_le hl
  have hπ := Real.pi_pos
  change |1/(Real.pi*a) - 1/(Real.pi*(x+y))| ≤ _
  have hh : 1/(Real.pi*a) - 1/(Real.pi*(x+y)) =
      (x+y-a)/(Real.pi*(a*(x+y))) := by
    field_simp [hπ.ne',ha.ne',hb.ne']
    <;> ring
  rw [hh, abs_of_nonneg (div_nonneg (sub_nonneg.mpr hl) (by positivity))]
  change (x+y-a)/(Real.pi*(a*(x+y))) ≤ 2/(Real.pi*a^2)
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  calc
    _ ≤ 2*(Real.pi*a^2) := mul_le_mul_of_nonneg_right hu (by positivity)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply mul_le_mul_of_nonneg_left _ hπ.le
      rw [pow_two]
      exact mul_le_mul_of_nonneg_left hl ha.le

end CornerActualScan
end IsingInAField
