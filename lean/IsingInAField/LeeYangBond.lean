import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Complex.Norm

namespace IsingInAField

theorem leeYang_bond_normSq_identity (q : ℝ) (z : ℂ) :
    Complex.normSq (1 + (q : ℂ) * z) - Complex.normSq ((q : ℂ) + z) =
      (1 - q ^ 2) * (1 - Complex.normSq z) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im]
  ring

theorem leeYang_bond_ne_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    1 + (q : ℂ) * (z + w) + z * w ≠ 0 := by
  have hq : ‖(q : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq0]
    exact hq1
  intro hzero
  let A : ℂ := 1 + (q : ℂ) * z
  let B : ℂ := (q : ℂ) + z
  have hzq : ‖(q : ℂ) * z‖ < 1 := calc
    ‖(q : ℂ) * z‖ = ‖(q : ℂ)‖ * ‖z‖ := norm_mul _ _
    _ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hq (norm_nonneg z)
    _ < 1 := by simpa using hz
  have hA : A ≠ 0 := by
    dsimp [A]
    intro heq
    have hneg : (q : ℂ) * z = -1 := by linear_combination heq
    rw [hneg, norm_neg, norm_one] at hzq
    norm_num at hzq
  have hzsq : Complex.normSq z < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact (sq_lt_one_iff₀ (norm_nonneg z)).2 hz
  have hcompare : ‖B‖ ≤ ‖A‖ := by
    apply (sq_le_sq₀ (norm_nonneg B) (norm_nonneg A)).mp
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have hid := leeYang_bond_normSq_identity q z
    have hfactor : 0 ≤ (1 - q ^ 2) * (1 - Complex.normSq z) := by
      apply mul_nonneg <;> nlinarith
    dsimp [A, B]
    linarith
  have hzero' : A + B * w = 0 := by
    dsimp [A, B]
    linear_combination hzero
  have hAnorm : ‖A‖ = ‖B * w‖ := by
    have hrepr : A = -(B * w) := by linear_combination hzero'
    rw [hrepr, norm_neg]
  rw [norm_mul] at hAnorm
  have hpos : 0 < ‖A‖ := norm_pos_iff.mpr hA
  have : ‖A‖ < ‖A‖ := calc
    ‖A‖ = ‖B‖ * ‖w‖ := hAnorm
    _ ≤ ‖A‖ * ‖w‖ := mul_le_mul_of_nonneg_right hcompare (norm_nonneg w)
    _ < ‖A‖ := mul_lt_of_lt_one_right hpos hw
  exact (lt_irrefl _ this)

end IsingInAField
