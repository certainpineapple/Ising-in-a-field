import IsingInAField.CriticalRenyiDecay

namespace IsingInAField
namespace CornerActualScan

private theorem critical_sech_parameter {s : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    ∃ x : ℝ, 0 ≤ x ∧ 1/Real.cosh x = s := by
  let a := 1/s
  have ha : 1 ≤ a := (le_div_iff₀ hs).mpr (by simpa using hs')
  have hd : 0 ≤ a^2-1 := by nlinarith
  let b := Real.sqrt (a^2-1)
  let u := a+b
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have hu : 1 ≤ u := by dsimp [u]; linarith
  have hup : 0 < u := zero_lt_one.trans_le hu
  have hbu : b^2 = a^2-1 := Real.sq_sqrt hd
  have he : u⁻¹ = a-b := by
    apply inv_eq_of_mul_eq_one_right
    dsimp [u]
    nlinarith
  refine ⟨Real.log u, Real.log_nonneg hu,?_⟩
  rw [Real.cosh_eq,Real.exp_neg,Real.exp_log hup,he,
    show (u+(a-b))/2 = a by dsimp [u]; ring]
  simp [a]

/-- The actual scalar Rényi mode has uniform decay at zero, with the
exponent stated in the critical entropy proposition. -/
theorem criticalCrossRenyi_rpow_bound {α s : ℝ} (hα : 0 < α) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1) :
    |criticalCrossRenyi α s| ≤ |(1-α)⁻¹| * (1+α)*s^(2*min α 1) := by
  have hβ : 0 < 2*min α 1 := mul_pos (by norm_num) (lt_min hα zero_lt_one)
  by_cases h : s = 0
  · subst s
    rw [criticalCrossRenyi_zero hα,abs_zero,Real.zero_rpow hβ.ne',mul_zero]
  obtain ⟨x,hx,rfl⟩ := critical_sech_parameter (lt_of_le_of_ne hs₀ (Ne.symm h)) hs₁
  have hc : Real.cosh x ≤ Real.exp x := by
    rw [Real.cosh_eq]
    have he := Real.exp_le_exp.mpr (show -x ≤ x by linarith)
    linarith
  have hsmall : Real.exp (-x) ≤ 1/Real.cosh x := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le (Real.cosh_pos x) hc
  have hpow : Real.exp (-2*min α 1*x) ≤ (1/Real.cosh x)^(2*min α 1) := by
    have hE : -2*min α 1*x = (-x)*(2*min α 1) := by ring
    rw [hE,Real.exp_mul]
    exact Real.rpow_le_rpow (Real.exp_pos _).le hsmall hβ.le
  exact (criticalCrossRenyi_sech_abs_le hα hx).trans
    (mul_le_mul_of_nonneg_left hpow (mul_nonneg (abs_nonneg _) (by linarith)))

end CornerActualScan
end IsingInAField
