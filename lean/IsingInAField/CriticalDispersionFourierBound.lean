import IsingInAField.CriticalDispersionFourier

open MeasureTheory
open scoped Interval

namespace IsingInAField
namespace CornerActualScan

/-- A uniform fourth-order bound for the remainder after the exact
critical Fourier coefficient -1/(π r²). -/
theorem criticalDispersionCosineCoeff_remainder_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r : ℕ, 0 < r →
      |criticalDispersionCosineCoeff r + 1/(Real.pi*(r : ℝ)^2)| ≤ C/(r : ℝ)^4 := by
  let f := criticalModeDispersion
  let f₃ := iteratedDeriv 3 f
  let f₄ := iteratedDeriv 4 f
  let T := 2*Real.pi
  have hT : 0 < T := by unfold T; positivity
  have hf₄ : Continuous f₄ := by
    have hs : ContDiff ℝ 4 criticalModeDispersion := by
      have h : ContDiff ℝ 4 (fun x : ℝ => Real.sin (x/2)) :=
        Real.contDiff_sin.comp (contDiff_id.div_const 2)
      exact contDiff_const.mul (Real.contDiff_arsinh.comp h)
    exact hs.continuous_iteratedDeriv 4 le_rfl
  let C := ((∫ x in (0 : ℝ)..T, |f₄ x|) + |f₃ 0| + |f₃ T|)/T
  refine ⟨C, div_nonneg ?_ hT.le,?_⟩
  · exact add_nonneg (add_nonneg (intervalIntegral.integral_nonneg hT.le (by intro x _; positivity))
      (abs_nonneg _)) (abs_nonneg _)
  · intro r hr
    let I := ∫ x in (0 : ℝ)..T, f₄ x * Real.cos (r*x)
    have hI : |I| ≤ ∫ x in (0 : ℝ)..T, |f₄ x| := by
      have hi : Continuous (fun x => f₄ x * Real.cos ((r : ℝ)*x)) :=
        hf₄.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
      calc
        _ ≤ ∫ x in (0 : ℝ)..T, |f₄ x * Real.cos (r*x)| := by
          simpa only [Real.norm_eq_abs,I] using
            (intervalIntegral.norm_integral_le_integral_norm (f := fun x => f₄ x * Real.cos (r*x)) hT.le)
        _ ≤ _ := by
          apply intervalIntegral.integral_mono_on hT.le (hi.abs.intervalIntegrable _ _)
            (hf₄.abs.intervalIntegrable _ _)
          intro x _
          rw [abs_mul]
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩)
              (abs_nonneg (f₄ x))
    have hmain : |I + f₃ 0 - f₃ T| ≤ (∫ x in (0 : ℝ)..T, |f₄ x|) + |f₃ 0| + |f₃ T| := by
      calc
        _ ≤ |I + f₃ 0| + |f₃ T| := abs_sub _ _
        _ ≤ _ := add_le_add_right
          ((abs_add_le _ _).trans (add_le_add_right hI _)) _
    rw [criticalDispersionCosineCoeff_expansion r hr]
    rw [neg_add_eq_sub,sub_add_cancel]
    change |(I+f₃ 0-f₃ T)/(T*(r : ℝ)^4)| ≤ C/(r : ℝ)^4
    rw [div_mul_eq_div_div,abs_div,abs_div,abs_of_pos hT,abs_of_nonneg (by positivity : 0 ≤ (r : ℝ)^4)]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hmain hT.le) (by positivity)

end CornerActualScan
end IsingInAField
