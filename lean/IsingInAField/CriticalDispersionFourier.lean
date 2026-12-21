import IsingInAField.CriticalModeDispersion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

open Set MeasureTheory
open scoped Interval

namespace IsingInAField
namespace CornerActualScan

theorem criticalModeDispersion_hasDerivAt (θ : ℝ) :
    HasDerivAt criticalModeDispersion
      (Real.cos (θ/2) / Real.sqrt (1 + Real.sin (θ/2)^2)) θ := by
  have h₁ := (hasDerivAt_id θ).div_const 2
  have h₂ := (Real.hasDerivAt_sin (θ/2)).comp θ h₁
  have h₃ := (Real.hasDerivAt_arsinh (Real.sin (θ/2))).comp θ h₂
  convert h₃.const_mul 2 using 1
  simp only [id_eq,div_eq_mul_inv]
  ring

theorem criticalModeDispersion_deriv_zero : deriv criticalModeDispersion 0 = 1 := by
  rw [(criticalModeDispersion_hasDerivAt 0).deriv]
  simp

theorem criticalModeDispersion_deriv_two_pi :
    deriv criticalModeDispersion (2*Real.pi) = -1 := by
  rw [(criticalModeDispersion_hasDerivAt (2*Real.pi)).deriv,
    show (2*Real.pi)/2 = Real.pi by ring]
  simp

private theorem criticalModeDispersion_smooth : ContDiff ℝ 4 criticalModeDispersion := by
  have h : ContDiff ℝ 4 (fun x : ℝ => Real.sin (x/2)) :=
    Real.contDiff_sin.comp (contDiff_id.div_const 2)
  exact contDiff_const.mul (Real.contDiff_arsinh.comp h)

private theorem critical_cosine_parts (r : ℕ) (f : ℝ → ℝ)
    (hf : Differentiable ℝ f) (hd : Continuous (deriv f)) :
    (r : ℝ) * (∫ x in (0 : ℝ)..2*Real.pi, f x * Real.cos (r*x)) =
      -(∫ x in (0 : ℝ)..2*Real.pi, deriv f x * Real.sin (r*x)) := by
  let v (x : ℝ) := Real.sin ((r : ℝ)*x)
  let v' (x : ℝ) := Real.cos ((r : ℝ)*x) * r
  have hv (x : ℝ) : HasDerivAt v (v' x) x := by
    have hLin : HasDerivAt (fun y => (r : ℝ)*y) (r : ℝ) x := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id x).const_mul (r : ℝ)
    exact (Real.hasDerivAt_sin ((r : ℝ)*x)).comp x hLin
  have hvc : Continuous v' := by unfold v'; fun_prop
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => (hf x).hasDerivAt) (fun x _ => hv x)
    (hd.intervalIntegrable 0 (2*Real.pi)) (hvc.intervalIntegrable 0 (2*Real.pi))
  have hsin : Real.sin ((r : ℝ)*(2*Real.pi)) = 0 := by
    rw [show (r : ℝ)*(2*Real.pi) = ((2*r : ℕ) : ℝ)*Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi (2*r)
  unfold v v' at hi
  simp only [hsin,mul_zero,Real.sin_zero,sub_self,zero_sub] at hi
  have he : (r : ℝ) * (∫ x in (0 : ℝ)..2*Real.pi, f x * Real.cos (r*x)) =
      ∫ x in (0 : ℝ)..2*Real.pi, f x * (Real.cos (r*x) * r) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  exact he.trans hi

private theorem critical_sine_parts (r : ℕ) (f : ℝ → ℝ)
    (hf : Differentiable ℝ f) (hd : Continuous (deriv f)) :
    (r : ℝ) * (∫ x in (0 : ℝ)..2*Real.pi, f x * Real.sin (r*x)) =
      f 0 - f (2*Real.pi) + ∫ x in (0 : ℝ)..2*Real.pi, deriv f x * Real.cos (r*x) := by
  let v (x : ℝ) := Real.cos ((r : ℝ)*x)
  let v' (x : ℝ) := -Real.sin ((r : ℝ)*x) * r
  have hv (x : ℝ) : HasDerivAt v (v' x) x := by
    have hLin : HasDerivAt (fun y => (r : ℝ)*y) (r : ℝ) x := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id x).const_mul (r : ℝ)
    exact (Real.hasDerivAt_cos ((r : ℝ)*x)).comp x hLin
  have hvc : Continuous v' := by unfold v'; fun_prop
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => (hf x).hasDerivAt) (fun x _ => hv x)
    (hd.intervalIntegrable 0 (2*Real.pi)) (hvc.intervalIntegrable 0 (2*Real.pi))
  unfold v v' at hi
  simp only [Real.cos_nat_mul_two_pi,mul_zero,Real.cos_zero,mul_one] at hi
  have he : (∫ x in (0 : ℝ)..2*Real.pi, f x * (-Real.sin (r*x) * r)) =
      -(r : ℝ) * ∫ x in (0 : ℝ)..2*Real.pi, f x * Real.sin (r*x) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _
    ring
  rw [he] at hi
  linarith

/-- The cosine coefficient of the periodically extended critical dispersion. -/
noncomputable def criticalDispersionCosineCoeff (r : ℕ) : ℝ :=
  (∫ x in (0 : ℝ)..2*Real.pi, criticalModeDispersion x * Real.cos (r*x)) / (2*Real.pi)

/-- Four integrations by parts isolate the exact 1/r² term. The numerator
of the remainder contains only a third derivative boundary term and an
integral of the fourth derivative. -/
theorem criticalDispersionCosineCoeff_expansion (r : ℕ) (hr : 0 < r) :
    criticalDispersionCosineCoeff r =
      -(1/(Real.pi * (r : ℝ)^2)) +
        ((∫ x in (0 : ℝ)..2*Real.pi,
          iteratedDeriv 4 criticalModeDispersion x * Real.cos (r*x)) +
          iteratedDeriv 3 criticalModeDispersion 0 -
          iteratedDeriv 3 criticalModeDispersion (2*Real.pi)) / (2*Real.pi * (r : ℝ)^4) := by
  let f := criticalModeDispersion
  let f₁ := iteratedDeriv 1 f
  let f₂ := iteratedDeriv 2 f
  let f₃ := iteratedDeriv 3 f
  let f₄ := iteratedDeriv 4 f
  have hdiff (k : ℕ) (hk : k < 4) : Differentiable ℝ (iteratedDeriv k f) :=
    criticalModeDispersion_smooth.differentiable_iteratedDeriv k (by exact_mod_cast hk)
  have hcont (k : ℕ) (hk : k ≤ 4) : Continuous (iteratedDeriv k f) :=
    criticalModeDispersion_smooth.continuous_iteratedDeriv k (by exact_mod_cast hk)
  have hF₁ : deriv f = f₁ := by simp [f₁,iteratedDeriv_succ]
  have hF₂ : deriv f₁ = f₂ := (iteratedDeriv_succ (n := 1) (f := f)).symm
  have hF₃ : deriv f₂ = f₃ := (iteratedDeriv_succ (n := 2) (f := f)).symm
  have hF₄ : deriv f₃ = f₄ := (iteratedDeriv_succ (n := 3) (f := f)).symm
  have hzero : f₁ 0 = 1 := by rw [← hF₁]; exact criticalModeDispersion_deriv_zero
  have hlast : f₁ (2*Real.pi) = -1 := by rw [← hF₁]; exact criticalModeDispersion_deriv_two_pi
  have h₀ := critical_cosine_parts r f (by simpa using hdiff 0 (by decide))
    (by rw [hF₁]; exact hcont 1 (by decide))
  have h₁ := critical_sine_parts r f₁ (hdiff 1 (by decide))
    (by rw [hF₂]; exact hcont 2 (by decide))
  have h₂ := critical_cosine_parts r f₂ (hdiff 2 (by decide))
    (by rw [hF₃]; exact hcont 3 (by decide))
  have h₃ := critical_sine_parts r f₃ (hdiff 3 (by decide))
    (by rw [hF₄]; exact hcont 4 (by decide))
  rw [hF₁] at h₀
  rw [hF₂,hzero,hlast] at h₁
  rw [hF₃] at h₂
  rw [hF₄] at h₃
  have hn : (r : ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  have hπ : Real.pi ≠ 0 := Real.pi_pos.ne'
  change (∫ x in (0 : ℝ)..2*Real.pi, f x * Real.cos (r*x)) / (2*Real.pi) =
    -(1/(Real.pi*(r:ℝ)^2)) +
      ((∫ x in (0 : ℝ)..2*Real.pi, f₄ x * Real.cos (r*x)) + f₃ 0 - f₃ (2*Real.pi)) /
        (2*Real.pi*(r:ℝ)^4)
  have hmain : (r:ℝ)^4 * (∫ x in (0 : ℝ)..2*Real.pi, f x * Real.cos (r*x)) =
      -2*(r:ℝ)^2 + (∫ x in (0 : ℝ)..2*Real.pi, f₄ x * Real.cos (r*x)) +
        f₃ 0 - f₃ (2*Real.pi) := by
    linear_combination (r:ℝ)^3 * h₀ - (r:ℝ)^2 * h₁ - (r:ℝ) * h₂ + h₃
  calc
    _ = ((r:ℝ)^4 * (∫ x in (0 : ℝ)..2*Real.pi, f x * Real.cos (r*x))) /
        (2*Real.pi*(r:ℝ)^4) := by field_simp; ring
    _ = _ := by rw [hmain]; field_simp; ring

end CornerActualScan
end IsingInAField
