import IsingInAField.CriticalDispersionFourierBound
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries

open Set MeasureTheory
open scoped Interval BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem criticalModeDispersion_continuous : Continuous criticalModeDispersion :=
  continuous_const.mul (Real.continuous_arsinh.comp (Real.continuous_sin.comp
    (continuous_id.div_const 2)))

private theorem criticalModeDispersion_endpoints :
    criticalModeDispersion 0 = criticalModeDispersion (2*Real.pi) := by
  unfold criticalModeDispersion
  rw [show (2*Real.pi)/2 = Real.pi by ring]
  simp [Real.arsinh_zero]

instance criticalDispersionPeriod_pos : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

noncomputable def criticalDispersionCircle : C(AddCircle (2*Real.pi), ℂ) where
  toFun := AddCircle.liftIco (2*Real.pi) 0 (fun x => (criticalModeDispersion x : ℂ))
  continuous_toFun := by
    apply AddCircle.liftIco_zero_continuous
    · exact congrArg Complex.ofReal criticalModeDispersion_endpoints
    · exact (Complex.continuous_ofReal.comp criticalModeDispersion_continuous).continuousOn

theorem criticalDispersionCircle_coe (x : ℝ) (hx : x ∈ Set.Ico 0 (2*Real.pi)) :
    criticalDispersionCircle (x : AddCircle (2*Real.pi)) = (criticalModeDispersion x : ℂ) := by
  change AddCircle.liftIco (2*Real.pi) 0 (fun x => (criticalModeDispersion x : ℂ))
    (x : AddCircle (2*Real.pi)) = _
  exact AddCircle.liftIco_coe_apply (by simpa using hx)

private theorem criticalDispersion_sine_integral_zero (n : ℤ) :
    (∫ x in (0 : ℝ)..2*Real.pi, criticalModeDispersion x * Real.sin (n*x)) = 0 := by
  let T := 2*Real.pi
  let f (x : ℝ) := criticalModeDispersion x * Real.sin (n*x)
  have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := T) f T
  rw [sub_self,sub_zero] at h
  have hsym (x : ℝ) : f (T-x) = -f x := by
    unfold f
    rw [criticalModeDispersion_reflect, mul_sub, Real.sin_int_mul_two_pi_sub,mul_neg]
  simp_rw [hsym,intervalIntegral.integral_neg] at h
  change (∫ x in (0 : ℝ)..T, f x) = 0
  linarith

private theorem criticalDispersion_cos_abs (n : ℤ) (x : ℝ) :
    Real.cos ((n : ℝ)*x) = Real.cos ((n.natAbs : ℝ)*x) := by
  cases n with
  | ofNat r => simp
  | negSucc r =>
    have h : ((Int.negSucc r : ℤ) : ℝ)*x = -(((r : ℝ)+1)*x) := by
      rw [Int.cast_negSucc,Nat.cast_add,Nat.cast_one]
      ring
    rw [h,Real.cos_neg]
    simp

/-- The complex Fourier coefficient is the cosine coefficient of the
physical dispersion at the absolute frequency. -/
theorem criticalDispersionCircle_fourierCoeff (n : ℤ) :
    fourierCoeff criticalDispersionCircle n = (criticalDispersionCosineCoeff n.natAbs : ℂ) := by
  let T := 2*Real.pi
  let f (x : ℝ) : ℂ := (criticalModeDispersion x : ℂ)
  change fourierCoeff (AddCircle.liftIco T 0 f) n = _
  rw [fourierCoeff_eq_intervalIntegral _ _ 0]
  simp only [zero_add,smul_eq_mul,Complex.real_smul]
  have hintegral :
      (∫ x in (0 : ℝ)..T, fourier (-n) (x : AddCircle T) *
        AddCircle.liftIco T 0 f (x : AddCircle T)) =
      ∫ x in (0 : ℝ)..T, fourier (-n) (x : AddCircle T) * f x := by
    have hT : 0 < T := by dsimp [T]; positivity
    simp only [intervalIntegral.integral_of_le hT.le]
    rw [integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    apply setIntegral_congr_fun measurableSet_Ioo
    intro x hx
    have hx' : x ∈ Set.Ico (0 : ℝ) (0+T) := by simpa using Ioo_subset_Ico_self hx
    exact congrArg (fun y => fourier (-n) (x : AddCircle T) * y)
      (AddCircle.liftIco_coe_apply (f := f) hx')
  rw [hintegral]
  have hF (x : ℝ) :
      fourier (-n) (x : AddCircle T) * f x =
        (criticalModeDispersion x * Real.cos ((n.natAbs : ℝ)*x) : ℝ) +
          (-Complex.I) * (criticalModeDispersion x * Real.sin ((n : ℝ)*x) : ℝ) := by
    rw [fourier_coe_apply]
    have he :
        2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ) / (T : ℂ) =
          (((-(n : ℝ)*x : ℝ)) : ℂ) * Complex.I := by
      unfold T
      push_cast
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_pos.ne']
      ring
    rw [he,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,
      neg_mul,Real.cos_neg,Real.sin_neg,criticalDispersion_cos_abs n]
    simp only [f,Complex.ofReal_mul,Complex.ofReal_neg]
    ring
  change ((1 / T : ℝ) : ℂ) * (∫ x in (0 : ℝ)..T, fourier (-n) (x : AddCircle T) * f x) = _
  simp_rw [hF]
  have hCos : Continuous (fun x => (criticalModeDispersion x * Real.cos ((n.natAbs : ℝ)*x) : ℝ)) :=
    criticalModeDispersion_continuous.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have hSin : Continuous (fun x => (criticalModeDispersion x * Real.sin ((n : ℝ)*x) : ℝ)) :=
    criticalModeDispersion_continuous.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hcI : IntervalIntegrable (fun x => (↑(criticalModeDispersion x *
      Real.cos ((n.natAbs : ℝ)*x)) : ℂ)) volume 0 T :=
    (Complex.continuous_ofReal.comp hCos).intervalIntegrable _ _
  have hsI : IntervalIntegrable (fun x => -Complex.I * (↑(criticalModeDispersion x *
      Real.sin ((n : ℝ)*x)) : ℂ)) volume 0 T :=
    (continuous_const.mul (Complex.continuous_ofReal.comp hSin)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hcI hsI,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal,criticalDispersion_sine_integral_zero,
    Complex.ofReal_zero,mul_zero,add_zero]
  unfold criticalDispersionCosineCoeff
  change ((1 / T : ℝ) : ℂ) * _ = (( _ / T : ℝ) : ℂ)
  push_cast
  ring

end CornerActualScan
end IsingInAField
