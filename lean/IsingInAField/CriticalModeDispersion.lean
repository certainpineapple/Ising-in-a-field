import IsingInAField.CriticalMajoranaShift
import Mathlib.Analysis.SpecialFunctions.Arsinh

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- The positive dispersion of the critical periodic transfer on one momentum. -/
noncomputable def criticalModeDispersion (θ : ℝ) : ℝ :=
  2 * Real.arsinh (Real.sin (θ/2))

/-- The paper's unimodular multiplier for nonzero angles on the grid. -/
noncomputable def criticalModeMultiplier (θ : ℝ) : ℂ :=
  ((Real.sqrt 2 * Real.sin (θ/2) : ℝ) + Complex.I * (Real.cos (θ/2) : ℂ)) /
    (Real.sqrt (1+Real.sin (θ/2)^2) : ℂ)

theorem criticalModeDispersion_cosh (θ : ℝ) :
    Real.cosh (criticalModeDispersion θ) = 2 - Real.cos θ := by
  have ht : θ = 2 * (θ/2) := by ring
  have hcos : Real.cos θ = 2 * Real.cos (θ/2)^2 - 1 := by
    nth_rw 1 [ht]
    exact Real.cos_two_mul _
  unfold criticalModeDispersion
  rw [Real.cosh_two_mul,Real.sinh_arsinh,Real.cosh_arsinh,
    Real.sq_sqrt (by positivity),hcos]
  nlinarith [Real.sin_sq_add_cos_sq (θ/2)]

theorem criticalModeDispersion_sinh (θ : ℝ) :
    Real.sinh (criticalModeDispersion θ) =
      2 * Real.sin (θ/2) * Real.sqrt (1 + Real.sin (θ/2)^2) := by
  rw [criticalModeDispersion,Real.sinh_two_mul,Real.sinh_arsinh,Real.cosh_arsinh]

theorem criticalModeMultiplier_sinh (θ : ℝ) :
    criticalModeMultiplier θ * (Real.sinh (criticalModeDispersion θ) : ℂ) =
      (Real.sqrt 2 : ℂ) * (1 - (Real.cos θ : ℂ)) + Complex.I * (Real.sin θ : ℂ) := by
  have ht : θ = 2 * (θ/2) := by ring
  have hs : ((Real.sqrt (1+Real.sin (θ/2)^2) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity)
  have hc : (Real.cos θ : ℂ) = 1 - 2 * (Real.sin (θ/2) : ℂ)^2 := by
    have h : Real.cos θ = 1 - 2 * Real.sin (θ/2)^2 := by
      nth_rw 1 [ht]
      rw [Real.cos_two_mul]
      nlinarith [Real.sin_sq_add_cos_sq (θ/2)]
    exact_mod_cast h
  have hsin : Real.sin θ = 2 * Real.sin (θ/2) * Real.cos (θ/2) := by
    nth_rw 1 [ht]
    rw [Real.sin_two_mul]
  rw [criticalModeMultiplier,criticalModeDispersion_sinh,hc,hsin]
  push_cast
  field_simp
  ring

theorem criticalModeMultiplier_normSq (θ : ℝ) :
    Complex.normSq (criticalModeMultiplier θ) = 1 := by
  have h : (Real.sqrt 2)^2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hd : (Real.sqrt (1+Real.sin (θ/2)^2))^2 = 1+Real.sin (θ/2)^2 :=
    Real.sq_sqrt (by positivity)
  rw [criticalModeMultiplier,Complex.normSq_div,Complex.normSq_ofReal,← pow_two (Real.sqrt (1+Real.sin (θ/2)^2)),hd]
  apply (div_eq_iff (by positivity : 1+Real.sin (θ/2)^2 ≠ 0)).2
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,zero_mul,mul_zero,
    one_mul,zero_add,add_zero,sub_zero,sub_self]
  nlinarith [Real.sin_sq_add_cos_sq (θ/2),
    congrArg (· * Real.sin (θ/2)^2) h]

theorem critical_sinh_two_coupling :
    Real.sinh (2*criticalSquareCoupling) = 1 := by
  have he : 2*criticalSquareCoupling = Real.log (1+Real.sqrt 2) := by
    unfold criticalSquareCoupling
    ring
  have hneg : Real.exp (-(2*criticalSquareCoupling)) = Real.sqrt 2-1 := by
    rw [show -(2*criticalSquareCoupling) = -2*criticalSquareCoupling by ring,
      criticalSquare_q_eq]
  rw [Real.sinh_eq,hneg,he,Real.exp_log (by positivity)]
  ring

theorem critical_cosh_two_coupling :
    Real.cosh (2*criticalSquareCoupling) = Real.sqrt 2 := by
  have he : 2*criticalSquareCoupling = Real.log (1+Real.sqrt 2) := by
    unfold criticalSquareCoupling
    ring
  have hneg : Real.exp (-(2*criticalSquareCoupling)) = Real.sqrt 2-1 := by
    rw [show -(2*criticalSquareCoupling) = -2*criticalSquareCoupling by ring,
      criticalSquare_q_eq]
  rw [Real.cosh_eq,hneg,he,Real.exp_log (by positivity)]
  ring

theorem criticalModeDispersion_reflect (θ : ℝ) :
    criticalModeDispersion (2 * Real.pi - θ) = criticalModeDispersion θ := by
  unfold criticalModeDispersion
  rw [show (2*Real.pi-θ)/2 = Real.pi-θ/2 by ring,Real.sin_pi_sub]

theorem criticalModeMultiplier_reflect (θ : ℝ) :
    criticalModeMultiplier (2 * Real.pi - θ) = star (criticalModeMultiplier θ) := by
  unfold criticalModeMultiplier
  rw [show (2*Real.pi-θ)/2 = Real.pi-θ/2 by ring,Real.sin_pi_sub,Real.cos_pi_sub]
  simp only [Complex.star_def,map_div₀,map_add,map_mul,Complex.conj_ofReal,Complex.conj_I,
    Complex.ofReal_neg,mul_neg,neg_mul]

theorem criticalModeMultiplier_pi : criticalModeMultiplier Real.pi = 1 := by
  have hs : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  unfold criticalModeMultiplier
  rw [Real.sin_pi_div_two,Real.cos_pi_div_two,mul_one,one_pow]
  norm_num [show (1:ℝ)+1 = 2 by norm_num,hs]
end CornerActualScan
end IsingInAField
