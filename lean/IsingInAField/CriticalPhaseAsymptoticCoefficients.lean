import IsingInAField.CriticalPhaseIntegrationParts
import Mathlib.Analysis.PSeries

open Complex MeasureTheory Set
open scoped BigOperators Interval

namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalPhaseOscillatoryBound (j : ℕ) : ℝ :=
  ∫ x : ℝ in (0 : ℝ)..(2*Real.pi), ‖iteratedDeriv j criticalPhaseRemainder x‖

theorem criticalPhaseOscillatoryIntegral_norm_le (r : ℤ) (j : ℕ) :
    ‖criticalPhaseOscillatoryIntegral r j‖ ≤ criticalPhaseOscillatoryBound j := by
  unfold criticalPhaseOscillatoryIntegral criticalPhaseOscillatoryBound
  refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans_eq ?_
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [norm_mul,criticalPhaseOscillator,Complex.norm_exp]
  have h : ((r : ℂ)*(x : ℂ)*Complex.I).re = 0 := by simp [Complex.mul_re,Complex.mul_im]
  simp [h]

theorem criticalPhaseOscillatoryIntegral_expansion {r : ℤ} (hr : r ≠ 0) (P : ℕ) :
    let u : ℂ := ((r : ℂ)*Complex.I)⁻¹
    criticalPhaseOscillatoryIntegral r 0 =
      (∑ j ∈ Finset.range P, (-u)^j*u*criticalPhaseBoundaryDifference j) +
        (-u)^P*criticalPhaseOscillatoryIntegral r P := by
  dsimp only
  let u : ℂ := ((r : ℂ)*Complex.I)⁻¹
  have hne : (r : ℂ)*Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast hr) Complex.I_ne_zero
  have hrec (j : ℕ) : criticalPhaseOscillatoryIntegral r j =
      u*(criticalPhaseBoundaryDifference j-criticalPhaseOscillatoryIntegral r (j+1)) := by
    rw [← criticalPhaseOscillatoryIntegral_parts]
    dsimp [u]
    rw [mul_comm (criticalPhaseOscillatoryIntegral r j),← mul_assoc,inv_mul_cancel₀ hne,one_mul]
  change criticalPhaseOscillatoryIntegral r 0 = _
  induction P with
  | zero => simp
  | succ P ih =>
      rw [Finset.sum_range_succ]
      calc
        _ = (∑ j ∈ Finset.range P, (-u)^j*u*criticalPhaseBoundaryDifference j) +
            (-u)^P*(u*(criticalPhaseBoundaryDifference P-criticalPhaseOscillatoryIntegral r (P+1))) := by
          rw [← hrec P]
          exact ih
        _ = _ := by rw [pow_succ]; ring

/-- Signed Fourier expansion to any order. The omitted endpoint term
and the remaining integral give a uniform inverse-power error. -/
theorem criticalPhase_fourierCoeff_remainder_bound (P : ℕ) {r : ℤ} (hr : r ≠ 0) :
    let u : ℂ := ((r : ℂ)*Complex.I)⁻¹
    let c : ℂ := ((1/(2*Real.pi) : ℝ) : ℂ)
    ‖fourierCoeff criticalPhaseRemainderCircle (-r) -
        c*(∑ j ∈ Finset.range P, (-u)^j*u*criticalPhaseBoundaryDifference j)‖ ≤
      (1/(2*Real.pi)) *
        (‖criticalPhaseBoundaryDifference P‖+criticalPhaseOscillatoryBound (P+1)) /
        ((r.natAbs : ℝ)^(P+1)) := by
  dsimp only
  let u : ℂ := ((r : ℂ)*Complex.I)⁻¹
  let c : ℂ := ((1/(2*Real.pi) : ℝ) : ℂ)
  have h := criticalPhaseOscillatoryIntegral_expansion hr (P+1)
  dsimp only at h
  change criticalPhaseOscillatoryIntegral r 0 =
    (∑ j ∈ Finset.range (P+1), (-u)^j*u*criticalPhaseBoundaryDifference j) +
      (-u)^(P+1)*criticalPhaseOscillatoryIntegral r (P+1) at h
  rw [Finset.sum_range_succ] at h
  have he :
      fourierCoeff criticalPhaseRemainderCircle (-r) -
        c*(∑ j ∈ Finset.range P, (-u)^j*u*criticalPhaseBoundaryDifference j) =
          c*((-u)^P*(u*(criticalPhaseBoundaryDifference P-
              criticalPhaseOscillatoryIntegral r (P+1)))) := by
    rw [criticalPhase_fourierCoeff_oscillatoryIntegral,h,pow_succ]
    unfold c
    ring
  rw [he,norm_mul,norm_mul,norm_mul,norm_pow,norm_neg]
  have hc : ‖c‖ = 1/(2*Real.pi) := by
    unfold c
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  have hu : ‖u‖ = (r.natAbs : ℝ)⁻¹ := by
    unfold u
    rw [norm_inv,norm_mul,Complex.norm_I,mul_one,← Complex.ofReal_intCast,Complex.norm_real,
      Real.norm_eq_abs,Int.cast_natAbs,Int.cast_abs]
  rw [hc,hu]
  calc
    _ ≤ (1/(2*Real.pi))*(((r.natAbs : ℝ)⁻¹)^P *
        ((r.natAbs : ℝ)⁻¹*(‖criticalPhaseBoundaryDifference P‖ +
          criticalPhaseOscillatoryBound (P+1)))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)) (by positivity)
      exact (norm_sub_le _ _).trans (add_le_add_left
        (criticalPhaseOscillatoryIntegral_norm_le r (P+1)) _)
    _ = _ := by rw [div_eq_mul_inv,inv_pow,pow_succ]; ring

end CornerActualScan
end IsingInAField
