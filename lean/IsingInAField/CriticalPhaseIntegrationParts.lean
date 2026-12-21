import IsingInAField.CriticalPhaseSmooth
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

open Complex MeasureTheory Set
open scoped BigOperators Interval

namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalPhaseOscillator (r : ℤ) (x : ℝ) : ℂ :=
  Complex.exp ((r : ℂ)*(x : ℂ)*Complex.I)

noncomputable def criticalPhaseOscillatoryIntegral (r : ℤ) (j : ℕ) : ℂ :=
  ∫ x : ℝ in (0 : ℝ)..(2*Real.pi),
    iteratedDeriv j criticalPhaseRemainder x * criticalPhaseOscillator r x

noncomputable def criticalPhaseBoundaryDifference (j : ℕ) : ℂ :=
  iteratedDeriv j criticalPhaseRemainder (2*Real.pi) -
    iteratedDeriv j criticalPhaseRemainder 0

private theorem criticalPhaseOscillator_continuous (r : ℤ) :
    Continuous (criticalPhaseOscillator r) := by
  unfold criticalPhaseOscillator
  fun_prop

private theorem criticalPhaseOscillator_hasDerivAt (r : ℤ) (x : ℝ) :
    HasDerivAt (criticalPhaseOscillator r)
      (criticalPhaseOscillator r x * ((r : ℂ)*Complex.I)) x := by
  have h : HasDerivAt (fun x : ℝ => ((r : ℂ)*Complex.I)*(x : ℂ)) ((r : ℂ)*Complex.I) x := by
    have h₁ : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 x := by
      simpa using (Complex.ofRealCLM.hasFDerivAt (x := x)).hasDerivAt
    simpa using h₁.const_mul ((r : ℂ)*Complex.I)
  have he : criticalPhaseOscillator r = fun x : ℝ => Complex.exp ((r : ℂ)*Complex.I*(x : ℂ)) := by
    funext t
    unfold criticalPhaseOscillator
    congr 1
    ring
  rw [he]
  exact h.cexp

theorem criticalPhaseOscillatoryIntegral_parts (r : ℤ) (j : ℕ) :
    criticalPhaseOscillatoryIntegral r j * ((r : ℂ)*Complex.I) =
      criticalPhaseBoundaryDifference j - criticalPhaseOscillatoryIntegral r (j+1) := by
  have hc := criticalPhaseRemainder_iteratedDeriv_continuous j
  have hC := criticalPhaseOscillator_continuous r
  have hb : criticalPhaseOscillator r (2*Real.pi) = 1 := by
    unfold criticalPhaseOscillator
    push_cast
    rw [mul_assoc,Complex.exp_int_mul_two_pi_mul_I]
  have h0 : criticalPhaseOscillator r 0 = 1 := by simp [criticalPhaseOscillator]
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := 0) (b := 2*Real.pi) hc.continuousOn hC.continuousOn
    (fun x _ => criticalPhaseRemainder_iteratedDeriv_hasDeriv j x)
    (fun x _ => criticalPhaseOscillator_hasDerivAt r x)
    ((criticalPhaseRemainder_iteratedDeriv_continuous (j+1)).intervalIntegrable _ _)
    ((hC.mul continuous_const).intervalIntegrable _ _)
  simp_rw [← mul_assoc,intervalIntegral.integral_mul_const,hb,h0,mul_one] at h
  simpa only [criticalPhaseOscillatoryIntegral,criticalPhaseBoundaryDifference,mul_assoc] using h

theorem criticalPhaseBoundaryDifference_zero : criticalPhaseBoundaryDifference 0 = 0 := by
  simp [criticalPhaseBoundaryDifference,criticalPhaseRemainder_zero,criticalPhaseRemainder_two_pi]

/-- The signed Fourier coefficient in the paper's convention, expressed
as the initial oscillatory integral on the real representative. -/
theorem criticalPhase_fourierCoeff_oscillatoryIntegral (r : ℤ) :
    fourierCoeff criticalPhaseRemainderCircle (-r) =
      ((1/(2*Real.pi) : ℝ) : ℂ)*criticalPhaseOscillatoryIntegral r 0 := by
  letI : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
  rw [fourierCoeff_eq_intervalIntegral _ _ 0,zero_add,neg_neg,
    Complex.real_smul,criticalPhaseOscillatoryIntegral,iteratedDeriv_zero]
  congr 1
  apply intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le (by positivity)]
  apply ae_of_all
  intro x hx
  have hfx : criticalPhaseRemainderCircle (x : AddCircle (2*Real.pi)) =
      criticalPhaseRemainder x := by
    change AddCircle.liftIco (2*Real.pi) 0 criticalPhaseRemainder (x : AddCircle (2*Real.pi)) = _
    by_cases he : x = 2*Real.pi
    · subst x
      have hinc : ((2*Real.pi : ℝ) : AddCircle (2*Real.pi)) = 0 :=
        AddCircle.coe_period (2*Real.pi)
      rw [hinc,criticalPhaseRemainder_two_pi]
      change AddCircle.liftIco (2*Real.pi) 0 criticalPhaseRemainder (0 : ℝ) = _
      rw [AddCircle.liftIco_coe_apply (show (0 : ℝ) ∈ Ico 0 (0+2*Real.pi) by
        exact ⟨le_rfl,by positivity⟩),criticalPhaseRemainder_zero]
    · exact AddCircle.liftIco_coe_apply ⟨hx.1.le, by simpa using lt_of_le_of_ne hx.2 he⟩
  rw [hfx,smul_eq_mul,mul_comm,fourier_coe_apply,criticalPhaseOscillator]
  congr 2
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  <;> ring

end CornerActualScan
end IsingInAField
