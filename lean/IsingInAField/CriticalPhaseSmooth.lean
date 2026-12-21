import IsingInAField.CriticalPhaseAlias
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

namespace IsingInAField
namespace CornerActualScan

/-- The representative on the real line is smooth, including at both
ends of the period before imposing the periodic identification. -/
theorem criticalPhaseRemainder_contDiff : ContDiff ℝ ⊤ criticalPhaseRemainder := by
  have hs : ContDiff ℝ ⊤ (fun x : ℝ => Real.sin (x/2)) :=
    Real.contDiff_sin.comp (contDiff_id.div_const 2)
  have hc : ContDiff ℝ ⊤ (fun x : ℝ => Real.cos (x/2)) :=
    Real.contDiff_cos.comp (contDiff_id.div_const 2)
  have hr : ContDiff ℝ ⊤ (fun x : ℝ => Real.sqrt (1+Real.sin (x/2)^2)) :=
    (contDiff_const.add (hs.pow 2)).sqrt (fun _ => by positivity)
  have hinv : ContDiff ℝ ⊤ (fun x : ℝ => (Real.sqrt (1+Real.sin (x/2)^2))⁻¹) :=
    hr.inv fun _ => by positivity
  have hcast : ContDiff ℝ ⊤ (fun x : ℝ => (x : ℂ)) := Complex.ofRealCLM.contDiff
  have hn : ContDiff ℝ ⊤ (fun θ : ℝ =>
      ((Real.sqrt 2 * Real.sin (θ/2) : ℝ) : ℂ) + Complex.I * (Real.cos (θ/2) : ℂ)) :=
    (hcast.comp (contDiff_const.mul hs)).add (contDiff_const.mul (hcast.comp hc))
  have hB : ContDiff ℝ ⊤ (fun x : ℝ => Complex.I * ((1-x/Real.pi : ℝ) : ℂ)) :=
    contDiff_const.mul (hcast.comp (contDiff_const.sub (contDiff_id.div_const Real.pi)))
  unfold criticalPhaseRemainder criticalModeMultiplier
  simp_rw [div_eq_mul_inv,← Complex.ofReal_inv]
  exact (hn.mul (hcast.comp hinv)).sub hB

theorem criticalPhaseRemainder_iteratedDeriv_continuous (j : ℕ) :
    Continuous (iteratedDeriv j criticalPhaseRemainder) :=
  criticalPhaseRemainder_contDiff.continuous_iteratedDeriv j (by simp)

theorem criticalPhaseRemainder_iteratedDeriv_hasDeriv
    (j : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv j criticalPhaseRemainder)
      (iteratedDeriv (j+1) criticalPhaseRemainder x) x := by
  rw [iteratedDeriv_succ]
  exact (criticalPhaseRemainder_contDiff.differentiable_iteratedDeriv j (by simp) x).hasDerivAt

end CornerActualScan
end IsingInAField
