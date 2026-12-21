import IsingInAField.CriticalPhaseKernelSplit
import IsingInAField.CriticalDispersionCircle

open Set

namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalPhaseRemainder (x : ℝ) : ℂ :=
  criticalModeMultiplier x - Complex.I * ((1-x/Real.pi : ℝ) : ℂ)

theorem criticalPhaseRemainder_continuous : Continuous criticalPhaseRemainder := by
  unfold criticalPhaseRemainder criticalModeMultiplier
  have hsin := Real.continuous_sin.comp (continuous_id.div_const (2 : ℝ))
  have hcos := Real.continuous_cos.comp (continuous_id.div_const (2 : ℝ))
  have hs : Continuous (fun x : ℝ => Real.sqrt (1+Real.sin (x/2)^2)) :=
    Real.continuous_sqrt.comp (continuous_const.add (hsin.pow 2))
  apply Continuous.sub
  · exact ((Complex.continuous_ofReal.comp (continuous_const.mul hsin)).add
      (continuous_const.mul (Complex.continuous_ofReal.comp hcos))).div
      (Complex.continuous_ofReal.comp hs) fun _ => Complex.ofReal_ne_zero.mpr (by positivity)
  · exact continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_const.sub (continuous_id.div_const Real.pi)))

theorem criticalPhaseRemainder_zero : criticalPhaseRemainder 0 = 0 := by
  simp [criticalPhaseRemainder,criticalModeMultiplier]

theorem criticalPhaseRemainder_two_pi : criticalPhaseRemainder (2*Real.pi) = 0 := by
  unfold criticalPhaseRemainder criticalModeMultiplier
  rw [show (2*Real.pi)/2 = Real.pi by ring,show (2*Real.pi)/Real.pi = 2 by
    field_simp [Real.pi_pos.ne']]
  simp
  ring

/-- The phase-symbol remainder extends continuously to the period circle. -/
noncomputable def criticalPhaseRemainderCircle : C(AddCircle (2*Real.pi), ℂ) where
  toFun := AddCircle.liftIco (2*Real.pi) 0 criticalPhaseRemainder
  continuous_toFun := AddCircle.liftIco_zero_continuous
    (criticalPhaseRemainder_zero.trans criticalPhaseRemainder_two_pi.symm)
    criticalPhaseRemainder_continuous.continuousOn

theorem criticalPhaseRemainderCircle_grid {L : ℕ} (j : Fin L) :
    criticalPhaseRemainderCircle (criticalMomentumAngle true j : AddCircle (2*Real.pi)) =
      criticalPhaseGridRemainder j := by
  change AddCircle.liftIco (2*Real.pi) 0 criticalPhaseRemainder
    (criticalMomentumAngle true j : AddCircle (2*Real.pi)) = _
  have hj : criticalMomentumAngle true j ∈ Set.Ico 0 (0+2*Real.pi) := by
    simpa using criticalMomentumAngle_mem_Ico true j
  rw [AddCircle.liftIco_coe_apply hj]
  have hL : 0 < (L : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  have hθ : criticalMomentumAngle true j ≠ 0 := by
    unfold criticalMomentumAngle
    simp only [if_true]
    positivity
  simp only [criticalPhaseRemainder,criticalPhaseGridRemainder,criticalGridMultiplier,if_neg hθ]

end CornerActualScan
end IsingInAField
