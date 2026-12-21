import IsingInAField.CriticalTrialMomentTrace
import IsingInAField.CriticalAlternatingTrialNormBound

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- E23 revised display L232: the original unrotated critical transfer
moment and the squared Euclidean-norm bounds for the alternating trial
vector, on every positive even row and for every nonnegative height.
The optimizer property is not needed once E_A is normalized. -/
theorem criticalAlternatingTrial_manuscript_moment {D : ℕ} [NeZero D]
    (A : Bool → Matrix (Fin D) (Fin D) ℂ)
    (hA : criticalTrialE_singularNorm A = 1) (j k : ℕ) :
    let q := Real.exp (-2 * criticalSquareCoupling)
    let ψ := criticalAlternatingTrial A (k+1)
    let T := (criticalPeriodicTransfer (2*(k+1)) q).map Complex.ofRealHom
    let C := criticalTrialColumn q A j
    ((∑ a, star (ψ a) * ((T^j).mulVec ψ) a) = Matrix.trace ((C*Cᴴ)^(k+1))) ∧
      1 ≤ (∑ a, Complex.normSq (ψ a)) ∧
      (∑ a, Complex.normSq (ψ a)) ≤ (D : ℝ)^2 := by
  dsimp
  let q := Real.exp (-2 * criticalSquareCoupling)
  have hq₀ : 0 < q := Real.exp_pos _
  have hq₁ : q < 1 := Real.exp_lt_one_iff.mpr (by linarith [criticalSquareCoupling_pos])
  have hq : q^2 ≤ 1 := le_of_lt (by nlinarith only [mul_pos hq₀ (sub_pos.mpr hq₁), hq₁])
  exact ⟨criticalAlternatingTrial_transferMoment_trace q hq A j k,
    criticalAlternatingTrial_normSq_bounds A hA k⟩

end CornerActualScan
end IsingInAField
