import IsingInAField.CriticalDispersionGrid
import IsingInAField.CriticalSignedEnergyBounds

open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- Fourier sampling formula for the physical half grid sum. -/
theorem criticalGridTopEnergy_hasSum {L : ℕ} (hL : 0 < L) (anti : Bool) :
    HasSum (fun t : ℤ => ((L : ℝ)/2) * (if anti then (-1 : ℝ)^t else 1) *
      criticalDispersionCosineCoeff ((L : ℤ)*t).natAbs)
      (criticalGridTopEnergy L anti) := by
  let F (r : ℤ) : ℂ := fourierCoeff criticalDispersionCircle r *
    ∑ j : Fin L, fourier r (criticalMomentumAngle anti j : AddCircle (2*Real.pi))
  let q (t : ℤ) := (L : ℤ)*t
  have hLZ : (L : ℤ) ≠ 0 := by exact_mod_cast hL.ne'
  have hq : Function.Injective q := fun _ _ h => mul_left_cancel₀ hLZ h
  have hzero (r : ℤ) (hr : r ∉ Set.range q) : F r = 0 := by
    have hnd : ¬ (L : ℤ) ∣ r := fun ⟨t,ht⟩ => hr ⟨t,ht.symm⟩
    change fourierCoeff criticalDispersionCircle r *
      (∑ j : Fin L, fourier r (criticalMomentumAngle anti j : AddCircle (2*Real.pi))) = 0
    rw [criticalMomentum_fourier_sum hL,if_neg hnd,mul_zero]
  have hs := (hq.hasSum_iff hzero).mpr (criticalDispersionGrid_hasSum (L := L) anti)
  have hc := (Complex.reCLM.hasSum hs).div_const 2
  convert hc using 1
  · funext t
    have hd : (L : ℤ) ∣ q t := ⟨t,rfl⟩
    have hdiv : q t / (L : ℤ) = t := Int.mul_ediv_cancel_left _ hLZ
    simp only [Function.comp_def,F,criticalMomentum_fourier_sum hL,if_pos hd,hdiv,
      criticalDispersionCircle_fourierCoeff,Complex.reCLM_apply]
    cases anti
    · simp [Complex.mul_re]
      ring
    · simp only [if_true]
      rw [← Complex.ofReal_one,← Complex.ofReal_neg,← Complex.ofReal_zpow,
        ← Complex.ofReal_natCast,← Complex.ofReal_mul,← Complex.ofReal_mul,Complex.ofReal_re]
      ring
  · simp [criticalGridTopEnergy,div_eq_mul_inv,mul_comm]

end CornerActualScan
end IsingInAField
