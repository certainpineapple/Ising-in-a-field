import IsingInAField.CriticalDispersionCircle
import IsingInAField.CriticalMomentumFourierSum

open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

theorem criticalDispersionCircle_summable : Summable (fourierCoeff criticalDispersionCircle) := by
  obtain ⟨C,hC,hR⟩ := criticalDispersionCosineCoeff_remainder_bound
  have hs : Summable (fun r : ℕ => C / (r : ℝ)^4 + (1/Real.pi) / (r : ℝ)^2) := by
    simp_rw [div_eq_mul_inv]
    exact ((Real.summable_nat_pow_inv.mpr (by omega : 1 < 4)).mul_left C).add
      ((Real.summable_nat_pow_inv.mpr (by omega : 1 < 2)).mul_left _)
  have htail : Summable (fun r : ℕ => (criticalDispersionCosineCoeff (r+1) : ℂ)) := by
    refine Summable.of_norm_bounded _ ((summable_nat_add_iff 1).2 hs) fun r => ?_
    rw [Complex.norm_real,Real.norm_eq_abs]
    have hp : Real.pi * ((r+1 : ℕ) : ℝ)^2 > 0 := by positivity
    calc
      _ ≤ |criticalDispersionCosineCoeff (r+1) + 1/(Real.pi*((r+1 : ℕ) : ℝ)^2)| +
            |1/(Real.pi*((r+1 : ℕ) : ℝ)^2)| := by
        let a := criticalDispersionCosineCoeff (r+1)
        let b := 1/(Real.pi*((r+1 : ℕ) : ℝ)^2)
        have hh := abs_sub (a+b) b
        rw [add_sub_cancel_right] at hh
        exact hh
      _ ≤ _ := by
        rw [abs_of_pos (one_div_pos.mpr hp)]
        conv_rhs => rw [← div_mul_eq_div_div]
        exact add_le_add_right (hR (r+1) (by omega)) _
  have hh : Summable (fun n : ℤ => (criticalDispersionCosineCoeff n.natAbs : ℂ)) := by
    apply Summable.of_nat_of_neg_add_one
    · exact (summable_nat_add_iff 1).mp htail
    · exact htail
  exact hh.congr (fun n => (criticalDispersionCircle_fourierCoeff n).symm)

theorem criticalDispersionGrid_hasSum {L : ℕ} (anti : Bool) :
    HasSum (fun r : ℤ => fourierCoeff criticalDispersionCircle r *
      ∑ j : Fin L, fourier r (criticalMomentumAngle anti j : AddCircle (2*Real.pi)))
      (∑ j : Fin L, (criticalModeDispersion (criticalMomentumAngle anti j) : ℂ)) := by
  have h (j : Fin L) := has_pointwise_sum_fourier_series_of_summable
    criticalDispersionCircle_summable (criticalMomentumAngle anti j : AddCircle (2*Real.pi))
  simp_rw [criticalDispersionCircle_coe _ (criticalMomentumAngle_mem_Ico anti _),smul_eq_mul] at h
  simp_rw [Finset.mul_sum]
  exact hasSum_sum fun j _ => h j

end CornerActualScan
end IsingInAField
