import IsingInAField.CriticalPhaseAsymptoticCoefficients

open Complex MeasureTheory Set
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- Absolute summability of the actual continuous periodic remainder's
Fourier series follows from two integrations by parts. -/
theorem criticalPhaseRemainderCircle_summable :
    Summable (fourierCoeff criticalPhaseRemainderCircle) := by
  let C := (1/(2*Real.pi)) * (‖criticalPhaseBoundaryDifference 1‖+criticalPhaseOscillatoryBound 2)
  have hb (n : ℤ) (hn : n ≠ 0) :
      ‖fourierCoeff criticalPhaseRemainderCircle n‖ ≤ C / (n.natAbs : ℝ)^2 := by
    have hr : -n ≠ 0 := neg_ne_zero.mpr hn
    have h := criticalPhaseOscillatoryIntegral_expansion hr 2
    dsimp only at h
    rw [Finset.sum_range_succ,Finset.sum_range_one,criticalPhaseBoundaryDifference_zero] at h
    simp only [pow_zero,mul_zero,zero_mul,zero_add,pow_one] at h
    have hco := criticalPhase_fourierCoeff_oscillatoryIntegral (-n)
    rw [neg_neg,h] at hco
    rw [hco,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    let u : ℂ := ((-(n : ℂ))*Complex.I)⁻¹
    have hu : ‖u‖ = (n.natAbs : ℝ)⁻¹ := by
      unfold u
      rw [norm_inv,norm_mul,norm_neg,Complex.norm_I,mul_one,← Complex.ofReal_intCast,
        Complex.norm_real,Real.norm_eq_abs,Int.cast_natAbs,Int.cast_abs]
    have hU : (((-n : ℤ) : ℂ)*Complex.I)⁻¹ = u := by simp [u]
    rw [hU]
    calc
      _ ≤ (1/(2*Real.pi))*(
          ‖(-u)*u*criticalPhaseBoundaryDifference 1‖ +
          ‖(-u)^2*criticalPhaseOscillatoryIntegral (-n) 2‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
      _ ≤ (1/(2*Real.pi))*(
          ((n.natAbs : ℝ)⁻¹)^2*‖criticalPhaseBoundaryDifference 1‖ +
          ((n.natAbs : ℝ)⁻¹)^2*criticalPhaseOscillatoryBound 2) := by
        simp only [norm_mul,norm_neg,norm_pow,hu,← pow_two]
        exact mul_le_mul_of_nonneg_left
          (add_le_add_left (mul_le_mul_of_nonneg_left
            (criticalPhaseOscillatoryIntegral_norm_le (-n) 2) (by positivity)) _) (by positivity)
      _ = _ := by unfold C; rw [div_eq_mul_inv,inv_pow]; ring
  have hmodel : Summable (fun k : ℕ => C / ((k : ℝ)+1)^2) := by
    have h := ((Real.summable_nat_pow_inv.mpr (by omega : 1<2)).mul_left C)
    simpa [Nat.cast_add,div_eq_mul_inv] using (summable_nat_add_iff 1).mpr h
  have hpos : Summable (fun k : ℕ => fourierCoeff criticalPhaseRemainderCircle (k+1 : ℕ)) := by
    refine Summable.of_norm_bounded _ hmodel fun k => ?_
    have hh := hb ((k+1 : ℕ) : ℤ) (by exact_mod_cast (Nat.succ_ne_zero k))
    rw [show (((k+1 : ℕ) : ℤ)).natAbs = k+1 from rfl] at hh
    simpa only [Nat.cast_add,Nat.cast_one] using hh
  have hneg : Summable (fun k : ℕ => fourierCoeff criticalPhaseRemainderCircle (-((k+1 : ℕ) : ℤ))) := by
    refine Summable.of_norm_bounded _ hmodel fun k => ?_
    have hh := hb (-((k+1 : ℕ) : ℤ)) (by exact_mod_cast (Nat.succ_ne_zero k))
    rw [Int.natAbs_neg,show (((k+1 : ℕ) : ℤ)).natAbs = k+1 from rfl] at hh
    simpa only [Nat.cast_add,Nat.cast_one] using hh
  exact Summable.of_nat_of_neg_add_one ((summable_nat_add_iff 1).mp hpos) (by simpa only [Nat.cast_add,Nat.cast_one] using hneg)

theorem criticalPhase_remainder_alias_absolute {L : ℕ} (hL : 0 < L) (r : ℤ) :
    HasSum (fun t : ℤ => (-1 : ℂ)^t *
      fourierCoeff criticalPhaseRemainderCircle (-(r+t*(L : ℤ))))
      ((L : ℂ)⁻¹ * ∑ j : Fin L, criticalPhaseGridRemainder j *
        fourier r (criticalMomentumAngle true j : AddCircle (2*Real.pi))) :=
  criticalPhase_remainder_alias_hasSum hL criticalPhaseRemainderCircle_summable r

end CornerActualScan
end IsingInAField
