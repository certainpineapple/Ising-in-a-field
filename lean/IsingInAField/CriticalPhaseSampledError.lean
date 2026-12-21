import IsingInAField.CriticalPhaseInversePowerExpansion

namespace IsingInAField
namespace CornerActualScan

/-- The sampled alias error after truncating the inverse-frequency
expansion decays to the retained order at both ends of the period. -/
theorem criticalPhase_sampled_error_bound (P : ℕ) (hP : 1 ≤ P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L r : ℤ}, 0 < r → r < L →
      Summable (fun t : ℤ => (-1 : ℂ)^t * criticalPhaseInversePowerError P (r+t*L)) ∧
      ‖∑' t : ℤ, (-1 : ℂ)^t * criticalPhaseInversePowerError P (r+t*L)‖ ≤
        C * ((1/(r : ℝ)^(P+1)) + (1/((L-r : ℤ) : ℝ)^(P+1)) ) := by
  let K := (1/(2*Real.pi))*(‖criticalPhaseBoundaryDifference P‖+
    criticalPhaseOscillatoryBound (P+1))
  let S := ∑' k : ℕ, 1/((k : ℝ)+1)^(P+1)
  have hK : 0 ≤ K := by
    unfold K
    exact mul_nonneg (by positivity) (add_nonneg (norm_nonneg _)
      ((norm_nonneg _).trans (criticalPhaseOscillatoryIntegral_norm_le 0 (P+1))))
  have hS : 0 ≤ S := tsum_nonneg fun _ => by positivity
  refine ⟨K+2*K*S, by positivity, ?_⟩
  intro L r hr hrL
  let f := criticalPhaseInversePowerError P
  let u (t : ℤ) := (-1 : ℂ)^t * f (r+t*L)
  obtain ⟨hs,hb⟩ := criticalPhase_alias_inverse_power_bound hr hrL
    (show 2 ≤ P+1 by omega) hK f (fun _ hj => criticalPhaseInversePowerError_bound P hj)
  have hu (t : ℤ) : ‖u t‖ = ‖f (r+t*L)‖ := by
    have hsign : ‖(-1 : ℂ)^t‖ = 1 := by simp
    simp [u,norm_mul,hsign]
  have hsu : Summable (fun t => ‖u t‖) := by simpa only [hu] using hs
  have hp : (0 : ℝ) < r := by exact_mod_cast hr
  have hpr : (0 : ℝ) < ((L-r : ℤ) : ℝ) := by exact_mod_cast (show 0 < L-r by omega)
  have hrl : (r : ℝ) ≤ L := by exact_mod_cast hrL.le
  have hnear : (1/(L : ℝ)^(P+1)) ≤ 1/(r : ℝ)^(P+1) :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hp.le hrl _)
  refine ⟨hsu.of_norm,?_⟩
  change ‖∑' t, u t‖ ≤ _
  calc
    _ ≤ ∑' t, ‖u t‖ := norm_tsum_le_tsum_norm hsu
    _ ≤ _ := by
      simp only [hu]
      apply hb.trans
      change K / (r : ℝ)^(P+1) + K / ((L-r : ℤ) : ℝ)^(P+1)
          + 2*K/(L : ℝ)^(P+1)*S ≤ _
      have hscale := mul_le_mul_of_nonneg_left hnear (show 0 ≤ 2*K*S by positivity)
      have hextra : 0 ≤ 2*K*S*(1/((L-r : ℤ) : ℝ)^(P+1)) := by positivity
      simp only [div_eq_mul_inv,one_mul] at hscale hextra ⊢
      nlinarith only [hscale,hextra]

end CornerActualScan
end IsingInAField
