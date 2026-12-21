import IsingInAField.CriticalPhaseSampledError
import IsingInAField.CriticalPhaseInversePowerAlias
import IsingInAField.CriticalPhaseRemainderSummable

open Complex

namespace IsingInAField
namespace CornerActualScan

/-- The actual sampled Fourier remainder, of circumference L. -/
noncomputable def criticalPhaseSampledRemainder (L : ℕ) (r : ℤ) : ℂ :=
  (L : ℂ)⁻¹ * ∑ j : Fin L, criticalPhaseGridRemainder j *
    fourier r (criticalMomentumAngle true j : AddCircle (2*Real.pi))

/-- Each inverse-frequency monomial contributes two nearby poles
and an analytic far-alias profile. -/
noncomputable def criticalPhaseAliasProfile (L r : ℤ) (p : ℕ) : ℂ :=
  (r : ℂ)⁻¹^p - (((r-L : ℤ) : ℂ)⁻¹^p) +
    (L : ℂ)⁻¹^p * criticalPhaseFarPower p ((r : ℂ)/(L : ℂ))

theorem criticalPhaseSampledRemainder_expand (P : ℕ) (hP : 1 ≤ P) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {L : ℕ} {r : ℤ}, 0 < r → r < L →
      ‖criticalPhaseSampledRemainder L r -
        ∑ j ∈ Finset.range P, criticalPhaseInversePowerCoeff j *
          criticalPhaseAliasProfile L r (j+1)‖ ≤
        C * (1/(r : ℝ)^(P+1) + 1/(((L : ℤ)-r : ℤ) : ℝ)^(P+1)) := by
  obtain ⟨C,hC,herr⟩ := criticalPhase_sampled_error_bound P hP
  refine ⟨C,hC,?_⟩
  intro L r hr hrL
  have hL : 0 < L := by exact_mod_cast (hr.trans hrL)
  obtain ⟨hs,hbound⟩ := herr hr hrL
  let term (j : ℕ) (t : ℤ) := criticalPhaseInversePowerCoeff j *
    ((-1 : ℂ)^t * ((r+t*(L : ℤ) : ℤ) : ℂ)⁻¹^(j+1))
  have hsum (j : ℕ) : Summable (term j) := by
    by_cases hj : j=0
    · simpa [term,hj,criticalPhaseInversePowerCoeff_zero] using
        (summable_zero : Summable (fun _ : ℤ => (0 : ℂ)))
    have hnorm (k : ℤ) : ‖((k : ℂ)⁻¹)^(j+1)‖ = 1/(k.natAbs : ℝ)^(j+1) := by
      rw [norm_pow,norm_inv,← Complex.ofReal_intCast,Complex.norm_real,Real.norm_eq_abs,
        Int.cast_natAbs,Int.cast_abs,one_div,inv_pow]
    have h := (criticalPhase_alias_inverse_power_bound hr hrL (show 2 ≤ j+1 by omega)
      zero_le_one (fun k => ((k : ℂ)⁻¹)^(j+1)) (fun k _ => (hnorm k).le)).1
    apply Summable.mul_left
    apply Summable.of_norm_bounded _ h
    intro t
    have hsign : ‖(-1 : ℂ)^t‖ = 1 := by simp
    simp [norm_mul,hsign]
  have ht (j : ℕ) : (∑' t, term j t) =
      criticalPhaseInversePowerCoeff j * criticalPhaseAliasProfile L r (j+1) := by
    by_cases hj : j=0
    · simp [term,hj,criticalPhaseInversePowerCoeff_zero]
    unfold term criticalPhaseAliasProfile
    rw [tsum_mul_left,criticalPhase_inverse_power_alias_split hr hrL (by omega)]
  have he (t : ℤ) :
      (-1 : ℂ)^t * fourierCoeff criticalPhaseRemainderCircle (-(r+t*(L : ℤ))) =
        (-1 : ℂ)^t * criticalPhaseInversePowerError P (r+t*L) +
          ∑ j ∈ Finset.range P, term j t := by
    unfold criticalPhaseInversePowerError term
    simp only [mul_sub,Finset.mul_sum]
    have hm : (∑ j ∈ Finset.range P, (-1 : ℂ)^t *
          (criticalPhaseInversePowerCoeff j * (((r+t*(L : ℤ) : ℤ) : ℂ)⁻¹)^(j+1))) =
        ∑ j ∈ Finset.range P, criticalPhaseInversePowerCoeff j *
          ((-1 : ℂ)^t * (((r+t*(L : ℤ) : ℤ) : ℂ)⁻¹)^(j+1)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [hm,sub_add_cancel]
  rw [criticalPhaseSampledRemainder,← (criticalPhase_remainder_alias_absolute hL r).tsum_eq]
  simp_rw [he]
  have hfin (E : Finset ℕ) : HasSum (fun t => ∑ j ∈ E, term j t)
      (∑ j ∈ E, criticalPhaseInversePowerCoeff j * criticalPhaseAliasProfile L r (j+1)) := by
    classical
    induction E using Finset.induction_on with
    | empty => simpa using (hasSum_zero : HasSum (fun _ : ℤ => (0 : ℂ)) 0)
    | @insert j E hj ih =>
      simp only [Finset.sum_insert hj]
      exact ((ht j) ▸ (hsum j).hasSum).add ih
  rw [(hs.hasSum.add (hfin (Finset.range P))).tsum_eq]
  rw [add_sub_cancel_right]
  exact hbound

end CornerActualScan
end IsingInAField
