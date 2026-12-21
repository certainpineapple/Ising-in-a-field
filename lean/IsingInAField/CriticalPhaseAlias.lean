import IsingInAField.CriticalPhaseRemainder

open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- The antiperiodic sample of a continuous symbol with absolutely
summable coefficients aliases each multiple of the grid size with sign
(-1) to the power of that multiple. -/
theorem criticalPhase_midpoint_alias_hasSum {L : ℕ} (hL : 0 < L)
    (f : C(AddCircle (2*Real.pi), ℂ)) (hf : Summable (fourierCoeff f)) (r : ℤ) :
    HasSum (fun t : ℤ => (-1 : ℂ)^t * fourierCoeff f (-(r+t*(L : ℤ))))
      ((L : ℂ)⁻¹ * ∑ j : Fin L,
        f (criticalMomentumAngle true j : AddCircle (2*Real.pi)) *
          fourier r (criticalMomentumAngle true j : AddCircle (2*Real.pi))) := by
  let θ (j : Fin L) : AddCircle (2*Real.pi) := criticalMomentumAngle true j
  let F (k : ℤ) : ℂ := fourierCoeff f k * ∑ j : Fin L, fourier (k+r) (θ j)
  have h₁ (j : Fin L) := (has_pointwise_sum_fourier_series_of_summable hf (θ j)).mul_right
    (fourier r (θ j))
  simp_rw [smul_eq_mul,mul_assoc,← fourier_add] at h₁
  have hF : HasSum F (∑ j : Fin L, f (θ j)*fourier r (θ j)) := by
    unfold F
    simp_rw [Finset.mul_sum]
    exact hasSum_sum fun j _ => h₁ j
  let q (t : ℤ) := -(r+t*(L : ℤ))
  have hLZ : (L : ℤ) ≠ 0 := by exact_mod_cast hL.ne'
  have hq : Function.Injective q := by
    intro t u h
    apply (mul_right_cancel₀ hLZ : t*(L : ℤ)=u*(L : ℤ) → t=u)
    unfold q at h
    linarith
  have hzero (k : ℤ) (hk : k ∉ Set.range q) : F k = 0 := by
    have hnd : ¬ (L : ℤ) ∣ k+r := by
      rintro ⟨t,ht⟩
      apply hk
      refine ⟨-t,?_⟩
      dsimp [q]
      nlinarith
    change fourierCoeff f k * (∑ j : Fin L,
      fourier (k+r) (criticalMomentumAngle true j : AddCircle (2*Real.pi))) = _
    rw [criticalMomentum_fourier_sum hL,if_neg hnd,mul_zero]
  have hs := ((hq.hasSum_iff hzero).mpr hF).mul_left ((L : ℂ)⁻¹)
  convert hs using 1
  funext t
  have ht : q t+r = (L : ℤ)*(-t) := by dsimp [q]; ring
  have hd : (L : ℤ) ∣ q t+r := ⟨-t,ht⟩
  have ht' : (q t+r)/(L : ℤ) = -t := by rw [ht,Int.mul_ediv_cancel_left _ hLZ]
  have hsign : (-1 : ℂ)^(-t) = (-1 : ℂ)^t := by
    rw [zpow_neg,← inv_zpow,inv_neg,inv_one]
  change (-1 : ℂ)^t * fourierCoeff f (q t) = (L : ℂ)⁻¹ * (fourierCoeff f (q t) * ∑ j : Fin L,
    fourier (q t+r) (criticalMomentumAngle true j : AddCircle (2*Real.pi)))
  rw [criticalMomentum_fourier_sum hL,if_pos hd,if_pos rfl,ht',hsign]
  have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  field_simp
  ring

/-- Alias expansion for the physical phase remainder at a matrix entry. -/
theorem criticalPhase_remainder_alias_hasSum {L : ℕ} (hL : 0 < L)
    (hf : Summable (fourierCoeff criticalPhaseRemainderCircle)) (r : ℤ) :
    HasSum (fun t : ℤ => (-1 : ℂ)^t *
      fourierCoeff criticalPhaseRemainderCircle (-(r+t*(L : ℤ))))
      ((L : ℂ)⁻¹ * ∑ j : Fin L, criticalPhaseGridRemainder j *
        fourier r (criticalMomentumAngle true j : AddCircle (2*Real.pi))) := by
  simpa only [criticalPhaseRemainderCircle_grid] using
    criticalPhase_midpoint_alias_hasSum hL criticalPhaseRemainderCircle hf r

end CornerActualScan
end IsingInAField
