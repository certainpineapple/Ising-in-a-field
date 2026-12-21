import IsingInAField.CriticalPhaseKernel
import IsingInAField.CriticalPhaseAffineKernel

open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- The continuous part of the critical phase symbol left after
subtracting the affine term responsible for the cosecant kernel. -/
noncomputable def criticalPhaseGridRemainder {L : ℕ} (j : Fin L) : ℂ :=
  criticalGridMultiplier true j -
    Complex.I * ((1-criticalMomentumAngle true j/Real.pi : ℝ) : ℂ)

private theorem critical_index_difference_not_dvd {L : ℕ} (i k : Fin L) (h : i ≠ k) :
    ¬ (L : ℤ) ∣ (i.val : ℤ) - k.val := by
  intro hd
  have hlt : (((i.val : ℤ) - k.val).natAbs : ℤ) < (L : ℤ) := by omega
  have hnat : L ∣ ((i.val : ℤ) - k.val).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr hd
  exact h (Fin.ext (by
    have := Nat.eq_zero_of_dvd_of_lt hnat (by exact_mod_cast hlt)
    omega))

/-- Exact singular part plus sampled continuous remainder, on each
off-diagonal entry of the physical critical matrix O. -/
theorem criticalPhaseMatrix_entry_split {L : ℕ} (i k : Fin L) (h : i ≠ k) :
    (criticalPhaseMatrix L true i k : ℂ) =
      -((L : ℂ)*(Real.sin (((i.val : ℝ)-k.val)*Real.pi/(L : ℝ)) : ℂ))⁻¹ +
      (L : ℂ)⁻¹ * ∑ j : Fin L, criticalPhaseGridRemainder j *
        fourier ((i.val : ℤ)-k.val) (criticalMomentumAngle true j : AddCircle (2*Real.pi)) := by
  let r := (i.val : ℤ)-k.val
  have hL : 0 < L := Nat.zero_lt_of_lt i.isLt
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
  have he (j : Fin L) :
      Complex.exp (((((i.val : ℝ) - k.val) * criticalMomentumAngle true j : ℝ) : ℂ) * Complex.I) =
        fourier r (criticalMomentumAngle true j : AddCircle (2*Real.pi)) := by
    rw [fourier_coe_apply]
    congr 1
    push_cast
    dsimp [r]
    push_cast
    field_simp
    ring
  rw [criticalPhaseMatrix_entry]
  simp_rw [he]
  have hs (j : Fin L) : criticalGridMultiplier true j =
      Complex.I * ((1-criticalMomentumAngle true j/Real.pi : ℝ) : ℂ) +
        criticalPhaseGridRemainder j := by
    unfold criticalPhaseGridRemainder
    abel
  simp_rw [hs,add_mul,Finset.sum_add_distrib,mul_add]
  rw [criticalPhase_affine_fourier hL r (critical_index_difference_not_dvd i k h)]
  dsimp [r]
  push_cast
  rfl

end CornerActualScan
end IsingInAField
