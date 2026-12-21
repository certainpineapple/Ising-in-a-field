import IsingInAField.CriticalPhaseSampledPeriod
import IsingInAField.CriticalPrefixInversePowerCount

open Matrix Complex

namespace IsingInAField
namespace CornerActualScan

/-- The directed distance from the prefix to the complement through
the first interface. -/
def criticalPrefixDirectedDistance {m n : ℕ} (i : Fin m) (j : Fin n) : ℤ :=
  (m : ℤ)+j.val-i.val

theorem criticalPrefixDirectedDistance_endpoints {m n : ℕ} (i : Fin m) (j : Fin n) :
    criticalPrefixDirectedDistance i j = (i.rev.val : ℤ)+j.val+1 ∧
      ((m+n : ℕ) : ℤ)-criticalPrefixDirectedDistance i j = (i.val : ℤ)+j.rev.val+1 := by
  have hi : ((i.rev.val : ℤ)+i.val+1) = m := by
    exact_mod_cast (show i.rev.val+i.val+1=m by rw [Fin.val_rev]; have := i.isLt; omega)
  have hj : ((j.rev.val : ℤ)+j.val+1) = n := by
    exact_mod_cast (show j.rev.val+j.val+1=n by rw [Fin.val_rev]; have := j.isLt; omega)
  unfold criticalPrefixDirectedDistance
  push_cast
  constructor <;> omega

/-- The actual signed Fourier residual once every alias power up to P
has been accounted for. -/
noncomputable def criticalPrefixSampledResidual (m n P : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j =>
    let r := criticalPrefixDirectedDistance i j
    (criticalPhaseSampledRemainder (m+n) (-r) +
      ∑ j ∈ Finset.range P, criticalPhaseInversePowerCoeff j *
        criticalPhaseAliasProfile (m+n : ℕ) ((m+n : ℕ)-r) (j+1)).re

/-- Uniform power-threshold rank bound for the prefix residual, with
arbitrarily high powers available by expanding the sampled symbol. -/
theorem criticalPrefixSampledResidual_count (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m n q : ℕ), 0 < q →
      (criticalSingularHigh (criticalPrefixSampledResidual m n (p+1))
        (C/(q : ℝ)^p)).card ≤ 2*q := by
  obtain ⟨K,hK,herr⟩ := criticalPhaseSampledRemainder_expand (p+1) (by omega)
  refine ⟨2*K*(2*(Real.pi^2/6)),by positivity,?_⟩
  intro m n q hq
  have hC := criticalPrefix_inverse_power_count (criticalPrefixSampledResidual m n (p+1))
    hK p (q := q) ?_ hq
  · convert hC using 2 <;> ring
  · intro i j
    let r := criticalPrefixDirectedDistance i j
    let L := m+n
    have hL : 0 < L := by unfold L; have := i.isLt; omega
    obtain ⟨h₀,h₁⟩ := criticalPrefixDirectedDistance_endpoints i j
    change r = _ at h₀
    change (L : ℤ)-r = _ at h₁
    have h₀p : 0 < r := by rw [h₀]; positivity
    have h₁p : 0 < (L : ℤ)-r := by rw [h₁]; positivity
    have h₁L : (L : ℤ)-r < L := by omega
    have hp := criticalPhaseSampledRemainder_add_period hL (-r)
    rw [show -r+(L : ℤ) = (L : ℤ)-r by ring] at hp
    have he : criticalPhaseSampledRemainder L (-r) =
        -criticalPhaseSampledRemainder L ((L : ℤ)-r) := by rw [hp,neg_neg]
    have hh := herr h₁p h₁L
    have he₀ : (((L : ℤ)-r : ℤ) : ℝ) = (i.val : ℝ)+j.rev.val+1 := by rw [h₁]; push_cast; ring
    have he₁ : (((L : ℤ)-((L : ℤ)-r) : ℤ) : ℝ) = (i.rev.val : ℝ)+j.val+1 := by
      rw [sub_sub_cancel,h₀]
      push_cast
      ring
    rw [he₀,he₁] at hh
    change |(criticalPhaseSampledRemainder L (-r) + _).re| ≤ _
    rw [he]
    refine (Complex.abs_re_le_norm _).trans ?_
    let U := ∑ j ∈ Finset.range (p+1), criticalPhaseInversePowerCoeff j *
      criticalPhaseAliasProfile (L : ℕ) ((L : ℤ)-r) (j+1)
    let F := criticalPhaseSampledRemainder L ((L : ℤ)-r)
    change ‖-F+U‖ ≤ _
    rw [show -F+U = -(F-U) by ring,norm_neg]
    apply hh.trans_eq
    rw [show p+1+1 = p+2 by omega]
    rw [add_comm (1/((i.val : ℝ)+j.rev.val+1)^(p+2))]

end CornerActualScan
end IsingInAField
