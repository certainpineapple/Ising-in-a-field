import IsingInAField.CriticalAnalyticPolynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeries

open Complex Metric Set

namespace IsingInAField
namespace CornerActualScan

/-- The two families of aliases other than the nearest frequencies.
The normalization has already placed the separation in [0,1]. -/
noncomputable def criticalPhaseFarPowerTerm (p k : ℕ) (z : ℂ) : ℂ :=
  (-1 : ℂ)^(k+1)*(z+(k+1 : ℕ))⁻¹^p +
    (-1 : ℂ)^(k+2)*(z-(k+2 : ℕ))⁻¹^p

noncomputable def criticalPhaseFarPower (p : ℕ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, criticalPhaseFarPowerTerm p k z

private theorem criticalPhaseFarPower_denominator {z : ℂ} (hz : z ∈ ball (1/2 : ℂ) 1) (k : ℕ) :
    ((k : ℝ)+1)/2 ≤ ‖z+(k+1 : ℕ)‖ ∧
    ((k : ℝ)+1)/2 ≤ ‖z-(k+2 : ℕ)‖ := by
  have hb : ‖z-(1/2 : ℂ)‖ < 1 := by simpa only [mem_ball,dist_eq_norm] using hz
  have habs := (Complex.abs_re_le_norm (z-(1/2 : ℂ))).trans_lt hb
  rw [Complex.sub_re,show ((1/2 : ℂ)).re = 1/2 by norm_num [Complex.div_re]] at habs
  have h := abs_lt.mp habs
  constructor
  · refine (show ((k : ℝ)+1)/2 ≤ (z+(k+1 : ℕ)).re by
      simp [Complex.add_re]; linarith [show (0:ℝ) ≤ k by positivity]).trans ?_
    exact (le_abs_self _).trans (Complex.abs_re_le_norm _)
  · refine (show ((k : ℝ)+1)/2 ≤ -(z-(k+2 : ℕ)).re by
      simp [Complex.sub_re]; linarith [show (0:ℝ) ≤ k by positivity]).trans ?_
    exact (neg_le_abs _).trans (Complex.abs_re_le_norm _)

private theorem criticalPhaseFarPower_norm_bound (p k : ℕ) {z : ℂ}
    (hz : z ∈ ball (1/2 : ℂ) 1) :
    ‖criticalPhaseFarPowerTerm p k z‖ ≤ 2*(2 : ℝ)^p/((k : ℝ)+1)^p := by
  have ⟨ha,hb⟩ := criticalPhaseFarPower_denominator hz k
  have hc : 0 < ((k : ℝ)+1)/2 := by positivity
  have hpow (w : ℂ) (h : ((k : ℝ)+1)/2 ≤ ‖w‖) :
      ‖w⁻¹^p‖ ≤ (2 : ℝ)^p/((k : ℝ)+1)^p := by
    rw [norm_pow,norm_inv,← div_pow]
    apply pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _))
    rw [← one_div]
    exact (one_div_le_one_div_of_le hc h).trans_eq (by field_simp <;> ring)
  unfold criticalPhaseFarPowerTerm
  refine (norm_add_le _ _).trans ?_
  have hsign (n : ℕ) : ‖(-1 : ℂ)^n‖ = 1 := by simp
  simp only [norm_mul,hsign,one_mul]
  exact (add_le_add (hpow _ ha) (hpow _ hb)).trans_eq (by rw [← add_div,two_mul])

/-- The far aliases are holomorphic on one common disk, so the
polynomial rank estimate applies uniformly in the finite width. -/
theorem criticalPhaseFarPower_differentiableOn (p : ℕ) (hp : 2 ≤ p) :
    DifferentiableOn ℂ (criticalPhaseFarPower p) (ball (1/2 : ℂ) 1) := by
  have hsum : Summable (fun k : ℕ => 2*(2 : ℝ)^p/((k : ℝ)+1)^p) := by
    have h := (Real.summable_nat_pow_inv.mpr (show 1 < p by omega)).mul_left (2*(2:ℝ)^p)
    simpa [Nat.cast_add,div_eq_mul_inv] using (summable_nat_add_iff 1).mpr h
  apply Complex.differentiableOn_tsum_of_summable_norm hsum _ isOpen_ball
    (fun k z hz => criticalPhaseFarPower_norm_bound p k hz)
  intro k z hz
  have ⟨ha,hb⟩ := criticalPhaseFarPower_denominator hz k
  have hn : 0 < ((k : ℝ)+1)/2 := by positivity
  have he₁ : z+(k+1 : ℕ) ≠ 0 := norm_pos_iff.mp (hn.trans_le ha)
  have he₂ : z-(k+2 : ℕ) ≠ 0 := norm_pos_iff.mp (hn.trans_le hb)
  unfold criticalPhaseFarPowerTerm
  exact (((differentiableAt_const _).mul (((differentiableAt_id.add (differentiableAt_const _)).inv he₁).pow p)).add
    ((differentiableAt_const _).mul (((differentiableAt_id.sub (differentiableAt_const _)).inv he₂).pow p))).differentiableWithinAt

end CornerActualScan
end IsingInAField
