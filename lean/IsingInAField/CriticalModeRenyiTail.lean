import IsingInAField.CriticalModeFractionalMoment
import IsingInAField.CriticalRenyiSmallMode

open Set

namespace IsingInAField
namespace CornerActualScan

/-- A finite mode count bound controls the Rényi contribution from
modes below a cutoff, uniformly in the size of the indexing type. -/
theorem critical_mode_renyi_tail {α : ℝ} (hα : 0 < α) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] (s : ι → ℝ)
      (hs₀ : ∀ i, 0 ≤ s i) (hs₁ : ∀ i, s i ≤ 1)
      {C δ : ℝ}, 0 ≤ C → 0 ≤ δ →
      (∀ t ∈ Ioo (0 : ℝ) 1,
        ((Finset.univ.filter (fun i => t < s i)).card : ℝ) ≤ C*t^(-(min α 1/2))) →
      (∑ i with s i ≤ δ, |criticalCrossRenyi α (s i)|) ≤
        K*C*δ^(min α 1) := by
  classical
  let b := min α 1
  have hb : 0 < b := lt_min hα zero_lt_one
  let D := |(1-α)⁻¹| * (1+α)
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨2*D, by positivity, ?_⟩
  intro ι _ s hs₀ hs₁ C δ hC hδ hc
  have hm := critical_mode_fractional_moment s hs₀ hs₁
    (show 0 ≤ b/2 by positivity) (show b/2 < b by linarith) hc
  have hcoef : C*b/(b-b/2) = 2*C := by
    have he : b-b/2=b/2 := by ring
    rw [he]
    field_simp [hb.ne']
    <;> ring
  rw [hcoef] at hm
  calc
    _ ≤ ∑ i with s i ≤ δ, D*δ^b*(s i)^b := by
      apply Finset.sum_le_sum
      intro i hi
      have hcut := (Finset.mem_filter.mp hi).2
      have hsi : (s i)^b ≤ δ^b := Real.rpow_le_rpow (hs₀ i) hcut hb.le
      calc
        _ ≤ D*(s i)^(2*b) := criticalCrossRenyi_rpow_bound hα (hs₀ i) (hs₁ i)
        _ = D*(s i)^b*(s i)^b := by
          rw [two_mul,Real.rpow_add_of_nonneg (hs₀ i) hb.le hb.le,← mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsi hD)
          (Real.rpow_nonneg (hs₀ i) _)
    _ ≤ ∑ i, D*δ^b*(s i)^b := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro i _ _
      exact mul_nonneg (mul_nonneg hD (Real.rpow_nonneg hδ _)) (Real.rpow_nonneg (hs₀ i) _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      calc
        _ ≤ (D*δ^b)*(2*C) := mul_le_mul_of_nonneg_left hm (mul_nonneg hD (Real.rpow_nonneg hδ _))
        _ = _ := by ring

end CornerActualScan
end IsingInAField
