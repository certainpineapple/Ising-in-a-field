import IsingInAField.CriticalEqualArcRemainderPower
import IsingInAField.CriticalPrefixCrossCountLimit

open Matrix Filter
open scoped Topology

namespace IsingInAField
namespace CornerActualScan

/-- At each fixed positive threshold the physical alternating-arc
cross block has precisely 2m times the one-corner limiting count
after division by log n, for fixed m and common arc length n→∞.
This is the first limit in the spectral-summation paragraph. -/
theorem criticalEqualArcCross_count_limit (m : ℕ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ =>
      ((criticalSingularHigh (criticalEqualArcCross m n) t).card : ℝ)/Real.log (n : ℝ))
      atTop (𝓝 ((2*(m : ℝ))*criticalHilbertThresholdDensity t)) := by
  let A := criticalEqualArcCross m
  let b (n : ℕ) := n/2
  let H (n : ℕ) := criticalEqualArcHilbertCore m n (b n) (show 2*b n ≤ n by unfold b; omega)
  have hb : Tendsto b atTop atTop := Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0)
  have hH (s : ℝ) (hs : 0 < s) :
      Tendsto (fun n => ((criticalSingularHigh (H n) s).card : ℝ)/Real.log (n : ℝ))
        atTop (𝓝 ((2*(m : ℝ))*criticalHilbertThresholdDensity s)) := by
    have hh := (((criticalHilbertThresholdCount_tendsto hs).comp hb).mul
      critical_log_half_nat_ratio).const_mul (2*(m : ℝ))
    simp only [mul_one] at hh
    apply hh.congr'
    filter_upwards [hb.eventually (eventually_ge_atTop (2 : ℕ))] with n hn
    have hlog : Real.log (b n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (show 1 < b n by omega))).ne'
    change (2*(m : ℝ)) * (((criticalHilbertThresholdCount (b n) s : ℝ)/Real.log (b n : ℝ)) *
      (Real.log (b n : ℝ)/Real.log (n : ℝ))) = _
    rw [criticalEqualArcHilbertCore_count _ _ _ _ hs.le]
    simp only [Nat.cast_mul,Nat.cast_ofNat]
    unfold criticalHilbertThresholdCount
    field_simp [hlog]
  have hR (δ : ℝ) (hδ : 0 < δ) : ∃ K : ℕ, ∀ n,
      (criticalSingularHigh (A n-H n) δ).card ≤ K := by
    obtain ⟨C,hC,h⟩ := criticalEqualArcCross_remainder_power (show (0 : ℝ) < 1 by norm_num) m
    let d := min δ 1
    let K := ⌈C*d^(-(1 : ℝ))⌉₊
    have hd : 0 < d := lt_min hδ zero_lt_one
    refine ⟨max K m,fun n => ?_⟩
    by_cases h₂ : 2 ≤ n
    · have h₀ := h ⟨n,h₂⟩ d hd (min_le_right _ _)
      change ((criticalSingularHigh (A n-H n) d).card : ℝ) ≤ C*d^(-(1 : ℝ)) at h₀
      have hsub : criticalSingularHigh (A n-H n) δ ⊆ criticalSingularHigh (A n-H n) d :=
        fun i hi => (criticalSingularHigh_mem _ _ _).mpr
          ((min_le_left _ _).trans_lt ((criticalSingularHigh_mem _ _ _).mp hi))
      apply (Finset.card_le_card hsub).trans
      exact (show (criticalSingularHigh (A n-H n) d).card ≤ K by
        dsimp only [K]
        exact_mod_cast h₀.trans (Nat.le_ceil _)).trans (le_max_left _ _)
    · have hcard : (criticalSingularHigh (A n-H n) δ).card ≤ m*n := by
        simpa using Finset.card_le_univ (criticalSingularHigh (A n-H n) δ)
      exact hcard.trans ((by
        simpa using Nat.mul_le_mul_left m (show n ≤ 1 by omega) : m*n ≤ m).trans (le_max_right _ _))
  exact criticalSingular_count_perturbation_limit A H
    (fun s => (2*(m : ℝ))*criticalHilbertThresholdDensity s) hH hR ht
    ((criticalHilbertThresholdDensity_continuousAt ht).const_mul _)

end CornerActualScan
end IsingInAField
