import IsingInAField.CriticalPrefixCrossRemainder
import IsingInAField.CriticalHilbertThresholdDensity
import IsingInAField.CriticalSingularPerturbationLimit

open Matrix Filter
open scoped Topology

namespace IsingInAField
namespace CornerActualScan

theorem critical_log_half_nat_ratio :
    Tendsto (fun m : ℕ => Real.log ((m/2 : ℕ) : ℝ)/Real.log (m : ℝ)) atTop (𝓝 1) := by
  have hbelow : Tendsto (fun m : ℕ => 1-Real.log 3/Real.log (m : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop) :
        Tendsto (fun m : ℕ => Real.log 3/Real.log (m : ℝ)) atTop (𝓝 0))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hbelow tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
    have hmR : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    have hlog : 0 < Real.log (m : ℝ) := Real.log_pos hmR
    have h₁ : (m : ℝ)/3 ≤ ((m/2 : ℕ) : ℝ) := by
      apply (div_le_iff₀ (by norm_num : (0 : ℝ)<3)).mpr
      exact_mod_cast (show m ≤ (m/2)*3 by omega)
    have h₂ := Real.log_le_log (show (0 : ℝ) < m/3 by positivity) h₁
    rw [Real.log_div (by positivity : (m : ℝ) ≠ 0) (by norm_num)] at h₂
    rw [← div_self hlog.ne',← sub_div]
    exact div_le_div_of_nonneg_right h₂ hlog.le
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with m hm
    have hmR : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    have hlog : 0 < Real.log (m : ℝ) := Real.log_pos hmR
    have hmH : (0 : ℝ) < ((m/2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m/2)
    exact (div_le_one hlog).mpr (Real.log_le_log hmH (by exact_mod_cast (show m/2 ≤ m by omega)))

/-- The physical prefix count tends to twice the Hilbert corner
density even when the longer arc grows at an arbitrary rate. -/
theorem criticalPrefixCross_count_limit (m n : ℕ → ℕ)
    (hm : ∀ k, 2 ≤ m k) (hn : ∀ k, m k ≤ n k)
    (hmInf : Tendsto m atTop atTop)
    (hmLog : Tendsto (fun k => Real.log (m k : ℝ)/Real.log (k : ℝ)) atTop (𝓝 1))
    {t : ℝ} (ht : 0 < t) :
    Tendsto (fun k => ((criticalSingularHigh
      (criticalReorderedPhaseCross (Equiv.refl (Fin (m k+n k)))) t).card : ℝ) /
        Real.log (k : ℝ)) atTop (𝓝 (2*criticalHilbertThresholdDensity t)) := by
  let A (k : ℕ) := criticalReorderedPhaseCross (Equiv.refl (Fin (m k+n k)))
  let b (k : ℕ) := m k/2
  let B (k : ℕ) := criticalPrefixHilbertCore
    (show 2*b k ≤ m k by unfold b; omega)
    (show 2*b k ≤ n k by have := hn k; unfold b; omega)
  have hb : Tendsto b atTop atTop := (Nat.tendsto_div_const_atTop (by decide : 2 ≠ 0)).comp hmInf
  have hhalf := critical_log_half_nat_ratio.comp hmInf
  have hnorm : Tendsto (fun k => Real.log (b k : ℝ)/Real.log (k : ℝ)) atTop (𝓝 1) := by
    have hh := hhalf.mul hmLog
    simp only [one_mul] at hh
    apply hh.congr'
    filter_upwards [hmInf.eventually (eventually_ge_atTop (2 : ℕ))] with k hk
    have hl : Real.log (m k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < m k by omega))).ne'
    change (Real.log (b k : ℝ)/Real.log (m k : ℝ)) *
      (Real.log (m k : ℝ)/Real.log (k : ℝ)) = _
    field_simp [hl]
  have hB (t : ℝ) (ht : 0 < t) :
      Tendsto (fun k => ((criticalSingularHigh (B k) t).card : ℝ)/Real.log (k : ℝ))
        atTop (𝓝 (2*criticalHilbertThresholdDensity t)) := by
    have hh := (((criticalHilbertThresholdCount_tendsto ht).comp hb).mul hnorm).const_mul 2
    simp only [mul_one] at hh
    apply hh.congr'
    filter_upwards [hb.eventually (eventually_ge_atTop (2 : ℕ))] with k hk
    have hl : Real.log (b k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < b k by omega))).ne'
    rw [criticalPrefixHilbertCore_count _ _ ht.le,Nat.cast_mul,Nat.cast_ofNat]
    change 2*( (criticalHilbertThresholdCount (b k) t : ℝ)/Real.log (b k : ℝ) *
      (Real.log (b k : ℝ)/Real.log (k : ℝ))) = _
    unfold criticalHilbertThresholdCount
    field_simp [hl]
  have hR (δ : ℝ) (hδ : 0 < δ) : ∃ K : ℕ, ∀ k,
      (criticalSingularHigh (A k-B k) δ).card ≤ K := by
    obtain ⟨C,hC,h⟩ := criticalPrefixCross_remainder_power (show (0 : ℝ) < 1 by norm_num)
    let d := min δ 1
    have hd : 0 < d := lt_min hδ zero_lt_one
    refine ⟨⌈C*d^(-(1 : ℝ))⌉₊,fun k => ?_⟩
    have hh := h (hm k) (hn k) hd (min_le_right _ _)
    have hsub : criticalSingularHigh (A k-B k) δ ⊆ criticalSingularHigh (A k-B k) d :=
      fun i hi => (criticalSingularHigh_mem _ _ _).mpr
        ((min_le_left _ _).trans_lt ((criticalSingularHigh_mem _ _ _).mp hi))
    refine (Finset.card_le_card hsub).trans ?_
    exact_mod_cast hh.trans (Nat.le_ceil _)
  exact criticalSingular_count_perturbation_limit A B
    (fun x => 2*criticalHilbertThresholdDensity x) hB hR ht
    ((criticalHilbertThresholdDensity_continuousAt ht).const_mul _)

end CornerActualScan
end IsingInAField
