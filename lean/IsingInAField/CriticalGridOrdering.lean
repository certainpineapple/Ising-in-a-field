import IsingInAField.CriticalGridExpansion
import IsingInAField.CriticalDispersionEdge

open Filter
open scoped Topology

namespace IsingInAField
namespace CornerActualScan

theorem criticalGridTopEnergy_gap_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (L : ℕ), 0 < L →
      |criticalGridTopEnergy L true - criticalGridTopEnergy L false -
        Real.pi/(4*(L : ℝ))| ≤ K/(L : ℝ)^3 := by
  obtain ⟨K,hK,h⟩ := criticalGridTopEnergy_expansion
  refine ⟨2*K,by positivity,?_⟩
  intro L hL
  have hl : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have ht := h L hL true
  have hf := h L hL false
  simp only [if_true] at ht
  simp only [Bool.false_eq_true,if_false] at hf
  rw [abs_le] at ht hf ⊢
  have he : Real.pi/(12*(L : ℝ)) - (-Real.pi/(6*(L : ℝ))) =
      Real.pi/(4*(L : ℝ)) := by field_simp; ring
  constructor <;> linarith [ht.1,ht.2,hf.1,hf.2,he,
    show (2*K)/(L : ℝ)^3 = 2*(K/(L : ℝ)^3) by ring]

/-- The even top level exceeds the odd top, which exceeds every excited
even-parity level at sufficiently large width. -/
theorem criticalGridTopEnergy_eventually_order :
    ∀ᶠ L : ℕ in atTop, criticalGridTopEnergy L false < criticalGridTopEnergy L true ∧
      criticalGridTopEnergy L true - 2*criticalModeDispersion (Real.pi/(L : ℝ)) <
        criticalGridTopEnergy L false := by
  obtain ⟨K,hK,h⟩ := criticalGridTopEnergy_gap_bound
  have hp := Real.pi_pos
  have h0 := tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  have ht := (tendsto_const_div_atTop_nhds_zero_nat K).mul h0
  have hm := ht.eventually (eventually_lt_nhds (show (0 : ℝ) * 0 < Real.pi/8 by simpa using (div_pos Real.pi_pos (by norm_num : (0 : ℝ) < 8))))
  filter_upwards [eventually_ge_atTop (1 : ℕ), hm, criticalDispersion_edge_eventually] with L hL hm he
  have hl : 0 < (L : ℝ) := by exact_mod_cast hL
  have hsmall : K/(L : ℝ)^3 < Real.pi/(8*(L : ℝ)) := by
    have hmul := mul_lt_mul_of_pos_right hm (show 0 < (1 : ℝ)/(L : ℝ) by positivity)
    have h1 : K / (L : ℝ) * (1/(L : ℝ)) * (1/(L : ℝ)) = K / (L : ℝ)^3 := by ring
    have h2 : Real.pi / 8 * (1/(L : ℝ)) = Real.pi/(8*(L : ℝ)) := by ring
    rwa [h1,h2] at hmul
  have hbound := abs_le.mp (h L hL)
  have hp' : 0 < Real.pi/(L : ℝ) := by positivity
  have eq₁ : Real.pi/(4*(L : ℝ)) = (Real.pi/(L : ℝ))/4 := by ring
  have eq₂ : Real.pi/(8*(L : ℝ)) = (Real.pi/(L : ℝ))/8 := by ring
  constructor <;> linarith [hbound.1,hbound.2]

end CornerActualScan
end IsingInAField
