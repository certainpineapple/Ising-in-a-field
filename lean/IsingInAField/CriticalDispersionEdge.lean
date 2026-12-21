import IsingInAField.CriticalDispersionFourier
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic

open Filter
open scoped Topology

namespace IsingInAField
namespace CornerActualScan

/-- The first nonzero momentum samples the unit right derivative at zero. -/
theorem criticalDispersion_edge_slope :
    Tendsto (fun L : ℕ => criticalModeDispersion (Real.pi/(L : ℝ)) / (Real.pi/(L : ℝ)))
      atTop (𝓝 1) := by
  have ha : HasDerivAt criticalModeDispersion 1 0 := by
    simpa using criticalModeDispersion_hasDerivAt 0
  have hg : Tendsto (fun L : ℕ => Real.pi/(L : ℝ)) atTop (𝓝[>] (0 : ℝ)) := by
    rw [nhdsWithin, tendsto_inf]
    refine ⟨tendsto_const_div_atTop_nhds_zero_nat _,?_⟩
    rw [tendsto_principal]
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
    exact div_pos Real.pi_pos (by exact_mod_cast hL)
  have hh := ha.tendsto_slope_zero_right.comp hg
  simpa [Function.comp_def,criticalModeDispersion,Real.arsinh_zero,div_eq_mul_inv,mul_comm] using hh

theorem criticalDispersion_edge_eventually :
    ∀ᶠ L : ℕ in atTop, Real.pi/(L : ℝ) <
      2*criticalModeDispersion (Real.pi/(L : ℝ)) := by
  have he := criticalDispersion_edge_slope.eventually
    (eventually_gt_nhds (show (1/2 : ℝ) < 1 by norm_num))
  filter_upwards [he,eventually_ge_atTop (1 : ℕ)] with L h hL
  have hp : 0 < Real.pi/(L : ℝ) := div_pos Real.pi_pos (by exact_mod_cast hL)
  have h' := (lt_div_iff₀ hp).mp h
  linarith

end CornerActualScan
end IsingInAField
