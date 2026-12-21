import IsingInAField.CriticalFoldingActualLiminf

open Filter
open scoped Topology
namespace IsingInAField
namespace CornerActualScan

/-- The real-valued pressure exponents are eventually bounded from
some finite constant below and by any constant above 24. In particular
the conditional completeness premises of liminf≤limsup hold. -/
theorem criticalFolding_exponent_eventually_bounded :
    (atTop : Filter ℕ).IsBoundedUnder (· ≤ ·) criticalTrialPressureExponent ∧
    (atTop : Filter ℕ).IsBoundedUnder (· ≥ ·) criticalTrialPressureExponent := by
  constructor
  · exact isBoundedUnder_of_eventually_le
      ((criticalTrialPressureExponent_eventually_lt (c:=25) (by norm_num)).mono fun _ h => h.le)
  · apply isBoundedUnder_of_eventually_ge (a:=min 0 (-Real.log (criticalTrialDelta 1)))
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1 : ℝ)), eventually_ge_atTop (1 : ℕ)] with D hlog hD
    letI : NeZero D := ⟨by omega⟩
    letI : NeZero (1 : ℕ) := ⟨by decide⟩
    change 1≤Real.log (D : ℝ) at hlog
    unfold criticalTrialPressureExponent
    apply (le_div_iff₀ (show 0<Real.log (D : ℝ) by linarith)).mpr
    have hlog' := Real.log_le_log (criticalTrialDelta_pos D) (criticalTrialDelta_antitone hD)
    let k := min 0 (-Real.log (criticalTrialDelta 1))
    calc
      k*Real.log (D : ℝ) ≤ k*1 := mul_le_mul_of_nonpos_left hlog (min_le_left _ _)
      _ = k := mul_one _
      _ ≤ -Real.log (criticalTrialDelta 1) := min_le_right _ _
      _ ≤ _ := neg_le_neg hlog'

/-- E23's precise limit chain in the actual torus pressure convention. -/
theorem criticalFolding_manuscript_limit_chain :
    12/(1+2*Real.sqrt 6) ≤ liminf criticalTrialPressureExponent atTop ∧
    liminf criticalTrialPressureExponent atTop ≤ limsup criticalTrialPressureExponent atTop ∧
    limsup criticalTrialPressureExponent atTop ≤ 24 := by
  obtain ⟨hu,hd⟩ := criticalFolding_exponent_eventually_bounded
  exact ⟨criticalFolding_actual_liminf,liminf_le_limsup hu hd,criticalTrialPressureExponent_limsup_le⟩

/-- Full statement of Theorem main of E23 (positive integer bond
dimensions; the variational definition does not assign a trial at D=0). -/
theorem criticalFolding_manuscript_main :
    (∀ D : ℕ, 0<D → 0<criticalTrialDelta D) ∧
    12/(1+2*Real.sqrt 6) ≤ liminf criticalTrialPressureExponent atTop ∧
    liminf criticalTrialPressureExponent atTop ≤ limsup criticalTrialPressureExponent atTop ∧
    limsup criticalTrialPressureExponent atTop ≤ 24 := by
  refine ⟨?_,criticalFolding_manuscript_limit_chain⟩
  intro D hD
  letI : NeZero D := ⟨hD.ne'⟩
  exact criticalTrialDelta_pos D

end CornerActualScan
end IsingInAField
