import IsingInAField.CriticalTrialStrictness
import IsingInAField.CriticalFoldingTailScaling
import IsingInAField.CriticalFoldingExponentChoice

open Filter
open scoped Topology
namespace IsingInAField
namespace CornerActualScan

/-- Converting an inverse square pressure bound at the selected width
D^b into a lower bound on the logarithmic pressure exponent. -/
theorem criticalFolding_liminf_of_inverse_square {b C : ℝ} (hb : 0<b) (hC : 0<C)
    (hd : ∀ᶠ D : ℕ in atTop,
      criticalTrialDelta D ≤ C/(criticalOverlapSelectedWidth 2 b D : ℝ)^2) :
    2*b ≤ liminf criticalTrialPressureExponent atTop := by
  let L (D : ℕ) := criticalOverlapSelectedWidth 2 b D
  have hL := criticalFolding_multFour_log_ratio hb
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hl : Tendsto (fun D : ℕ => Real.log C/Real.log (D : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hm : Tendsto (fun D : ℕ =>
      2*(Real.log (L D : ℝ)/Real.log (D : ℝ))-Real.log C/Real.log (D : ℝ)) atTop (𝓝 (2*b)) := by
    simpa only [sub_zero] using (hL.const_mul 2).sub hl
  have hcb := isCoboundedUnder_ge_of_eventually_le atTop
    ((criticalTrialPressureExponent_eventually_lt (c:=25) (by norm_num)).mono fun _ hh => hh.le)
  by_contra! hbad
  obtain ⟨y,hy0,hy⟩ := exists_between hbad
  apply (not_le_of_gt hy0) (le_liminf_of_le hcb ?_)
  apply Filter.Eventually.mono _ (fun _ h => le_of_lt h)
  filter_upwards [hd,hm.eventually (lt_mem_nhds hy),eventually_ge_atTop (2 : ℕ)]
    with D hd hy' hD
  letI : NeZero D := ⟨by omega⟩
  have hD0 : (1 : ℝ)<D := by exact_mod_cast (show 1<D by omega)
  have hDp : (0 : ℝ)<D := by linarith
  have hlogD := Real.log_pos hD0
  have hLp := (Real.rpow_pos_of_pos hDp b).trans_le
    (criticalOverlapSelectedWidth_spec (by decide : 0<2) b D).2.1
  have hlogδ := Real.log_le_log (criticalTrialDelta_pos D) hd
  rw [Real.log_div hC.ne' (by positivity),Real.log_pow] at hlogδ
  refine hy'.trans_le ?_
  unfold criticalTrialPressureExponent
  rw [← mul_div_assoc,← sub_div]
  apply (div_le_div_iff_of_pos_right hlogD).mpr
  push_cast at hlogδ
  linarith only [hlogδ]

/-- Scalar end of the optimization: if the inverse-square estimate has
been proved throughout the admissible b interval, the manuscript's exact
lower exponent follows. It assumes rather than asserts that estimate. -/
theorem criticalFolding_liminf_optimal_conditional
    (H : ∀ b : ℝ, 0<b → b < ((1+2*Real.sqrt 6)/6)⁻¹ →
      ∃ C : ℝ, 0<C ∧ ∀ᶠ D : ℕ in atTop,
        criticalTrialDelta D ≤ C/(criticalOverlapSelectedWidth 2 b D : ℝ)^2) :
    12/(1+2*Real.sqrt 6) ≤ liminf criticalTrialPressureExponent atTop := by
  let k := (1+2*Real.sqrt 6)/6
  have hk : 0<k := by dsimp [k]; positivity
  have he : 12/(1+2*Real.sqrt 6)=2*k⁻¹ := by
    dsimp [k]
    field_simp [show 1+2*Real.sqrt 6 ≠ 0 by positivity]
    <;> ring
  rw [he]
  by_contra! hg
  let z := liminf criticalTrialPressureExponent atTop
  have hmax : max 0 (z/2)<k⁻¹ := max_lt (inv_pos.mpr hk) (by dsimp [z]; linarith)
  obtain ⟨b,hb0,hb⟩ := exists_between hmax
  have hb' : 0<b := (le_max_left _ _).trans_lt hb0
  obtain ⟨C,hC,h⟩ := H b hb' hb
  have hlo := criticalFolding_liminf_of_inverse_square hb' hC h
  have hh : z/2<b := (le_max_right _ _).trans_lt hb0
  change 2*b≤z at hlo
  linarith

end CornerActualScan
end IsingInAField
