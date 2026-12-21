import IsingInAField.CriticalOverlapSelectedLength
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter
open scoped Topology
namespace IsingInAField
namespace CornerActualScan

/-- A multiple of four selected by an exact ceiling, with the same leading
width D^b. Only the positivity of b is needed here. -/
theorem criticalFolding_multFour_width_ratio {b : ℝ} (hb : 0<b) :
    Tendsto (fun D : ℕ => (criticalOverlapSelectedWidth 2 b D : ℝ)/(D : ℝ)^b) atTop (𝓝 1) := by
  have hp := (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun D : ℕ => 4/(D : ℝ)^b) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using tendsto_const_nhds.add hsmall) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with D hD
    have hD0 : (0 : ℝ)<D := by exact_mod_cast (show 0<D by omega)
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hD0 b)).mpr
    simpa only [one_mul] using (criticalOverlapSelectedWidth_spec (by decide : 0<2) b D).2.1
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with D hD
    have hD0 : (0 : ℝ)<D := by exact_mod_cast (show 0<D by omega)
    have hp0 := Real.rpow_pos_of_pos hD0 b
    apply (div_le_iff₀ hp0).mpr
    have hh := (criticalOverlapSelectedWidth_spec (by decide : 0<2) b D).2.2.1.le
    norm_num at hh
    rw [add_mul,one_mul,div_mul_cancel₀ _ hp0.ne']
    exact hh

theorem criticalFolding_multFour_log_ratio {b : ℝ} (hb : 0<b) :
    Tendsto (fun D : ℕ => Real.log (criticalOverlapSelectedWidth 2 b D : ℝ)/
      Real.log (D : ℝ)) atTop (𝓝 b) := by
  let L (D : ℕ) := criticalOverlapSelectedWidth 2 b D
  have hR := criticalFolding_multFour_width_ratio hb
  have hcont := ((Real.continuousAt_log (show (1 : ℝ)≠0 by norm_num)).tendsto).comp hR
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hh : Tendsto (fun D : ℕ => Real.log ((L D : ℝ)/(D : ℝ)^b)/Real.log (D : ℝ)) atTop (𝓝 0) :=
    hcont.div_atTop hlog
  have h := hh.const_add b
  simp only [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with D hD
  have hD0 : (0 : ℝ)<D := by exact_mod_cast (show 0<D by omega)
  have hlog0 := (Real.log_pos (by exact_mod_cast (show 1 < D by omega) : (1 : ℝ)<D)).ne'
  have hp0 := Real.rpow_pos_of_pos hD0 b
  have hL0 := hp0.trans_le (criticalOverlapSelectedWidth_spec (by decide : 0<2) b D).2.1
  rw [Real.log_div hL0.ne' hp0.ne',Real.log_rpow hD0]
  field_simp [hlog0]
  <;> ring

/-- An entropy tail of the manuscript form is o(L⁻²) if and only as far
as needed here the chosen power b has strict slack in the cost bound. -/
theorem criticalFolding_scaled_tail_zero (τ : ℕ→ℝ) {b c u : ℝ}
    (hb : 0<b) (hu : 0<u) (hslack : (2+u*c)*b < u)
    (hτ0 : ∀ᶠ D in atTop, 0≤τ D)
    (hτ : ∀ᶠ D in atTop, τ D ≤
      Real.exp (u*(c*Real.log (criticalOverlapSelectedWidth 2 b D : ℝ)-Real.log (D : ℝ)))) :
    Tendsto (fun D : ℕ => (criticalOverlapSelectedWidth 2 b D : ℝ)^2 * τ D) atTop (𝓝 0) := by
  let L (D : ℕ) := criticalOverlapSelectedWidth 2 b D
  let e := (2+u*c)*b-u
  let η := -e/2
  have he : e<0 := sub_neg.mpr hslack
  have hη : 0<η := by dsimp [η]; linarith
  have hlim : Tendsto (fun D : ℕ =>
      (2+u*c)*(Real.log (L D : ℝ)/Real.log (D : ℝ))-u) atTop (𝓝 e) :=
    ((criticalFolding_multFour_log_ratio hb).const_mul (2+u*c)).sub tendsto_const_nhds
  have hupper := (tendsto_rpow_neg_atTop hη).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hτ0] with D hD
    exact mul_nonneg (sq_nonneg _) hD
  · filter_upwards [hτ,hlim.eventually (gt_mem_nhds (show e < -η by dsimp [η]; linarith)),
      eventually_ge_atTop (2 : ℕ)] with D hD hh hD2
    have hDr : (1:ℝ)<D := by exact_mod_cast (show 1<D by omega)
    have hD0 : (0:ℝ)<D := by linarith
    have hlg := Real.log_pos hDr
    have hL0 := (Real.rpow_pos_of_pos hD0 b).trans_le
      (criticalOverlapSelectedWidth_spec (by decide : 0<2) b D).2.1
    change (L D : ℝ)^2*τ D ≤ (D : ℝ)^(-η)
    refine (mul_le_mul_of_nonneg_left hD (sq_nonneg _)).trans ?_
    change (L D : ℝ)^2*Real.exp (u*(c*Real.log (L D : ℝ)-Real.log (D : ℝ))) ≤ _
    rw [← Real.rpow_natCast,Real.rpow_def_of_pos hL0,← Real.exp_add,Real.rpow_def_of_pos hD0]
    apply Real.exp_le_exp.mpr
    push_cast
    have hh' := mul_le_mul_of_nonneg_right hh.le hlg.le
    rw [sub_mul, mul_assoc, div_mul_cancel₀ _ hlg.ne'] at hh'
    linarith only [hh']

end CornerActualScan
end IsingInAField
