import IsingInAField.CriticalTrialMonotone
import IsingInAField.CriticalOverlapContradiction
import Mathlib.Order.LiminfLimsup

open Filter
open scoped Topology
namespace IsingInAField
namespace CornerActualScan

/-- The critical pressure deficit; the equality with the manuscript
p-(2K+log F_D) is the audited physical pressure normalization. -/
noncomputable def criticalTrialDelta (D : ℕ) : ℝ :=
  criticalBulkSpectralPressure-Real.log (criticalTrialFD D (Real.exp (-2*criticalSquareCoupling)))

theorem criticalTrialDelta_eq_pressure (D : ℕ) :
    ∃ p : ℝ, Tendsto (fun L : ℕ => windingTorusPressure L L 0 criticalSquareCoupling 0)
      atTop (𝓝 p) ∧ criticalTrialDelta D =
        p-(2*criticalSquareCoupling+Real.log (criticalTrialFD D (Real.exp (-2*criticalSquareCoupling)))) := by
  obtain ⟨p,hp,he⟩ := criticalBulkSpectralPressure_eq_physical
  refine ⟨p,hp,?_⟩
  unfold criticalTrialDelta
  rw [he]
  ring

theorem criticalTrialDelta_antitone {D E : ℕ} [NeZero D] [NeZero E] (h : D≤E) :
    criticalTrialDelta E ≤ criticalTrialDelta D := by
  unfold criticalTrialDelta
  exact sub_le_sub_left (Real.log_le_log (criticalTrialFD_pos _) (criticalTrialFD_mono h _)) _

/-- The deficit is strictly positive at every finite positive bond dimension,
not merely at sufficiently large dimensions. -/
theorem criticalTrialDelta_pos (D : ℕ) [NeZero D] : 0 < criticalTrialDelta D := by
  obtain ⟨m,hm,he⟩ := criticalTrial_error_gt_selectedWidth_eventually (b:=13) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  let E := max D N
  have hDE : D ≤ E := le_max_left _ _
  have hNE : N ≤ E := le_max_right _ _
  letI : NeZero E := ⟨by have := Nat.pos_of_ne_zero (NeZero.ne D); omega⟩
  have hE : Real.pi/(48*(criticalOverlapSelectedWidth m 13 E : ℝ)^2) < criticalTrialDelta E :=
    hN E hNE
  have hz : 0 ≤ Real.pi/(48*(criticalOverlapSelectedWidth m 13 E : ℝ)^2) := by positivity
  exact (hz.trans_lt hE).trans_le (criticalTrialDelta_antitone hDE)

noncomputable def criticalTrialPressureExponent (D : ℕ) : ℝ :=
  -Real.log (criticalTrialDelta D)/Real.log (D : ℝ)

/-- Any constant greater than 24 is an eventual upper bound. -/
theorem criticalTrialPressureExponent_eventually_lt {c : ℝ} (hc : 24<c) :
    ∀ᶠ D : ℕ in atTop, criticalTrialPressureExponent D < c := by
  let b := (c+24)/4
  have hb : 12 < b := by dsimp [b]; linarith
  have hc' : 2*b<c := by dsimp [b]; linarith
  obtain ⟨m,hm,hlo⟩ := criticalTrial_error_gt_selectedWidth_eventually hb
  let L (D : ℕ) := criticalOverlapSelectedWidth m b D
  let C := Real.log 48 - Real.log Real.pi
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hL := criticalOverlapSelectedWidth_log_ratio hm hb
  have hC : Tendsto (fun D : ℕ => C / Real.log (D : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hlim : Tendsto (fun D : ℕ => 2*(Real.log (L D : ℝ)/Real.log (D : ℝ)) +
      C/Real.log (D : ℝ)) atTop (𝓝 (2*b)) := by
    simpa only [add_zero] using (hL.const_mul 2).add hC
  filter_upwards [hlo,hlim.eventually (gt_mem_nhds hc'),eventually_ge_atTop (2 : ℕ)]
    with D hlo hu hD
  letI : NeZero D := ⟨by omega⟩
  have hd : (1 : ℝ) < D := by exact_mod_cast (show 1<D by omega)
  have hd' : (0 : ℝ) < D := by linarith
  have hgd := Real.log_pos hd
  have hLp : 0 < (L D : ℝ) := (Real.rpow_pos_of_pos hd' b).trans_le
    (criticalOverlapSelectedWidth_spec hm b D).2.1
  have hlower : Real.pi/(48*(L D : ℝ)^2) < criticalTrialDelta D := hlo
  have hloglower := Real.log_lt_log (by positivity : 0 < Real.pi/(48*(L D : ℝ)^2)) hlower
  rw [Real.log_div Real.pi_pos.ne' (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_pow] at hloglower
  apply lt_trans ?_ hu
  unfold criticalTrialPressureExponent
  rw [← mul_div_assoc,← add_div]
  apply (div_lt_div_iff_of_pos_right hgd).mpr
  dsimp only [C]
  push_cast at hloglower
  linarith

/-- The upper half of the manuscript exponent limit. Strict positivity
also supplies a uniform finite lower bound for its limsup normalization. -/
theorem criticalTrialPressureExponent_limsup_le :
    Filter.limsup criticalTrialPressureExponent atTop ≤ 24 := by
  have hbelow : ∀ᶠ D : ℕ in atTop,
      min 0 (-Real.log (criticalTrialDelta 1)) ≤ criticalTrialPressureExponent D := by
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1 : ℝ)), eventually_ge_atTop (1 : ℕ)] with D hlog hD
    letI : NeZero D := ⟨by omega⟩
    letI : NeZero (1 : ℕ) := ⟨by decide⟩
    change 1≤Real.log (D : ℝ) at hlog
    unfold criticalTrialPressureExponent
    apply (le_div_iff₀ (show 0<Real.log (D : ℝ) by linarith)).mpr
    have hle := criticalTrialDelta_antitone hD
    have hlog' := Real.log_le_log (criticalTrialDelta_pos D) hle
    let k := min 0 (-Real.log (criticalTrialDelta 1))
    have hk : k≤0 := min_le_left _ _
    calc
      k*Real.log (D : ℝ) ≤ k*1 := mul_le_mul_of_nonpos_left hlog hk
      _ = k := mul_one _
      _ ≤ -Real.log (criticalTrialDelta 1) := min_le_right _ _
      _ ≤ _ := neg_le_neg hlog'
  have hcb := isCoboundedUnder_le_of_eventually_le atTop hbelow
  by_contra! h
  obtain ⟨c,hc,hc'⟩ := exists_between h
  exact (not_le_of_gt hc') (limsup_le_of_le hcb
    ((criticalTrialPressureExponent_eventually_lt hc).mono fun _ hh => hh.le))

end CornerActualScan
end IsingInAField
