import IsingInAField.CriticalOverlapSelectedLength
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import IsingInAField.CriticalEqualArcPhysicalRenyiLimit

open Filter
open scoped Topology
namespace IsingInAField
namespace CornerActualScan

/-- The least-multiple length rule gives the exact logarithmic scale b. -/
theorem criticalOverlapSelectedWidth_log_ratio {m : ℕ} (hm : 0<m)
    {b : ℝ} (hb : 12<b) :
    Tendsto (fun D : ℕ => Real.log (criticalOverlapSelectedWidth m b D : ℝ) /
      Real.log (D : ℝ)) atTop (𝓝 b) := by
  have hg := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hp := (tendsto_rpow_atTop (show 0 < b by linarith)).comp tendsto_natCast_atTop_atTop
  have hq : Tendsto (fun D : ℕ => Real.log 2 / Real.log (D : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using tendsto_const_nhds.add hq) ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with D hD
    have hd : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1<D by omega)
    have hd' : 0 < (D : ℝ) := by linarith
    have hlog := Real.log_pos hd
    have hs := (criticalOverlapSelectedWidth_spec hm b D).2.1
    apply (le_div_iff₀ hlog).mpr
    rw [← Real.log_rpow hd']
    exact Real.log_le_log (Real.rpow_pos_of_pos hd' b) hs
  · filter_upwards [eventually_ge_atTop (2 : ℕ), hp.eventually (eventually_ge_atTop (2*(m : ℝ)))]
      with D hD hsize
    have hd : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1<D by omega)
    have hd' : 0 < (D : ℝ) := by linarith
    have hlog := Real.log_pos hd
    obtain ⟨_,hlo,hhi,_⟩ := criticalOverlapSelectedWidth_spec hm b D
    have hL : 0 < (criticalOverlapSelectedWidth m b D : ℝ) :=
      (Real.rpow_pos_of_pos hd' b).trans_le hlo
    apply (div_le_iff₀ hlog).mpr
    have hh : Real.log (criticalOverlapSelectedWidth m b D : ℝ) ≤
        Real.log (2*((D : ℝ)^b)) :=
      Real.log_le_log hL (hhi.le.trans (by dsimp only [Function.comp_def] at hsize; linarith))
    rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hd' b).ne',
      Real.log_rpow hd'] at hh
    calc
      _ ≤ Real.log 2 + b*Real.log (D : ℝ) := hh
      _ = _ := by field_simp [hlog.ne'] <;> ring

/-- The second equality in the overlap display, given the already scaled
entropy limit. The error sequence is explicit and tends to zero. -/
theorem criticalSchmidt_exponent_asymptotic (S : ℕ → ℝ) (m : ℕ) (b α : ℝ)
    (hS : Tendsto (fun D : ℕ => S D / Real.log (D : ℝ)) atTop
      (𝓝 ((m : ℝ)*b*((1+1/α)/12)))) :
    ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
      ∀ᶠ D : ℕ in atTop,
        (D : ℝ)^2 * Real.exp (((α-1)/α) *
          (2*(m : ℝ)*Real.log (D : ℝ)+(m : ℝ)*Real.log 2-S D)) =
        (D : ℝ)^(2-(m : ℝ)*(α-1)*(b*((1+1/α)/12)-2)/α+ε D) := by
  let z := (m : ℝ)*b*((1+1/α)/12)
  let a := (α-1)/α
  let ε (D : ℕ) := a*((m : ℝ)*Real.log 2 / Real.log (D : ℝ) -
    (S D / Real.log (D : ℝ)-z))
  have hinv : Tendsto (fun D : ℕ => (m : ℝ)*Real.log 2 / Real.log (D : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have he : Tendsto ε atTop (𝓝 0) := by
    have hs : Tendsto (fun D : ℕ => S D / Real.log (D : ℝ) - z) atTop (𝓝 0) := by
      simpa only [z,sub_self] using hS.sub (tendsto_const_nhds (x:=z))
    simpa only [ε,sub_self,mul_zero] using (hinv.sub hs).const_mul a
  refine ⟨ε,he,?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with D hD
  have hd : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1<D by omega)
  have hd' : 0 < (D : ℝ) := by linarith
  have hlog : Real.log (D : ℝ) ≠ 0 := (Real.log_pos hd).ne'
  rw [← Real.rpow_natCast,Real.rpow_def_of_pos hd',Real.rpow_def_of_pos hd',← Real.exp_add]
  congr 1
  have heq : Real.log (D : ℝ) * ((m : ℝ)*Real.log 2/Real.log (D : ℝ) -
      (S D/Real.log (D : ℝ)-z)) = (m : ℝ)*Real.log 2 - S D + Real.log (D : ℝ)*z := by
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ hlog,mul_div_cancel₀ _ hlog]
    ring
  change Real.log (D : ℝ)*2 + a*(2*(m : ℝ)*Real.log (D : ℝ) + (m : ℝ)*Real.log 2 - S D) = _
  rw [show (2-(m : ℝ)*(α-1)*(b*((1+1/α)/12)-2)/α+ε D) =
    2 + a*(2*(m : ℝ)-z) + ε D by dsimp [a,z]; ring]
  dsimp only [ε]
  simp_rw [mul_add,mul_left_comm (Real.log (D : ℝ)) a,heq]
  ring

/-- Divergence of the exact one-arc length selected by the manuscript. -/
theorem criticalSelectedArcLen_tendsto {m : ℕ} (hm : 0<m) {b : ℝ} (hb : 12<b) :
    Tendsto (fun D : ℕ => ⌈(D : ℝ)^b/(2*(m : ℝ))⌉₊) atTop atTop := by
  have hp := (tendsto_rpow_atTop (show 0 < b by linarith)).comp tendsto_natCast_atTop_atTop
  have hm' : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  apply tendsto_atTop.2
  intro n
  filter_upwards [hp.eventually (eventually_ge_atTop ((n : ℝ)*(2*(m : ℝ))))] with D h
  exact_mod_cast ((le_div_iff₀ (by positivity : 0 < 2*(m : ℝ))).mpr h).trans
    (Nat.le_ceil ((D : ℝ)^b / (2*(m : ℝ))))

/-- Substituting the exact selected width into the physical entropy limit gives
the b factor of the last exponent in the manuscript's display. -/
theorem criticalSelectedArc_renyi_scale {m : ℕ} (hm : 0<m) {b α : ℝ} (hb : 12<b) (hα : 1<α)
    (w : (n : ℕ) → Bits (m*n+m*n) → ℂ)
    (hw : ∀ᶠ n in atTop, (∑ j, star (w n j)*w n j = 1) ∧
      (Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer (m*n+m*n))).mulVec (w n) =
        (criticalPhysicalGridValue (m*n+m*n) true : ℂ) • w n) :
    let arc (D : ℕ) := ⌈(D : ℝ)^b/(2*(m : ℝ))⌉₊
    Tendsto (fun D : ℕ => criticalPhysicalCutRenyi (criticalEqualArcOldOrder m (arc D)).symm
      (w (arc D)) α / Real.log (D : ℝ)) atTop (𝓝 ((m : ℝ)*b*((1+1/α)/12))) := by
  dsimp only
  let arc (D : ℕ) := ⌈(D : ℝ)^b/(2*(m : ℝ))⌉₊
  let L (D : ℕ) := criticalOverlapSelectedWidth m b D
  let S (D : ℕ) := criticalPhysicalCutRenyi (criticalEqualArcOldOrder m (arc D)).symm (w (arc D)) α
  have hL (D) : m*arc D+m*arc D = L D := by dsimp [arc,L,criticalOverlapSelectedWidth]; ring
  have h1 := (criticalEqualArcPhysical_renyi_limit (show 0 < α by linarith)
    (show α≠1 by linarith) hm w hw).comp (criticalSelectedArcLen_tendsto hm hb)
  have h1' : Tendsto (fun D => S D / Real.log (L D : ℝ)) atTop (𝓝 ((m : ℝ)*((1+1/α)/12))) := by
    simpa only [S,Function.comp_def,← hL] using h1
  have h2 := criticalOverlapSelectedWidth_log_ratio hm hb
  have h := h1'.mul h2
  rw [show (m : ℝ)*((1+1/α)/12)*b = (m : ℝ)*b*((1+1/α)/12) by ring] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with D hD
  have hd : (1 : ℝ) < (D : ℝ) := by exact_mod_cast (show 1<D by omega)
  have hd' : 0 < (D : ℝ) := by linarith
  have hL1 : 1 < (L D : ℝ) :=
    (Real.one_lt_rpow hd (by linarith)).trans_le (criticalOverlapSelectedWidth_spec hm b D).2.1
  have hz := (Real.log_pos hL1).ne'
  change S D / Real.log (L D : ℝ) * (Real.log (L D : ℝ)/Real.log (D : ℝ)) =
    S D / Real.log (D : ℝ)
  field_simp [hz]

end CornerActualScan
end IsingInAField
