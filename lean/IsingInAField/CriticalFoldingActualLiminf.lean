import IsingInAField.CriticalFoldingActualSandwich
import IsingInAField.CriticalFoldingLiminfFromSandwich

open Filter
open scoped Topology
namespace IsingInAField
namespace CornerActualScan

/-- E23 lower exponent, with the actual normalized transfer sandwich
and the original-prefix entropy supplied by proved lemmas. -/
theorem criticalFolding_actual_liminf :
    12/(1+2*Real.sqrt 6)≤liminf criticalTrialPressureExponent atTop := by
  apply criticalFolding_liminf_optimal_conditional
  intro b hb hk
  let α := (1+Real.sqrt 24)⁻¹
  obtain ⟨hα,hcost,_⟩ := criticalFoldingCost_minimizer
  change α ∈ Set.Ioo (0:ℝ) 1 at hα
  change criticalFoldingCost α = _ at hcost
  have hk' : b < (criticalFoldingCost α)⁻¹ := by rwa [hcost]
  let u := (1-α)/α
  let c := (1+1/α)/12
  have hu : 0<u := div_pos (sub_pos.mpr hα.2) hα.1
  have hc : 0<c := by dsimp [c]; positivity
  have hsum : criticalFoldingCost α=(2+u*c)/u := by
    dsimp [criticalFoldingCost,u,c]
    field_simp [hα.1.ne',show 1-α≠0 by linarith [hα.2]]
    <;> ring
  have hslack : (2+u*c)*b<u := by
    rw [hsum,inv_div] at hk'
    have hz : 0<2+u*c := by positivity
    have hh := (lt_div_iff₀ hz).mp hk'
    simpa only [mul_comm] using hh
  let ε := (u-(2+u*c)*b)/(2*u*b)
  have hε : 0<ε := div_pos (sub_pos.mpr hslack) (by positivity)
  have he : (2+u*(c+ε))*b<u := by
    have hh : ε*(2*u*b)=u-(2+u*c)*b := div_mul_cancel₀ _ (by positivity)
    nlinarith only [hh,hslack]
  let τ (D : ℕ) := Real.exp (u*((c+ε)*Real.log
    (criticalOverlapSelectedWidth 2 b D : ℝ)-Real.log (D : ℝ)))
  have hτ0 : ∀ᶠ D in atTop, 0≤τ D :=
    Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le)
  have hτ := criticalFolding_scaled_tail_zero τ hb hu he hτ0
    (Filter.Eventually.of_forall (fun _ => le_rfl))
  have hR := criticalFolding_actual_sandwich hα.1 hα.2 hε hb he
  exact criticalFolding_physical_pressure_from_sandwich hb τ hτ0 hτ hR


end CornerActualScan
end IsingInAField
