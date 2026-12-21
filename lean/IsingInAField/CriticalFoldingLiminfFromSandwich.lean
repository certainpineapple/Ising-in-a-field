import IsingInAField.CriticalFoldingPhysicalPressure

open Filter
open scoped Topology
namespace IsingInAField
namespace CornerActualScan

/-- All scalar parts of the completion, conditional only on the physical
trace sandwich and a uniform prefix Rényi truncation tail estimate.
This does not assume or assert the existence of the truncated states. -/
theorem criticalFolding_liminf_from_physical_sandwich
    (H : ∀ (α b : ℝ), 0<α → α<1 → 0<b →
      b<(criticalFoldingCost α)⁻¹ →
      ∃ τ : ℕ→ℝ, (∀ᶠ D in atTop, 0≤τ D) ∧
        (∀ ε : ℝ, 0<ε → ∀ᶠ D : ℕ in atTop,
          τ D≤Real.exp (((1-α)/α) *
            (((1+1/α)/12+ε)*Real.log (criticalOverlapSelectedWidth 2 b D : ℝ)-Real.log (D : ℝ)))) ∧
        (∀ᶠ D : ℕ in atTop,
          let n := criticalFoldingArc b D
          let k := 2*n
          let q := Real.exp (-2*criticalSquareCoupling)
          (1-2*(k : ℝ)*τ D) *
              criticalPeriodicTopEigenvalue (k+k) criticalSquareCoupling criticalSquareCoupling_pos ≤
            criticalTrialFD D q^k *
              criticalPeriodicTopEigenvalue k criticalSquareCoupling criticalSquareCoupling_pos)) :
    12/(1+2*Real.sqrt 6)≤liminf criticalTrialPressureExponent atTop := by
  apply criticalFolding_liminf_optimal_conditional
  intro b hb hk
  let α := (1+Real.sqrt 24)⁻¹
  obtain ⟨hα,hcost,_⟩ := criticalFoldingCost_minimizer
  change α ∈ Set.Ioo (0:ℝ) 1 at hα
  change criticalFoldingCost α = _ at hcost
  have hk' : b < (criticalFoldingCost α)⁻¹ := by rwa [hcost]
  obtain ⟨τ,hτ0,hTail,hR⟩ := H α b hα.1 hα.2 hb hk'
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
  have hτ := criticalFolding_scaled_tail_zero τ hb hu he hτ0 (hTail ε hε)
  exact criticalFolding_physical_pressure_from_sandwich hb τ hτ0 hτ hR

end CornerActualScan
end IsingInAField
