import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace IsingInAField
namespace CornerActualScan

/-- Exact pressure cancellation in revised E23 L300–305: the folded upper
and the variational lower bound are expressed in the same transfer normalization. -/
theorem criticalFolding_pressure_compare (k : ℕ) (hk : 0<k) {F lamFull lamHalf τ g : ℝ}
    (hF : 0<F) (hlamFull : 0<lamFull) (hlamHalf : 0<lamHalf)
    (hτ : 0 < 1-2*(k : ℝ)*τ)
    (hRayleigh : (1-2*(k : ℝ)*τ)*lamFull ≤ F^k*lamHalf) :
    let ffull := Real.log lamFull-2*(k : ℝ)*g
    let fhalf := Real.log lamHalf-(k : ℝ)*g
    g-Real.log F ≤ (fhalf-ffull-Real.log (1-2*(k : ℝ)*τ))/(k : ℝ) := by
  dsimp only
  have hk' : (0 : ℝ)<k := Nat.cast_pos.mpr hk
  have hh := Real.log_le_log (mul_pos hτ hlamFull) hRayleigh
  rw [Real.log_mul hτ.ne' hlamFull.ne',Real.log_mul (pow_pos hF k).ne' hlamHalf.ne',
    Real.log_pow] at hh
  apply (le_div_iff₀ hk').mpr
  linarith only [hh]

/-- Uniform log loss at a successful truncation with discarded mass at
most one half. -/
theorem criticalFolding_neg_log_one_sub_le {x : ℝ} (hx : 0≤x) (hx' : x≤1/2) :
    -Real.log (1-x) ≤ 2*x := by
  have h0 : 0<1-x := by linarith
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr h0)
  rw [Real.log_inv] at hh
  refine hh.trans ?_
  apply (sub_le_iff_le_add).mpr
  rw [inv_eq_one_div]
  apply (div_le_iff₀ h0).mpr
  nlinarith [mul_nonneg hx (show 0≤1-2*x by linarith)]

/-- Conditional quantitative pressure upper bound once the end-fold and
variational truncation are linked. No unconstrained overlap assumption
is used in the proof of the scalar cancellation. -/
theorem criticalFolding_pressure_compare_inverse_square (k : ℕ) (hk : 0<k)
    {F lamFull lamHalf τ g C B : ℝ}
    (hF : 0<F) (hlamFull : 0<lamFull) (hlamHalf : 0<lamHalf)
    (hτ0 : 0≤τ) (hτ1 : 2*(k : ℝ)*τ≤1/2) (hτB : τ≤B/(k : ℝ)^2)
    (hcor : (Real.log lamHalf-(k : ℝ)*g) - (Real.log lamFull-2*(k : ℝ)*g) ≤ C/(k : ℝ))
    (hRayleigh : (1-2*(k : ℝ)*τ)*lamFull ≤ F^k*lamHalf) :
    g-Real.log F ≤ (C+4*B)/(k : ℝ)^2 := by
  have hk' : (0 : ℝ)<k := Nat.cast_pos.mpr hk
  have h0 : 0 < 1-2*(k : ℝ)*τ := by linarith
  have h := criticalFolding_pressure_compare k hk (g:=g) hF hlamFull hlamHalf h0 hRayleigh
  have hh := criticalFolding_neg_log_one_sub_le (mul_nonneg (by positivity : 0 ≤ 2*(k : ℝ)) hτ0) hτ1
  refine h.trans ?_
  calc
    _ ≤ (C/(k : ℝ)+4*(k : ℝ)*τ)/(k : ℝ) := by
      apply div_le_div_of_nonneg_right _ hk'.le
      dsimp only at h ⊢
      linarith only [hcor,hh]
    _ ≤ (C/(k : ℝ)+4*(k : ℝ)*(B/(k : ℝ)^2))/(k : ℝ) := by
      exact div_le_div_of_nonneg_right
        (add_le_add_left (mul_le_mul_of_nonneg_left hτB (by positivity)) _) hk'.le
    _ = _ := by field_simp [hk'.ne'] <;> ring

end CornerActualScan
end IsingInAField
