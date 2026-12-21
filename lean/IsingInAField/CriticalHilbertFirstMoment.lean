import IsingInAField.CriticalHilbertCorner
import Mathlib.Analysis.SpecificLimits.Basic

open Matrix Filter
open scoped Topology

namespace IsingInAField
namespace CornerActualScan

theorem criticalHilbertCorner_first_moment :
    Tendsto (fun n : ℕ => trace (criticalHilbertCorner n) / Real.log (n : ℝ))
      atTop (𝓝 (1/(2*Real.pi))) := by
  have h₂ : Tendsto (fun n : ℕ => 2*n) atTop atTop := by
    refine tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id
  have hlog : Tendsto (fun n : ℕ => (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  set γ := Real.eulerMascheroniConstant
  let err (n : ℕ) : ℝ := (harmonic (2*n) : ℝ) - Real.log ((2*n : ℕ) : ℝ) -
    ((harmonic n : ℝ)-Real.log (n : ℝ))/2 + Real.log 2
  have herr : Tendsto err atTop (𝓝 (γ-γ/2+Real.log 2)) :=
    (((Real.tendsto_harmonic_sub_log.comp h₂).sub
      (Real.tendsto_harmonic_sub_log.div_const 2)).add_const (Real.log 2))
  have h := ((herr.mul hlog).div_const Real.pi).add_const (1/(2*Real.pi))
  simp only [mul_zero,zero_div,zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn₁ : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hln := (Real.log_pos hn₁).ne'
  have hpi := Real.pi_pos.ne'
  dsimp only [err]
  rw [criticalHilbertCorner_trace,Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) hp.ne']
  field_simp
  ring

end CornerActualScan
end IsingInAField
