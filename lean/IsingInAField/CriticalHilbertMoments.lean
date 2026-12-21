import IsingInAField.CriticalHilbertDiscreteComparison
import IsingInAField.CriticalHilbertCarlemanLimit

open Filter Matrix MeasureTheory Set
open scoped Topology

namespace IsingInAField
namespace CornerActualScan

/-- All strictly positive moments of the actual finite Hilbert corner
converge after division by log(n), with the paper's normalization. -/
theorem criticalHilbertCorner_moments (m : ℕ) :
    Tendsto (fun n : ℕ => Matrix.trace ((criticalHilbertCorner n)^(m+1)) / Real.log (n : ℝ))
      atTop (𝓝 ((1/Real.pi^2) * ∫ x : ℝ in Ioi 0, (1/Real.cosh x)^(m+1))) := by
  let T (n : ℕ) := Real.log (2*(n : ℝ)+1)
  let I (n : ℕ) := ∫ x : Fin (m+1) → ℝ in Set.univ.pi
    (fun _ => Icc (1/2 : ℝ) (n+1/2)), criticalHilbertCarlemanCycle x
  let D (n : ℕ) := Matrix.trace ((criticalHilbertCorner n)^(m+1))-I n
  let C := (m+1 : ℝ)*(4/Real.pi)^m*((2/Real.pi)*(Real.pi^2/6))
  have hT : Tendsto T atTop atTop := by
    apply Real.tendsto_log_atTop.comp
    exact tendsto_atTop_mono (fun n => by linarith [show 0 ≤ (n : ℝ) by positivity])
      tendsto_natCast_atTop_atTop
  have hbox (n : ℕ) : (1/2 : ℝ)*Real.exp (T n) = (n : ℝ)+1/2 := by
    dsimp [T]
    rw [Real.exp_log (by positivity)]
    ring
  have hI := (criticalHilbertCarlemanCycle_limit (by norm_num : (0 : ℝ)<1/2) m).comp hT
  change Tendsto (fun n : ℕ =>
    (∫ x : Fin (m+1) → ℝ in Set.univ.pi (fun _ => Icc (1/2 : ℝ) ((1/2)*Real.exp (T n))),
      criticalHilbertCarlemanCycle x) / T n) _ _ at hI
  simp_rw [hbox] at hI
  have hlog := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : Tendsto (fun n : ℕ => (Real.log (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hlog
  have ratio : Tendsto (fun n : ℕ => T n / Real.log (n : ℝ)) atTop (𝓝 1) := by
    have he : Tendsto (fun n : ℕ => Real.log (2+(n : ℝ)⁻¹)) atTop (𝓝 (Real.log 2)) := by
      have hshift : Tendsto (fun n : ℕ => 2+(n : ℝ)⁻¹) atTop (𝓝 2) := by
        simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_add (2 : ℝ)
      exact (Real.continuousAt_log (by norm_num : (2 : ℝ) ≠ 0)).tendsto.comp hshift
    have hh := (he.mul hsmall).const_add 1
    simp only [mul_zero,add_zero] at hh
    refine hh.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hp : (0 : ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have h₂ : (1 : ℝ)<n := by exact_mod_cast (show 1<n by omega)
    have hlogn := (Real.log_pos h₂).ne'
    dsimp [T]
    rw [show 2*(n : ℝ)+1=(2+(n : ℝ)⁻¹)*(n : ℝ) by field_simp]
    rw [Real.log_mul (by positivity) hp.ne']
    field_simp
    ring
  have hD : Tendsto (fun n : ℕ => D n / Real.log (n : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ (by simpa using hsmall.const_mul C)
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
      have h₂ : (1 : ℝ)<n := by exact_mod_cast (show 1<n by omega)
      exact div_nonneg (criticalHilbertCorner_trace_carleman_bound m n).1 (Real.log_pos h₂).le
    · filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
      have h₂ : (1 : ℝ)<n := by exact_mod_cast (show 1<n by omega)
      rw [← div_eq_mul_inv]
      exact div_le_div_of_nonneg_right (criticalHilbertCorner_trace_carleman_bound m n).2
        (Real.log_pos h₂).le
  have h := (hI.mul ratio).add hD
  simp only [mul_one,add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hnR : (1 : ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hp : T n ≠ 0 := (Real.log_pos (show (1 : ℝ)<2*(n : ℝ)+1 by linarith)).ne'
  change I n/T n*(T n/Real.log (n : ℝ)) + D n/Real.log (n : ℝ) = _
  unfold D
  field_simp
  <;> ring

end CornerActualScan
end IsingInAField
