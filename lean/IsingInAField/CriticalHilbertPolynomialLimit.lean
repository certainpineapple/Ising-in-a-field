import IsingInAField.CriticalHilbertSpectralMoments
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Data.Real.Pi.Bounds

open Filter Matrix MeasureTheory Set
open scoped Topology BigOperators Polynomial

namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalHilbertSech (x : ℝ) : ℝ := 1/Real.cosh x

theorem criticalHilbertSech_mem (x : ℝ) : criticalHilbertSech x ∈ Icc (0 : ℝ) (4/Real.pi) := by
  have hz : 0 < criticalHilbertSech x := one_div_pos.mpr (Real.cosh_pos x)
  have hu : criticalHilbertSech x ≤ 1 := by
    simpa only [one_div_one] using one_div_le_one_div_of_le zero_lt_one (Real.one_le_cosh x)
  exact ⟨hz.le,hu.trans ((le_div_iff₀ Real.pi_pos).mpr (by linarith [Real.pi_lt_four]))⟩

theorem criticalHilbertSech_integrable : Integrable criticalHilbertSech := by
  have hh := (integrable_comp_mul_left_iff criticalHilbertConvolutionKernel
    (by norm_num : (2:ℝ) ≠ 0)).mpr criticalHilbertConvolutionKernel_integrable
  convert hh.const_mul (2*Real.pi) using 1
  funext x
  unfold criticalHilbertConvolutionKernel criticalHilbertSech
  rw [show (2:ℝ)*x/2=x by ring]
  field_simp [Real.pi_ne_zero,(Real.cosh_pos x).ne']

private theorem criticalHilbertSech_pow_integrableOn (m : ℕ) :
    IntegrableOn (fun x : ℝ => (criticalHilbertSech x)^(m+1)) (Ioi 0) := by
  refine (criticalHilbertSech_integrable.mono' ?_ (ae_of_all _ ?_)).integrableOn
  · exact ((continuous_const.div Real.continuous_cosh
      (fun x => (Real.cosh_pos x).ne')).pow (m+1)).aestronglyMeasurable
  · intro x
    have h : 0 ≤ criticalHilbertSech x := (criticalHilbertSech_mem x).1
    have h' : criticalHilbertSech x ≤ 1 := by
      simpa [criticalHilbertSech] using one_div_le_one_div_of_le zero_lt_one (Real.one_le_cosh x)
    change ‖(criticalHilbertSech x)^(m+1)‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg h _),pow_succ]
    exact mul_le_of_le_one_left h (pow_le_one₀ h h')

/-- Hilbert spectral convergence for polynomials with a factor of s. -/
theorem criticalHilbertEigenvalue_polynomial (p : ℝ[X]) :
    Tendsto (fun n : ℕ =>
      (∑ i, criticalHilbertEigenvalue n i * p.eval (criticalHilbertEigenvalue n i)) /
        Real.log (n : ℝ)) atTop
      (𝓝 ((1/Real.pi^2) * ∫ x : ℝ in Ioi 0, criticalHilbertSech x * p.eval (criticalHilbertSech x))) := by
  have hp (s : ℝ) : s*p.eval s = ∑ j ∈ Finset.range (p.natDegree+1), p.coeff j*s^(j+1) := by
    rw [Polynomial.eval_eq_sum_range,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]
    ring
  have hi (j : ℕ) : IntegrableOn (fun x : ℝ => p.coeff j*(criticalHilbertSech x)^(j+1)) (Ioi 0) :=
    (criticalHilbertSech_pow_integrableOn j).const_mul _
  have ht := tendsto_finset_sum (s := Finset.range (p.natDegree+1))
    fun j _ => (criticalHilbertEigenvalue_moments j).const_mul (p.coeff j)
  simp_rw [hp, Finset.sum_comm (s := Finset.univ), ← Finset.mul_sum, Finset.sum_div, mul_div_assoc,
    integral_finset_sum _ (fun j _ => hi j), integral_const_mul, Finset.mul_sum]
  convert ht using 1
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold criticalHilbertSech
  ring

end CornerActualScan
end IsingInAField
