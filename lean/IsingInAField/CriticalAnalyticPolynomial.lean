import IsingInAField.CriticalCosecantAnalytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecificLimits.Normed

open Complex Metric Set
open scoped BigOperators Polynomial NNReal ENNReal

namespace IsingInAField
namespace CornerActualScan

/-- Geometric polynomial approximation on a real segment lying strictly
inside a complex disk of analyticity. -/
theorem critical_polynomial_geometric_of_differentiable {f : ℂ → ℂ} {c : ℝ}
    {r R : ℝ≥0} {q : ℝ} (hr : 0 < r) (hR : r < R) (hq : 0 ≤ q) (hq1 : q < 1)
    (hf : DifferentiableOn ℂ f (closedBall (c : ℂ) R)) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, ∃ p : ℝ[X], p.natDegree ≤ d ∧
      ∀ x : ℝ, |x-c| ≤ (r : ℝ)*q →
        |(f x).re - p.eval (x-c)| ≤ C*q^d := by
  let P := cauchyPowerSeries f (c : ℂ) R
  have hP := hf.hasFPowerSeriesOnBall (hr.trans hR)
  have hrP : (r : ℝ≥0∞) < P.radius := (ENNReal.coe_lt_coe.mpr hR).trans_le hP.r_le
  obtain ⟨C,hC,hbound⟩ := P.norm_le_div_pow_of_pos_of_lt_radius hr hrP
  let a (j : ℕ) := P j (fun _ => (1 : ℂ))
  refine ⟨C*(1-q)⁻¹,mul_pos hC (inv_pos.mpr (sub_pos.mpr hq1)),fun d => ?_⟩
  let p : ℝ[X] := ∑ j ∈ Finset.range d, Polynomial.C (a j).re * Polynomial.X^j
  refine ⟨p,?_,fun x hx => ?_⟩
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Finset.mem_range.mp hj).le
  have hX : (x : ℂ) ∈ EMetric.ball (c : ℂ) R := by
    rw [EMetric.mem_ball,edist_dist,dist_eq_norm,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    have hh : |x-c| < R := hx.trans_lt (by exact_mod_cast (show (r : ℝ)*q < R by
      have hR' : (r : ℝ) < R := hR
      exact (mul_lt_of_lt_one_right (show 0 < (r : ℝ) from hr) hq1).trans hR'))
    exact (ENNReal.ofReal_lt_coe_iff (abs_nonneg _)).mpr hh
  let v (j : ℕ) : ℝ := (a j).re*(x-c)^j
  have hseries := Complex.reCLM.hasSum (hP.hasSum_sub hX)
  have he (j : ℕ) : P j (fun _ => (x : ℂ)-(c : ℂ)) = ((x : ℂ)-(c : ℂ))^j * a j := by
    simpa only [smul_eq_mul,mul_one,Finset.prod_const,Finset.card_univ,Fintype.card_fin,a] using
      (P j).map_smul_univ (fun _ => ((x : ℂ)-(c : ℂ))) (fun _ => 1)
  have hv : HasSum v (f x).re := by
    change HasSum (fun j => (P j (fun _ => (x : ℂ)-(c : ℂ))).re) (f x).re at hseries
    simp_rw [he] at hseries
    simpa only [v,← Complex.ofReal_sub,← Complex.ofReal_pow,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,mul_comm] using hseries
  have hvp : p.eval (x-c) = ∑ j ∈ Finset.range d, v j := by
    simp [p,v,Polynomial.eval_finset_sum,Polynomial.eval_mul]
  have hvn (j : ℕ) : ‖v j‖ ≤ C*q^j := by
    have ha : ‖a j‖ ≤ ‖P j‖ := by simpa only [norm_one,Finset.prod_const,one_pow,mul_one,a] using ((P j).le_opNorm (fun _ => (1 : ℂ)))
    have hr' : 0 < (r : ℝ) := hr
    calc
      _ = |(a j).re| * |x-c|^j := by simp only [v,Real.norm_eq_abs,abs_mul,abs_pow]
      _ ≤ ‖P j‖ * ((r : ℝ)*q)^j :=
        mul_le_mul ((Complex.abs_re_le_norm _).trans ha)
          (pow_le_pow_left₀ (abs_nonneg _) hx _) (pow_nonneg (abs_nonneg _) _) (norm_nonneg _)
      _ ≤ (C/(r : ℝ)^j)*((r : ℝ)*q)^j :=
        mul_le_mul_of_nonneg_right (hbound j) (by positivity)
      _ = _ := by rw [mul_pow]; field_simp; ring
  have hgeom : HasSum (fun j : ℕ => C*q^(j+d)) ((C*(1-q)⁻¹)*q^d) := by
    have hh := (hasSum_geometric_of_lt_one hq hq1).mul_left (C*q^d)
    convert hh using 1
    · funext j
      rw [pow_add]
      ring
    · ring
  have htail : Summable (fun j : ℕ => ‖v (j+d)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun j => hvn (j+d)) hgeom.summable
  have hsum := hv.summable.sum_add_tsum_nat_add d
  rw [hv.tsum_eq,← hvp] at hsum
  rw [← hsum,add_sub_cancel_left,← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm htail).trans
    (hgeom.tsum_eq ▸ htail.tsum_le_tsum (fun j => hvn (j+d)) hgeom.summable)

end CornerActualScan
end IsingInAField
