import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

open Matrix Filter MeasureTheory
open scoped BigOperators Interval Topology

namespace IsingInAField
namespace CornerActualScan

/-- The finite Hilbert corner from the critical entropy proposition. -/
noncomputable def criticalHilbertCorner (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => 1/(Real.pi*((i.val : ℝ)+j.val+1))

private theorem criticalHilbertCorner_integral {n : ℕ} (i j : Fin n) :
    criticalHilbertCorner n i j =
      (1/Real.pi) * ∫ t in (0 : ℝ)..1, t^(i.val+j.val) := by
  rw [integral_pow]
  simp [criticalHilbertCorner,div_eq_mul_inv,mul_comm]

theorem criticalHilbertCorner_posSemidef (n : ℕ) : (criticalHilbertCorner n).PosSemidef := by
  constructor
  · ext i j
    simp [criticalHilbertCorner,add_comm]
  · intro v
    have h : dotProduct (star v) ((criticalHilbertCorner n).mulVec v) =
        (1/Real.pi) * ∫ t in (0 : ℝ)..1, (∑ i : Fin n, v i*t^i.val)^2 := by
      have hc (i j : Fin n) : Continuous
          (fun t : ℝ => (v i*t^i.val)*(v j*t^j.val)) :=
        (continuous_const.mul (continuous_id.pow _)).mul
          (continuous_const.mul (continuous_id.pow _))
      have hI (i j : Fin n) : IntervalIntegrable
          (fun t : ℝ => (v i*t^i.val)*(v j*t^j.val)) volume 0 1 :=
        (hc i j).intervalIntegrable _ _
      have hII (i : Fin n) : IntervalIntegrable
          (fun t : ℝ => ∑ j : Fin n, (v i*t^i.val)*(v j*t^j.val)) volume 0 1 := by
        exact (continuous_finset_sum _ (fun j _ => hc i j)).intervalIntegrable _ _
      have hterm (i j : Fin n) :
          (∫ t in (0 : ℝ)..1, (v i*t^i.val)*(v j*t^j.val)) =
            v i*v j*(∫ t in (0 : ℝ)..1, t^(i.val+j.val)) := by
        rw [← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr
        intro t _
        dsimp only
        rw [pow_add]
        ring
      simp only [Matrix.mulVec, dotProduct,star_trivial,Finset.mul_sum,criticalHilbertCorner_integral]
      simp_rw [pow_two,Finset.sum_mul,Finset.mul_sum]
      rw [intervalIntegral.integral_finset_sum (s := Finset.univ) (fun i _ => hII i)]
      simp_rw [intervalIntegral.integral_finset_sum (s := Finset.univ) (fun j _ => hI _ j),hterm]
      simp_rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [h]
    exact mul_nonneg (by positivity)
      (intervalIntegral.integral_nonneg (by norm_num) fun t _ => sq_nonneg _)

private theorem criticalOddHarmonic (n : ℕ) :
    (∑ j ∈ Finset.range n, 1/(2*(j : ℝ)+1)) =
      (harmonic (2*n) : ℝ) - (harmonic n : ℝ)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,show 2*(n+1) = (2*n+1)+1 by omega,
      harmonic_succ,harmonic_succ,harmonic_succ]
    push_cast
    have hn : (n : ℝ)+1 ≠ 0 := by positivity
    have hn' : (2 : ℝ)*n+1 ≠ 0 := by positivity
    field_simp
    ring

theorem criticalHilbertCorner_trace (n : ℕ) :
    trace (criticalHilbertCorner n) =
      ((harmonic (2*n) : ℝ)-(harmonic n : ℝ)/2)/Real.pi := by
  rw [← criticalOddHarmonic]
  simp only [Matrix.trace,Matrix.diag_apply,criticalHilbertCorner,Matrix.of_apply]
  calc
    _ = ∑ j : Fin n, 1/(2*(j.val : ℝ)+1)/Real.pi := by
      apply Finset.sum_congr rfl
      intro j _
      rw [show ((j.val : ℝ)+j.val+1) = 2*(j.val : ℝ)+1 by ring]
      rw [div_mul_eq_div_div]
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [← Finset.sum_div,Fin.sum_univ_eq_sum_range (fun j => 1/(2*(j : ℝ)+1))]

end CornerActualScan
end IsingInAField
