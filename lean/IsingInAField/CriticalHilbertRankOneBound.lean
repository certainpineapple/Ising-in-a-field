import IsingInAField.CriticalHilbertOperatorTail
import Mathlib.NumberTheory.ZetaValues

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

theorem criticalHilbertCorner_operator_sq (n : ℕ) (x : Fin n → ℝ) :
    (∑ i, ((criticalHilbertCorner n).mulVec x i)^2) ≤
      (4/Real.pi)^2 * ∑ i, (x i)^2 := by
  let w (i : Fin n) := criticalHilbertWeight i.val
  have hn (i j : Fin n) : 0 ≤ criticalHilbertCorner n i j := by
    simp only [criticalHilbertCorner,Matrix.of_apply]
    positivity
  have hS (i j : Fin n) : criticalHilbertCorner n i j = criticalHilbertCorner n j i := by
    simp [criticalHilbertCorner, add_comm]
  apply critical_matrix_schur_euclidean (criticalHilbertCorner n) w w (4/Real.pi)
    (fun i => criticalHilbertWeight_pos _) (fun i => criticalHilbertWeight_pos _) (by positivity)
  · intro i
    simpa only [abs_of_nonneg (hn i _)] using criticalHilbertCorner_weighted_row i
  · intro j
    simp_rw [abs_of_nonneg (hn _ j), hS _ j]
    exact criticalHilbertCorner_weighted_row j

theorem criticalHilbertCorner_power_operator_sq (n m : ℕ) (x : Fin n → ℝ) :
    (∑ i, (((criticalHilbertCorner n)^m).mulVec x i)^2) ≤
      ((4/Real.pi)^m)^2 * ∑ i, (x i)^2 := by
  induction m with
  | zero => simp
  | succ m hm =>
    rw [pow_succ' (criticalHilbertCorner n),← Matrix.mulVec_mulVec]
    calc
      _ ≤ (4/Real.pi)^2 * ∑ i, (((criticalHilbertCorner n)^m).mulVec x i)^2 :=
        criticalHilbertCorner_operator_sq n _
      _ ≤ (4/Real.pi)^2 * (((4/Real.pi)^m)^2 * ∑ i, (x i)^2) :=
        mul_le_mul_of_nonneg_left hm (sq_nonneg _)
      _ = _ := by rw [show (4/Real.pi)^(m+1) = (4/Real.pi)*(4/Real.pi)^m from pow_succ' _ _,
        mul_pow,mul_assoc]

/-- Contracting a Hilbert power against a rank-one matrix costs only
the square sum of the single vector. -/
theorem criticalHilbertCorner_power_quadratic_le (n m : ℕ) (x : Fin n → ℝ) :
    dotProduct x (((criticalHilbertCorner n)^m).mulVec x) ≤
      (4/Real.pi)^m * ∑ i, (x i)^2 := by
  have hC := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x
    (((criticalHilbertCorner n)^m).mulVec x)
  have hB := criticalHilbertCorner_power_operator_sq n m x
  let s := ∑ i, (x i)^2
  let K := (4/Real.pi)^m
  have hs : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hK : 0 ≤ K := by unfold K; positivity
  have he : (dotProduct x (((criticalHilbertCorner n)^m).mulVec x))^2 ≤ (K*s)^2 := by
    calc
      _ ≤ s * (∑ i, (((criticalHilbertCorner n)^m).mulVec x i)^2) := hC
      _ ≤ s*(K^2*s) := mul_le_mul_of_nonneg_left hB hs
      _ = _ := by ring
  nlinarith [mul_nonneg hK hs]

/-- The rank-one majorant has uniformly bounded Euclidean square sum. -/
theorem criticalHilbertCell_rankOne_weight_sq (n : ℕ) :
    (∑ i : Fin n, (1/((i.val : ℝ)+1))^2) ≤ Real.pi^2/6 := by
  let z (k : ℕ) := (1 : ℝ)/(k : ℝ)^2
  have hz : Summable z := hasSum_zeta_two.summable
  have hzval : ∑' k, z k = Real.pi^2/6 := hasSum_zeta_two.tsum_eq
  have hh := hz.sum_add_tsum_nat_add 1
  rw [hzval] at hh
  have hh' : (∑' k : ℕ, z (k+1)) = Real.pi^2/6 := by simpa [z] using hh
  have hm := (summable_nat_add_iff 1).mpr hz
  let w (k : ℕ) := (1/((k : ℝ)+1))^2
  change (∑ i : Fin n, w i.val) ≤ _
  rw [← hh',Fin.sum_univ_eq_sum_range]
  simpa [z,w,div_pow,Nat.cast_add] using
    hm.sum_le_tsum (Finset.range n) (fun k _ => by unfold z; positivity)

end CornerActualScan
end IsingInAField
