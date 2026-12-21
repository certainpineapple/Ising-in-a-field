import IsingInAField.CriticalSingularCountComparison

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- When the Hilbert–Schmidt norm is bounded by ε, the operator norm is
bounded by ε on Euclidean coordinates. -/
theorem criticalSingular_operator_le_of_frobenius (E : Matrix ι κ ℝ) {ε : ℝ}
    (hε : 0 ≤ ε) (hE : (∑ i, ∑ j, (E i j)^2) ≤ ε^2) (x : EuclideanSpace ℝ κ) :
    ‖Matrix.toEuclideanLin E x‖ ≤ ε*‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg x))).mp
  rw [PiLp.norm_sq_eq_of_L2,mul_pow,PiLp.norm_sq_eq_of_L2]
  simp_rw [Real.norm_eq_abs,sq_abs,Matrix.toEuclideanLin_apply,WithLp.equiv_symm_pi_apply]
  calc
    _ ≤ ∑ i, (∑ j, (E i j)^2)*(∑ j, (x j)^2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (E i) (fun j => x j)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right hE (Finset.sum_nonneg fun j _ => sq_nonneg (x j))

/-- An approximant of rank d and Euclidean error at most ε leaves at
most d singular values of the original matrix strictly above ε. -/
theorem criticalSingularHigh_card_le_rank_of_approximation
    (A B : Matrix ι κ ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hAB : ∀ x : EuclideanSpace ℝ κ, ‖Matrix.toEuclideanLin (A-B) x‖ ≤ ε*‖x‖) :
    (criticalSingularHigh A ε).card ≤ B.rank := by
  classical
  let U := criticalSingularHigh A ε
  let P := criticalSingularExpand A ε
  let L := (Matrix.toEuclideanLin B).comp P
  have hker (x : U → ℝ) (hx : L x = 0) : x = 0 := by
    by_contra! hn
    have hb : Matrix.toEuclideanLin B (P x) = 0 := hx
    have hLt := criticalSingular_expand_lt A hε hn
    change ε*‖P x‖ < ‖Matrix.toEuclideanLin A (P x)‖ at hLt
    have hu := hAB (P x)
    rw [map_sub,LinearMap.sub_apply,hb,sub_zero] at hu
    exact (not_lt_of_ge hu) hLt
  have hL : Function.Injective L := by
    intro x y h
    apply sub_eq_zero.mp
    exact hker _ (by rw [map_sub,h,sub_self])
  have hr : Module.finrank ℝ (LinearMap.range L) ≤
      Module.finrank ℝ (LinearMap.range (Matrix.toEuclideanLin B)) :=
    Submodule.finrank_mono (LinearMap.range_comp_le_range P (Matrix.toEuclideanLin B))
  rw [LinearMap.finrank_range_of_inj hL,Module.finrank_pi,Fintype.card_coe] at hr
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal] at hr
  rw [Matrix.rank_eq_finrank_range_toLin B (EuclideanSpace.basisFun ι ℝ).toBasis
    (EuclideanSpace.basisFun κ ℝ).toBasis]
  exact hr

theorem criticalSingularHigh_card_le_rank_of_frobenius
    (A B : Matrix ι κ ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hAB : (∑ i, ∑ j, ((A-B) i j)^2) ≤ ε^2) :
    (criticalSingularHigh A ε).card ≤ B.rank :=
  criticalSingularHigh_card_le_rank_of_approximation A B hε
    (criticalSingular_operator_le_of_frobenius (A-B) hε hAB)

end CornerActualScan
end IsingInAField
