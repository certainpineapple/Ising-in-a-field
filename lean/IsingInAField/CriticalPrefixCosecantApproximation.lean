import IsingInAField.CriticalAnalyticPolynomial
import IsingInAField.CriticalPrefixHilbertSplit
import IsingInAField.CriticalSingularRankApproximation

open Matrix Metric Set
open scoped BigOperators Polynomial NNReal

namespace IsingInAField
namespace CornerActualScan

theorem criticalCosecantReal_geometric :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, ∃ p : ℝ[X], p.natDegree ≤ d ∧
      ∀ t ∈ Ioo (0 : ℝ) 1,
        |criticalCosecantRegularPart t - p.eval (t-1/2)| ≤ C*(3/4 : ℝ)^d := by
  have hD : DifferentiableOn ℂ criticalCosecantComplexExtension (closedBall ((1/2 : ℝ) : ℂ) ((3/4 : ℝ≥0) : ℝ)) := by
    apply criticalCosecantComplexExtension_differentiableOn.mono
    rw [Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    apply closedBall_subset_ball
    change ((3/4 : ℝ≥0) : ℝ) < 1
    norm_num
  obtain ⟨C,hC,h⟩ := critical_polynomial_geometric_of_differentiable
    (r := 2/3) (R := 3/4) (q := 3/4) (c := 1/2)
    (by norm_num) (by exact_mod_cast (show (2/3 : ℝ) < 3/4 by norm_num))
    (by norm_num) (by norm_num) hD
  refine ⟨C,hC,fun d => ?_⟩
  obtain ⟨p,hp,he⟩ := h d
  refine ⟨p,hp,fun t ht => ?_⟩
  rw [← criticalCosecantComplexExtension_re ht]
  apply he
  norm_num
  rw [abs_le]
  constructor <;> linarith [ht.1,ht.2]

/-- The physical cosecant regular term on an arbitrary prefix admits
geometric Frobenius approximation uniformly in both arc lengths. -/
theorem criticalPrefixCosecantRemainder_rankApprox :
    ∃ C : ℝ, 0 < C ∧ ∀ m n d : ℕ, ∃ B : Matrix (Fin m) (Fin n) ℝ,
      B.rank ≤ d+1 ∧
      (∑ i, ∑ j, ((criticalPrefixCosecantRemainder m n-B) i j)^2) ≤
        (C*(3/4 : ℝ)^d)^2 := by
  obtain ⟨C,hC,hA⟩ := criticalCosecantReal_geometric
  refine ⟨C,hC,fun m n d => ?_⟩
  obtain ⟨p,hp,hE⟩ := hA d
  let L : ℝ := m+n
  let P := Polynomial.C (1/L)*p
  let x (i : Fin m) : ℝ := -(i.val : ℝ)/L
  let y (j : Fin n) : ℝ := ((m : ℝ)+j.val)/L-1/2
  let B := Matrix.of fun i j => P.eval (x i+y j)
  have hp' : P.natDegree ≤ d :=
    (Polynomial.natDegree_C_mul_le _ _).trans hp
  refine ⟨B,(critical_polynomial_sample_rank P x y).trans (Nat.add_le_add_right hp' 1),?_⟩
  let E := C*(3/4 : ℝ)^d
  have hn : 0 ≤ E := by unfold E; positivity
  have hb (i : Fin m) (j : Fin n) :
      |(criticalPrefixCosecantRemainder m n-B) i j| ≤ E/L := by
    have hI : (i.val : ℝ) < m := by exact_mod_cast i.isLt
    have hJ : (j.val : ℝ) < n := by exact_mod_cast j.isLt
    have hi : 0 ≤ (i.val : ℝ) := by positivity
    have hj : 0 ≤ (j.val : ℝ) := by positivity
    have hL : 0 < L := by unfold L; linarith
    let t := ((m : ℝ)+j.val-i.val)/L
    have ht : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos (by linarith) hL,(div_lt_one hL).mpr (by unfold L; linarith)⟩
    have heq : x i+y j = t-1/2 := by unfold x y t; ring
    change |(1/L)*criticalCosecantRegularPart t - P.eval (x i+y j)| ≤ E/L
    rw [heq,Polynomial.eval_mul,Polynomial.eval_C,← mul_sub,abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1/L)]
    rw [div_eq_mul_inv E L,mul_comm E,← one_div]
    exact mul_le_mul_of_nonneg_left (hE t ht) (by positivity)
  calc
    _ ≤ ∑ i : Fin m, ∑ j : Fin n, (E/L)^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hb i j) _
    _ = (m : ℝ)*(n : ℝ)*(E/L)^2 := by simp [mul_assoc]
    _ ≤ E^2 := by
      by_cases hl : L = 0
      · simpa [hl] using (sq_nonneg E)
      have hmn : (m : ℝ)*(n : ℝ) ≤ L^2 := by unfold L; nlinarith
      apply (mul_le_mul_of_nonneg_right hmn (sq_nonneg (E/L))).trans_eq
      field_simp

theorem criticalPrefixCosecantRemainder_count :
    ∃ C : ℝ, 0 < C ∧ ∀ m n d : ℕ,
      (criticalSingularHigh (criticalPrefixCosecantRemainder m n) (C*(3/4 : ℝ)^d)).card ≤ d+1 := by
  obtain ⟨C,hC,h⟩ := criticalPrefixCosecantRemainder_rankApprox
  refine ⟨C,hC,fun m n d => ?_⟩
  obtain ⟨B,hB,hE⟩ := h m n d
  exact (criticalSingularHigh_card_le_rank_of_frobenius _ B (by positivity) hE).trans hB

end CornerActualScan
end IsingInAField
