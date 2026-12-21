import IsingInAField.CriticalHilbertSchur

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- Finite weighted Schur bound in Euclidean coordinates. -/
theorem critical_matrix_schur_euclidean {ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : Matrix ι κ ℝ) (u : ι → ℝ) (v : κ → ℝ) (K : ℝ)
    (hu : ∀ i, 0 < u i) (hv : ∀ j, 0 < v j) (hK : 0 ≤ K)
    (hrow : ∀ i, ∑ j, |A i j| * v j ≤ K*u i)
    (hcol : ∀ j, ∑ i, |A i j| * u i ≤ K*v j) (x : κ → ℝ) :
    (∑ i, (A.mulVec x i)^2) ≤ K^2 * ∑ j, (x j)^2 := by
  have hcs (i : ι) : (A.mulVec x i)^2 ≤ (K*u i)*(∑ j, |A i j| * (x j)^2 / v j) := by
    have habs : |A.mulVec x i| ≤ ∑ j, |A i j| * |x j| := by
      simpa only [Matrix.mulVec,dotProduct,abs_mul] using
        (Finset.abs_sum_le_sum_abs (fun j => A i j*x j) Finset.univ)
    have h1 (j : κ) : 0 ≤ |A i j| * v j := mul_nonneg (abs_nonneg _) (hv j).le
    have h2 (j : κ) : 0 ≤ |A i j| * (x j)^2 / v j := div_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (hv j).le
    have hp (j : κ) : (|A i j| * |x j|)^2 =
        (|A i j| * v j)*(|A i j| * (x j)^2/v j) := by
      rw [mul_pow]
      field_simp [(hv j).ne']
      calc
        _ = (A i j)^2 * (x j)^2 * v j := rfl
        _ = |A i j|^2 * (x j)^2 * v j := by rw [sq_abs]
        _ = _ := by ring
    calc
      _ = |A.mulVec x i|^2 := (sq_abs _).symm
      _ ≤ (∑ j, |A i j| * |x j|)^2 := pow_le_pow_left₀ (abs_nonneg _) habs _
      _ ≤ (∑ j, |A i j| * v j) * (∑ j, |A i j| * (x j)^2/v j) :=
        Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul Finset.univ
          (fun j _ => h1 j) (fun j _ => h2 j) (fun j _ => hp j)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hrow i) (Finset.sum_nonneg (fun j _ => h2 j))
  calc
    _ ≤ ∑ i, (K*u i)*(∑ j, |A i j| * (x j)^2/v j) := Finset.sum_le_sum (fun i _ => hcs i)
    _ = ∑ j, K*((x j)^2/v j)*(∑ i, |A i j| * u i) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ j, K*((x j)^2/v j)*(K*v j) := by
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hcol j) (mul_nonneg hK (div_nonneg (sq_nonneg _) (hv j).le))
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      field_simp [(hv j).ne']
      ring

/-- The entrywise dyadic error therefore has Euclidean operator norm
at most the geometric error factor times 4/π. -/
theorem criticalHilbertApproximation_schur (n d : ℕ) (x : Fin n → ℝ) :
    (∑ i, ((criticalHilbertCorner n - criticalHilbertApproximation n d).mulVec x i)^2) ≤
      ((4/Real.pi)*(1/2 : ℝ)^d)^2 * ∑ j, (x j)^2 := by
  let A := criticalHilbertCorner n - criticalHilbertApproximation n d
  let w (i : Fin n) := criticalHilbertWeight i.val
  let K := (4/Real.pi)*(1/2 : ℝ)^d
  have hp : 0 ≤ (1/2 : ℝ)^d := by positivity
  have hr (i : Fin n) : (∑ j, |A i j| * w j) ≤ K*w i := by
    calc
      _ ≤ ∑ j, ((1/2 : ℝ)^d * criticalHilbertCorner n i j)*w j := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_right (criticalHilbertApproximation_entry_bound n d i j)
          (criticalHilbertWeight_pos _).le
      _ = (1/2 : ℝ)^d * ∑ j, criticalHilbertCorner n i j*w j := by
        simp only [mul_assoc,Finset.mul_sum]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (criticalHilbertCorner_weighted_row i) hp
        unfold K
        rwa [show (1/2 : ℝ)^d * (4/Real.pi*criticalHilbertWeight i.val) =
          (4/Real.pi)*(1/2 : ℝ)^d*w i by dsimp [w]; ring] at h
  have hc (j : Fin n) : (∑ i, |A i j| * w i) ≤ K*w j := by
    calc
      _ ≤ ∑ i, ((1/2 : ℝ)^d * criticalHilbertCorner n j i)*w i := by
        apply Finset.sum_le_sum
        intro i _
        have he : criticalHilbertCorner n i j = criticalHilbertCorner n j i := by
          simp [criticalHilbertCorner,add_comm]
        rw [← he]
        exact mul_le_mul_of_nonneg_right (criticalHilbertApproximation_entry_bound n d i j)
          (criticalHilbertWeight_pos _).le
      _ = (1/2 : ℝ)^d * ∑ i, criticalHilbertCorner n j i*w i := by
        simp only [mul_assoc,Finset.mul_sum]
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (criticalHilbertCorner_weighted_row j) hp
        unfold K
        rwa [show (1/2 : ℝ)^d * (4/Real.pi*criticalHilbertWeight j.val) =
          (4/Real.pi)*(1/2 : ℝ)^d*w j by dsimp [w]; ring] at h
  exact critical_matrix_schur_euclidean A w w K
    (fun i => criticalHilbertWeight_pos _) (fun j => criticalHilbertWeight_pos _)
    (by unfold K; positivity) hr hc x

end CornerActualScan
end IsingInAField
