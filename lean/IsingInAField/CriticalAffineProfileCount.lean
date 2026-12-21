import IsingInAField.CriticalPhaseFarApproximation
import IsingInAField.CriticalPhasePolynomialRemainder
import IsingInAField.CriticalSingularRankApproximation

open Matrix Set
open scoped Polynomial

namespace IsingInAField
namespace CornerActualScan

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- An affine sample of a real analytic profile, divided by the
length to power p, has uniform geometric Frobenius approximation. -/
theorem critical_affine_profile_count (f : ℝ → ℝ) {C q : ℝ} (hC : 0 ≤ C)
    (hq : 0 ≤ q)
    (hP : ∀ d : ℕ, ∃ P : ℝ[X], P.natDegree ≤ d ∧
      ∀ t ∈ Icc (0 : ℝ) 1, |f t-P.eval (t-1/2)| ≤ C*q^d)
    (x : ι → ℝ) (y : κ → ℝ) (hxy : ∀ i j, x i+y j ∈ Icc (0 : ℝ) 1)
    {L : ℝ} (hL : 1 ≤ L) (hi : (Fintype.card ι : ℝ) ≤ L)
    (hj : (Fintype.card κ : ℝ) ≤ L) {p : ℕ} (hp : 1 ≤ p) (d : ℕ) :
    (criticalSingularHigh (Matrix.of fun i j => (1/L^p)*f (x i+y j)) (C*q^d)).card ≤ d+1 := by
  obtain ⟨P,hPdeg,herr⟩ := hP d
  let Q := Polynomial.C (1/L^p)*P
  let A := Matrix.of fun i j => (1/L^p)*f (x i+y j)
  let B := Matrix.of fun i j => Q.eval ((x i-1/2)+y j)
  let E := C*q^d
  have hE : 0 ≤ E := mul_nonneg hC (pow_nonneg hq _)
  have hLP : L ≤ L^p := by
    conv_lhs => rw [← pow_one L]
    exact pow_le_pow_right₀ hL hp
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hb (i : ι) (j : κ) : |(A-B) i j| ≤ E/L := by
    change |(1/L^p)*f (x i+y j) - Q.eval ((x i-1/2)+y j)| ≤ _
    rw [show x i-1/2+y j=x i+y j-1/2 by ring]
    rw [show Q = Polynomial.C (1/L^p)*P from rfl,Polynomial.eval_mul,Polynomial.eval_C,
      ← mul_sub,abs_mul,abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1/L^p)]
    have h := herr (x i+y j) (hxy i j)
    calc
      _ ≤ (1/L^p)*E := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ (1/L)*E := mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hL₀ hLP) hE
      _ = _ := by ring
  have hAB : (∑ i, ∑ j, ((A-B) i j)^2) ≤ E^2 := by
    calc
      _ ≤ ∑ _i : ι, ∑ _j : κ, (E/L)^2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
          rw [← sq_abs ((A-B) i j)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hb i j) _
      _ = (Fintype.card ι : ℝ)*(Fintype.card κ : ℝ)*(E/L)^2 := by simp [mul_assoc]
      _ ≤ L^2*(E/L)^2 := by
        rw [pow_two L]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hi hj (by positivity) hL₀.le) (sq_nonneg _)
      _ = _ := by field_simp
  refine (criticalSingularHigh_card_le_rank_of_frobenius A B hE hAB).trans ?_
  exact (critical_polynomial_sample_rank Q (fun i => x i-1/2) y).trans
    (Nat.add_le_add_right ((Polynomial.natDegree_C_mul_le _ _).trans hPdeg) 1)

end CornerActualScan
end IsingInAField
