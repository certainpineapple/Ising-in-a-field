import IsingInAField.CriticalInterfaceDyadicTail
import IsingInAField.CriticalSingularRankApproximation

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- Entrywise integer powers of the interface kernel of order at least
two have polynomial rank at geometrically small thresholds. -/
theorem criticalInterfacePower_count (p : ℕ) (hp : 2 ≤ p) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m n d : ℕ,
      (criticalSingularHigh
        (Matrix.of fun i j => (criticalInterfaceHilbert m n i j)^p)
        (C*(3/4 : ℝ)^d)).card ≤ (d+1)^(2*p) := by
  let Z := Real.pi^2/6
  let W := (1/Real.pi)^(2*p)
  let D := (((p : ℝ)*2^p)^2*Z^2 + 2*Z)*W
  have hD : 0 ≤ D := by unfold D W Z; positivity
  let C := 1+Real.sqrt D
  have hC : 1 ≤ C := by unfold C; linarith [Real.sqrt_nonneg D]
  refine ⟨C,hC,?_⟩
  intro m n d
  let k := d+1
  have hk : 0 < k := by unfold k; omega
  let H := Matrix.of fun i j => (criticalInterfaceHilbert m n i j)^p
  let B := Matrix.of fun i j => (criticalInterfaceDyadic m n k k i j)^p
  have h₀ : (0 : ℝ) ≤ (1/2 : ℝ)^k := by positivity
  have h₁ : (1/2 : ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h₂ : ((1/2 : ℝ)^k)^2 ≤ (1/2 : ℝ)^k := by nlinarith
  have h₃ : (1/2 : ℝ)^k ≤ ((3/4 : ℝ)^d)^2 := by
    rw [← pow_mul, mul_comm]
    rw [show k=d+1 from rfl,pow_succ,pow_mul]
    exact (mul_le_of_le_one_right (by positivity) (by norm_num)).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) d)
  have hAB : (∑ i, ∑ j, ((H-B) i j)^2) ≤ (C*(3/4 : ℝ)^d)^2 := by
    have hE := criticalInterfaceDyadic_power_frobenius hp hk m n
    dsimp only at hE
    change (∑ i, ∑ j, ((H-B) i j)^2) ≤ _
    simp only [Matrix.sub_apply,H,B,Matrix.of_apply]
    apply hE.trans
    change (((p : ℝ)*2^p*(1/2 : ℝ)^k)^2*Z^2 + (2*(1/2 : ℝ)^k)*Z)*W ≤ (C*(3/4 : ℝ)^d)^2
    have hZW : 0 ≤ Z := by unfold Z; positivity
    have hW : 0 ≤ W := by unfold W; positivity
    have hfp : 0 ≤ (((p : ℝ)*2^p)^2*Z^2) := by positivity
    calc
      _ = ((((p : ℝ)*2^p)^2*Z^2)*((1/2 : ℝ)^k)^2 + 2*Z*(1/2 : ℝ)^k)*W := by ring
      _ ≤ ((((p : ℝ)*2^p)^2*Z^2)*(1/2 : ℝ)^k + 2*Z*(1/2 : ℝ)^k)*W :=
        mul_le_mul_of_nonneg_right
          (add_le_add_right (mul_le_mul_of_nonneg_left h₂ hfp) _) hW
      _ = D*(1/2 : ℝ)^k := by unfold D; ring
      _ ≤ D*((3/4 : ℝ)^d)^2 := mul_le_mul_of_nonneg_left h₃ hD
      _ ≤ _ := by
        rw [mul_pow,← Real.sq_sqrt hD]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (Real.sqrt_nonneg D) (by unfold C; linarith) _) (sq_nonneg _)
  have hB := criticalInterfaceDyadic_power_rank m n k k p
  refine (criticalSingularHigh_card_le_rank_of_frobenius H B
    (mul_nonneg (zero_le_one.trans hC) (by positivity)) hAB).trans ?_
  exact hB.trans_eq (by unfold k; rw [Nat.pow_mul,pow_two])

end CornerActualScan
end IsingInAField
