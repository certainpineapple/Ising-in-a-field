import Mathlib.NumberTheory.ZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

namespace IsingInAField
namespace CornerActualScan

set_option maxHeartbeats 1000000

noncomputable def criticalZetaTerm (anti : Bool) (r : ℕ) : ℝ :=
  (if anti then (-1 : ℝ)^r else 1) / (r : ℝ)^2

private theorem criticalZetaTerm_abs (anti : Bool) (r : ℕ) :
    |criticalZetaTerm anti r| = 1 / (r : ℝ)^2 := by
  cases anti <;> simp [criticalZetaTerm,abs_div,abs_pow]

theorem criticalZetaTerm_hasSum (anti : Bool) :
    HasSum (criticalZetaTerm anti) (if anti then -Real.pi^2/12 else Real.pi^2/6) := by
  cases anti
  · exact hasSum_zeta_two
  · have heq (r : ℕ) : 1 / ((2*r : ℕ) : ℝ)^2 = (1 / (r : ℝ)^2) / 4 := by
      push_cast
      rw [mul_pow,div_mul_eq_div_div]
      ring
    have he : HasSum (fun r : ℕ => 1 / ((2*r : ℕ) : ℝ)^2) (Real.pi^2/6/4) := by
      simp_rw [heq]
      exact hasSum_zeta_two.div_const _
    have ho := (hasSum_zeta_two.summable.comp_injective
      (show Function.Injective (fun r : ℕ => 2*r+1) by intro a b h; dsimp at h; omega)).hasSum
    let S : ℝ := ∑' r : ℕ, 1 / ((2*r+1 : ℕ) : ℝ)^2
    have ho' : HasSum (fun r : ℕ => 1 / ((2*r+1 : ℕ) : ℝ)^2) S := ho
    have htotal' : HasSum (fun r : ℕ => 1 / (r : ℝ)^2) (Real.pi^2/6/4 + S) :=
      HasSum.even_add_odd (f := fun r : ℕ => 1 / (r : ℝ)^2) he ho'
    have htotal : Real.pi^2/6/4 + S = Real.pi^2/6 := htotal'.unique hasSum_zeta_two
    have hA (r : ℕ) : criticalZetaTerm true (2*r) = 1/((2*r : ℕ) : ℝ)^2 := by
      simp [criticalZetaTerm,pow_mul]
    have hB (r : ℕ) : criticalZetaTerm true (2*r+1) = -(1/((2*r+1 : ℕ) : ℝ)^2) := by
      simp [criticalZetaTerm,pow_add,pow_mul,neg_div]
    have ha : HasSum (fun r : ℕ => criticalZetaTerm true (2*r)) (Real.pi^2/6/4) := by
      simpa only [hA] using he
    have hb : HasSum (fun r : ℕ => criticalZetaTerm true (2*r+1))
        (-(∑' r : ℕ, 1 / ((2*r+1 : ℕ) : ℝ)^2)) := by
      simpa only [hB] using ho.neg
    have H : HasSum (criticalZetaTerm true) (Real.pi^2/6/4 - S) := by
      rw [sub_eq_add_neg]
      exact HasSum.even_add_odd (f := criticalZetaTerm true) ha hb
    simp only [if_true]
    rw [show -Real.pi^2/12 = Real.pi^2/6/4 - S by linarith]
    exact H

/-- The exact two-sided zeta contribution for the periodic and midpoint grids. -/
theorem criticalZeta_int_hasSum (anti : Bool) :
    HasSum (fun r : ℤ => criticalZetaTerm anti r.natAbs)
      (if anti then -Real.pi^2/6 else Real.pi^2/3) := by
  have h := criticalZetaTerm_hasSum anti
  have hzero : criticalZetaTerm anti 0 = 0 := by simp [criticalZetaTerm]
  have htail : HasSum (fun r : ℕ => criticalZetaTerm anti (r+1))
      (if anti then -Real.pi^2/12 else Real.pi^2/6) := by
    simpa [hzero] using (hasSum_nat_add_iff' 1).2 h
  have hn : HasSum (fun r : ℕ => criticalZetaTerm anti (Int.negSucc r).natAbs)
      (if anti then -Real.pi^2/12 else Real.pi^2/6) := htail
  have H := HasSum.of_nat_of_neg_add_one
    (f := fun r : ℤ => criticalZetaTerm anti r.natAbs) h hn
  cases anti
  · simp only [Bool.false_eq_true,if_false] at H ⊢
    rwa [show Real.pi^2/6 + Real.pi^2/6 = Real.pi^2/3 by ring] at H
  · simp only [if_true] at H ⊢
    rwa [show -Real.pi^2/12 + -Real.pi^2/12 = -Real.pi^2/6 by ring] at H

end CornerActualScan
end IsingInAField
