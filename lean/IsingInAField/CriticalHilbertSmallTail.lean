import IsingInAField.CriticalHilbertContinuousLimit
import IsingInAField.CriticalHilbertSortedTail
import IsingInAField.CornerSortKeys

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem criticalHilbert_exp_denominator {a : ℝ} (ha : 0 < a) :
    (1-Real.exp (-a))⁻¹ ≤ 1+a⁻¹ := by
  have he : 1+a ≤ Real.exp a := Real.add_one_le_exp a |> fun h => by linarith
  have hb : 0 < 1-Real.exp (-a) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ha))
  rw [← one_div]
  apply (div_le_iff₀ hb).mpr
  have he' := (one_div_le_one_div_of_le (show 0 < 1+a by positivity) he)
  rw [one_div,← Real.exp_neg] at he'
  have hx : Real.exp (-a) * (1+a) ≤ 1 := by
    apply (le_div_iff₀ (show 0 < 1+a by positivity)).mp
    exact he'
  have h1 : a*(1+a⁻¹)=a+1 := by field_simp
  apply le_of_mul_le_mul_left _ ha
  rw [← mul_assoc,h1,mul_one]
  nlinarith only [hx]

/-- Every positive fractional moment is O(log(2n)), including exponents
below one. The bound follows directly from the proved sorted tail. -/
theorem criticalHilbertEigenvalue_rpow_sum {β : ℝ} (hβ : 0 < β) {n : ℕ} (hn : n ≠ 0) :
    (∑ i : Fin n, (criticalHilbertEigenvalue n i)^β) ≤
      ((8/Real.pi)^β*(1/Real.log 2 + 1/(β*(Real.log 2)^2))) * Real.log (2*n) := by
  classical
  obtain ⟨e,h⟩ := exists_fin_equiv_monotone_key (fun i : Fin n => -criticalHilbertEigenvalue n i)
  let f : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n).symm).trans e
  have hf : Antitone (criticalHilbertEigenvalue n ∘ f) := by
    intro i j hij
    apply neg_le_neg_iff.mp
    exact h (show (finCongr (Fintype.card_fin n).symm) i ≤
      (finCongr (Fintype.card_fin n).symm) j from hij)
  let a := β*(Real.log 2)^2/Real.log (2*n)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hL : Real.log 2 ≤ Real.log (2*(n : ℝ)) :=
    Real.log_le_log (by norm_num) (by linarith)
  have hlog₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : 0 < Real.log (2*(n : ℝ)) := hlog₂.trans_le hL
  have ha : 0 < a := by unfold a; positivity
  let q := Real.exp (-a)
  have hq : 0 < q := Real.exp_pos _
  have hq' : q < 1 := (Real.exp_lt_one_iff).mpr (by linarith)
  have hterm (r : Fin n) : (criticalHilbertEigenvalue n (f r))^β ≤ (8/Real.pi)^β*q^r.val := by
    have hh := Real.rpow_le_rpow (criticalHilbertEigenvalue_mem n (f r)).1
      (criticalHilbertCorner_sorted_tail f hf r) hβ.le
    refine hh.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le,← Real.exp_mul]
    unfold q
    rw [← Real.exp_nat_mul]
    congr 2
    dsimp [a]
    ring
  calc
    _ = ∑ i, (criticalHilbertEigenvalue n (f i))^β := (f.sum_comp _).symm
    _ ≤ ∑ i : Fin n, (8/Real.pi)^β*q^i.val := Finset.sum_le_sum fun i _ => hterm i
    _ = (8/Real.pi)^β * ∑ i : Fin n, q^i.val := by rw [Finset.mul_sum]
    _ ≤ (8/Real.pi)^β*(1-q)⁻¹ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [Fin.sum_univ_eq_sum_range (fun i => q^i),← tsum_geometric_of_lt_one hq.le hq']
      exact (summable_geometric_of_lt_one hq.le hq').sum_le_tsum _ fun i _ => pow_nonneg hq.le _
    _ ≤ (8/Real.pi)^β * (1+a⁻¹) :=
      mul_le_mul_of_nonneg_left (criticalHilbert_exp_denominator ha) (by positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hA : a⁻¹ = (1/(β*(Real.log 2)^2))*Real.log (2*n) := by
        dsimp [a]
        rw [inv_div]
        ring
      rw [hA,add_mul]
      have h1 : 1 ≤ (1/Real.log 2)*Real.log (2*n) := by
        rw [one_div,mul_comm]
        exact (le_div_iff₀ hlog₂).mpr (by simpa using hL)
      linarith

/-- The small-singular-value tail in a single Hilbert corner is
uniformly negligible after logarithmic normalization. -/
theorem criticalHilbertEigenvalue_small_rpow {β ε : ℝ} (hβ : 0 < β) (hε : 0 ≤ ε)
    {n : ℕ} (hn : n ≠ 0) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => criticalHilbertEigenvalue n i ≤ ε),
        (criticalHilbertEigenvalue n i)^β) ≤
      ε^(β/2) * (((8/Real.pi)^(β/2)*(1/Real.log 2 + 1/((β/2)*(Real.log 2)^2))) *
        Real.log (2*n)) := by
  classical
  have hβ₂ : 0 < β/2 := by positivity
  calc
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n => criticalHilbertEigenvalue n i ≤ ε),
        ε^(β/2)*(criticalHilbertEigenvalue n i)^(β/2) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := (criticalHilbertEigenvalue_mem n i).1
      have he : criticalHilbertEigenvalue n i ≤ ε := (Finset.mem_filter.mp hi).2
      have hsplit : (criticalHilbertEigenvalue n i)^β =
          (criticalHilbertEigenvalue n i)^(β/2)*(criticalHilbertEigenvalue n i)^(β/2) := by
        rw [← Real.rpow_add' h (by linarith),show β/2+β/2=β by ring]
      rw [hsplit]
      apply mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h he hβ₂.le)
      positivity
    _ ≤ ∑ i : Fin n, ε^(β/2)*(criticalHilbertEigenvalue n i)^(β/2) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro i _ _
      exact mul_nonneg (Real.rpow_nonneg hε _) (Real.rpow_nonneg (criticalHilbertEigenvalue_mem n i).1 _)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (criticalHilbertEigenvalue_rpow_sum hβ₂ hn) (Real.rpow_nonneg hε _)

end CornerActualScan
end IsingInAField
