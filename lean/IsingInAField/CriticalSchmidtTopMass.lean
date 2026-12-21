import Mathlib.Analysis.MeanInequalities

open scoped BigOperators
namespace IsingInAField

/-- A separating threshold makes the top-r mass the maximum over all
fractional selections with total weight at most r. Ties are allowed. -/
theorem criticalSchmidt_weighted_le_top_mass {ι : Type*} [Fintype ι]
    (p c : ι → ℝ) (s : Finset ι) (t : ℝ) (ht : 0 ≤ t)
    (hc0 : ∀ i, 0 ≤ c i) (hc1 : ∀ i, c i ≤ 1)
    (hcard : (∑ i, c i) ≤ (s.card : ℝ))
    (hhi : ∀ i ∈ s, t ≤ p i) (hlo : ∀ i ∉ s, p i ≤ t) :
    (∑ i, c i * p i) ≤ ∑ i ∈ s, p i := by
  classical
  have hsplit : (∑ i, c i*p i) =
      (∑ i, c i*(p i-t)) + t*(∑ i, c i) := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hsplit' : (∑ i ∈ s, p i) = (∑ i ∈ s, (p i-t)) + t*(s.card : ℝ) := by
    have hconst : t*(s.card : ℝ) = ∑ _i ∈ s, t := by
      simp [nsmul_eq_mul,mul_comm]
    rw [hconst,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have he : (∑ i, c i*(p i-t)) ≤ ∑ i ∈ s, (p i-t) := by
    have hfilter : (Finset.univ.filter fun i => i ∈ s) = s := by ext i; simp
    rw [← hfilter,Finset.sum_filter]
    -- Pointwise cutoff: outside s the contribution is nonpositive.
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ∈ s
    · rw [if_pos hi]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hc1 i) (sub_nonneg.mpr (hhi i hi))
    · rw [if_neg hi]
      exact mul_nonpos_of_nonneg_of_nonpos (hc0 i) (sub_nonpos.mpr (hlo i hi))
  rw [hsplit,hsplit']
  exact add_le_add he (mul_le_mul_of_nonneg_left hcard ht)

end IsingInAField
