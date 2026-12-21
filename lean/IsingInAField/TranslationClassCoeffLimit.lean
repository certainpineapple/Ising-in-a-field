import IsingInAField.SquareBoxLogCoeffSum
import Mathlib.Analysis.Complex.Basic

open Filter Topology

namespace IsingInAField

/-- A finite family of fixed nonempty supports has a limiting weighted
contribution equal to the sum of its weights, after division by the box area. -/
theorem tendsto_squareSupportTranslation_weighted_sum
    {ι : Type*} (s : Finset ι) (support : ι → Finset LatticeVertex)
    (hs : ∀ i ∈ s, (support i).Nonempty) (weight : ι → ℂ) :
    Tendsto (fun L : ℕ =>
      (∑ i ∈ s.attach, ((squareSupportTranslations (support i.1) (hs i.1 i.2) L).card : ℂ) *
        weight i.1) / (L : ℂ) ^ 2) atTop (𝓝 (∑ i ∈ s, weight i)) := by
  have hcount (i : ↥s) :
      Tendsto (fun L : ℕ =>
        ((squareSupportTranslations (support i.1) (hs i.1 i.2) L).card : ℂ) / (L : ℂ) ^ 2)
        atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast] using
      (Complex.continuous_ofReal.tendsto 1).comp
        (squareSupportTranslations_normalized_tendsto_one (support i.1) (hs i.1 i.2))
  have hsum := tendsto_finset_sum s.attach (fun i _ => (hcount i).mul_const (weight i.1))
  simp only [one_mul, Finset.sum_attach] at hsum
  refine hsum.congr (fun L => ?_)
  rw [div_eq_mul_inv, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => div_mul_eq_mul_div _ _ _

/-- The degree-n candidate coefficient in the plane is the finite sum over
the unique anchored representatives of that degree. -/
noncomputable def squareAnchoredLogCoeff (q : ℂ) (n : ℕ) : ℂ :=
  ∑ d ∈ anchoredDegreeMonomials n, squareSupportLogCoeff q d

/-- Specialization to the connected degree-n exponents with the paper's
highest-row rightmost anchoring convention. -/
theorem tendsto_anchoredDegreeMonomials_logCoeff (q : ℂ) (n : ℕ) :
    Tendsto (fun L : ℕ =>
      (∑ d ∈ (anchoredDegreeMonomials n).attach,
        ((squareSupportTranslations d.1.support
          ((mem_anchoredDegreeMonomials.mp d.2).2.2.choose) L).card : ℂ) *
        squareSupportLogCoeff q d.1) / (L : ℂ) ^ 2)
      atTop (𝓝 (squareAnchoredLogCoeff q n)) := by
  exact tendsto_squareSupportTranslation_weighted_sum _ Finsupp.support
    (fun _ hd => (mem_anchoredDegreeMonomials.mp hd).2.2.choose) (squareSupportLogCoeff q)


/-- For each positive degree, the ordinary plus-box logarithmic coefficient
per site converges to the sum over the anchored translation representatives. -/
theorem tendsto_coeff_squareUniformActivityLog_squareBox (q : ℂ) (n : ℕ) (hn : 0 < n) :
    Tendsto (fun L : ℕ =>
      PowerSeries.coeff ℂ n (formalLog (squareUniformActivitySeries (squareBox L) q)) /
        (L : ℂ) ^ 2) atTop (𝓝 (squareAnchoredLogCoeff q n)) := by
  refine (tendsto_anchoredDegreeMonomials_logCoeff q n).congr (fun L => ?_)
  rw [coeff_squareUniformActivityLog_squareBox q L n hn]
end IsingInAField
