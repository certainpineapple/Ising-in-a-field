import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace IsingInAField

variable {L : Type*} [Fintype L] [DistribLattice L]

/-- Finite normalized expectation under a weight on a distributive lattice. -/
noncomputable def windingWeightedMean (weight observable : L → ℝ) : ℝ :=
  (∑ x, weight x * observable x) / ∑ x, weight x

omit [DistribLattice L] in
private theorem winding_add_abs_sum_nonneg (f : L → ℝ) :
    0 ≤ fun x => f x + ∑ y, |f y| := by
  intro x
  have hb : |f x| ≤ ∑ y, |f y| :=
    Finset.single_le_sum (fun y _ => abs_nonneg (f y)) (Finset.mem_univ x)
  change 0 ≤ f x + ∑ y, |f y|
  linarith only [neg_abs_le (f x), hb]

/-- The finite FKG inequality for real increasing observables. The lattice
condition is expressed multiplicatively, so the same statement applies to
weights supported on an induced Boolean domain. -/
theorem windingWeightedFKG (weight f g : L → ℝ) (hw : 0 ≤ weight)
    (hmod : ∀ x y, weight x * weight y ≤ weight (x ⊓ y) * weight (x ⊔ y))
    (hf : Monotone f) (hg : Monotone g) :
    (∑ x, weight x * f x) * (∑ x, weight x * g x) ≤
      (∑ x, weight x) * (∑ x, weight x * (f x * g x)) := by
  let a := ∑ x, |f x|
  let b := ∑ x, |g x|
  have hs := fkg (μ := weight) (f := fun x => f x + a) (g := fun x => g x + b)
    hw (winding_add_abs_sum_nonneg f) (winding_add_abs_sum_nonneg g)
    (fun _ _ hxy => add_le_add_right (hf hxy) _) (fun _ _ hxy => add_le_add_right (hg hxy) _) hmod
  have hprod (x : L) : weight x * ((f x + a) * (g x + b)) =
      weight x * (f x * g x) + weight x * f x * b +
      weight x * g x * a + weight x * (a * b) := by ring
  simp only [hprod] at hs
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul] at hs
  nlinarith only [hs]

/-- Positive association for finite normalized expectations. -/
theorem windingWeightedMean_fkg (weight f g : L → ℝ) (hw : 0 ≤ weight)
    (hmass : 0 < ∑ x, weight x)
    (hmod : ∀ x y, weight x * weight y ≤ weight (x ⊓ y) * weight (x ⊔ y))
    (hf : Monotone f) (hg : Monotone g) :
    windingWeightedMean weight f * windingWeightedMean weight g ≤
      windingWeightedMean weight (fun x => f x * g x) := by
  have hi := windingWeightedFKG weight f g hw hmod hf hg
  unfold windingWeightedMean
  rw [div_mul_div_comm]
  apply (le_div_iff₀ hmass).2
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ (mul_pos hmass hmass)).2
  nlinarith only [mul_le_mul_of_nonneg_right hi hmass.le]

/-- Decreasing observables are positively associated under the same
finite lattice condition. -/
theorem windingWeightedMean_fkg_antitone (weight f g : L → ℝ) (hw : 0 ≤ weight)
    (hmass : 0 < ∑ x, weight x)
    (hmod : ∀ x y, weight x * weight y ≤ weight (x ⊓ y) * weight (x ⊔ y))
    (hf : Antitone f) (hg : Antitone g) :
    windingWeightedMean weight f * windingWeightedMean weight g ≤
      windingWeightedMean weight (fun x => f x * g x) := by
  have hi := windingWeightedMean_fkg weight (fun x => -f x) (fun x => -g x) hw hmass hmod
    (fun _ _ hxy => neg_le_neg (hf hxy)) (fun _ _ hxy => neg_le_neg (hg hxy))
  simpa [windingWeightedMean, mul_neg, neg_mul_neg, Finset.sum_neg_distrib, neg_div] using hi

end IsingInAField
