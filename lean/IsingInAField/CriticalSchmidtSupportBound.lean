import IsingInAField.CriticalSchmidtHolder
import Mathlib.Data.Complex.Norm
import Mathlib.Analysis.Normed.Group.Basic

open scoped BigOperators
namespace IsingInAField

/-- Cauchy--Schwarz after projecting onto the trial's left support. -/
theorem criticalSchmidt_overlap_of_support {X Y : Type*} [Fintype X] [Fintype Y]
    (U V : X → Y → ℂ) (s : Finset X) (hV : ∀ i ∉ s, ∀ j, V i j = 0) :
    Complex.normSq (∑ i, ∑ j, star (U i j) * V i j) ≤
      (∑ i ∈ s, ∑ j, Complex.normSq (U i j)) *
        (∑ i, ∑ j, Complex.normSq (V i j)) := by
  classical
  have hz : (∑ i, ∑ j, star (U i j) * V i j) =
      ∑ i ∈ s, ∑ j, star (U i j) * V i j := by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    simp [hV i hi]
  rw [hz]
  let P := s ×ˢ (Finset.univ : Finset Y)
  let f (a : X × Y) := ‖U a.1 a.2‖
  let g (a : X × Y) := ‖V a.1 a.2‖
  rw [← Finset.sum_product']
  have hnorm : ‖∑ a ∈ P, star (U a.1 a.2) * V a.1 a.2‖ ≤ ∑ a ∈ P, f a * g a := by
    simpa only [norm_mul,Complex.norm_conj,f,g,Complex.star_def] using
      norm_sum_le P (fun a => star (U a.1 a.2) * V a.1 a.2)
  rw [Complex.normSq_eq_norm_sq]
  calc
    _ ≤ (∑ a ∈ P, f a * g a)^2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (∑ a ∈ P, f a ^ 2) * ∑ a ∈ P, g a ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq P f g
    _ ≤ _ := by
      simp only [P,f,g,Complex.sq_norm]
      rw [Finset.sum_product s Finset.univ (fun a : X × Y => Complex.normSq (U a.1 a.2)),
        Finset.sum_product s Finset.univ (fun a : X × Y => Complex.normSq (V a.1 a.2))]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun i _ _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (V i j)))
        (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (U i j))

end IsingInAField
