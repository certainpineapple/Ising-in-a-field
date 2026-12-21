import IsingInAField.CriticalHilbertCarlemanCycle
import Mathlib.Algebra.Order.Floor.Semiring

open MeasureTheory Set
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- Unit cells tiling the positive interval of the piecewise constant
Hilbert kernel embedding. -/
def criticalHilbertUnitCell {ι : Type*} {n : ℕ} (p : ι → Fin n) : Set (ι → ℝ) :=
  univ.pi fun i => Ico ((p i).val+1/2) ((p i).val+3/2)

theorem criticalHilbertUnitCell_measurable {ι : Type*} [Finite ι] {n : ℕ} (p : ι → Fin n) :
    MeasurableSet (criticalHilbertUnitCell p) :=
  (measurableSet_pi (Set.to_countable _)).mpr (Or.inl fun _ _ => measurableSet_Ico)

theorem criticalHilbertUnitCell_volume {ι : Type*} [Fintype ι] {n : ℕ} (p : ι → Fin n) :
    volume (criticalHilbertUnitCell p) = 1 := by
  unfold criticalHilbertUnitCell
  rw [volume_pi,Measure.pi_pi]
  simp only [Real.volume_Ico]
  apply Finset.prod_eq_one
  intro i _
  rw [show ((p i).val : ℝ)+3/2-((p i).val+1/2) = 1 by ring,ENNReal.ofReal_one]

theorem criticalHilbertUnitCell_partition {ι : Type*} (n : ℕ) :
    (⋃ p : ι → Fin n, criticalHilbertUnitCell p) =
      univ.pi (fun _ : ι => Ico (1/2 : ℝ) (n+1/2)) := by
  classical
  ext x
  simp only [mem_iUnion,criticalHilbertUnitCell,mem_pi,mem_univ,true_implies,mem_Ico]
  constructor
  · rintro ⟨p,hp⟩ i
    have hn : ((p i).val : ℝ)+1 ≤ n := by exact_mod_cast (p i).isLt
    have h := hp i
    exact ⟨by linarith [show 0 ≤ ((p i).val : ℝ) by positivity], by linarith⟩
  · intro hx
    have hn (i : ι) : 0 ≤ x i-1/2 := sub_nonneg.mpr (hx i).1
    let p (i : ι) : Fin n := ⟨⌊x i-1/2⌋₊, (Nat.floor_lt (hn i)).2 (by linarith [(hx i).2])⟩
    refine ⟨p, fun i => ?_⟩
    change ((⌊x i-1/2⌋₊ : ℕ) : ℝ)+1/2 ≤ x i ∧ x i < ((⌊x i-1/2⌋₊ : ℕ) : ℝ)+3/2
    exact ⟨by linarith [Nat.floor_le (hn i)], by linarith [Nat.lt_floor_add_one (x i-1/2)]⟩

theorem criticalHilbertUnitCell_disjoint {ι : Type*} {n : ℕ} :
    Pairwise (fun p q : ι → Fin n => Disjoint (criticalHilbertUnitCell p) (criticalHilbertUnitCell q)) := by
  intro p q hpq
  rw [Set.disjoint_left]
  intro x hp hq
  apply hpq
  funext i
  apply Fin.ext
  have h₁ : ((p i).val : ℝ)+1/2 ≤ x i ∧ x i < (p i).val+3/2 := hp i (mem_univ _)
  have h₂ : ((q i).val : ℝ)+1/2 ≤ x i ∧ x i < (q i).val+3/2 := hq i (mem_univ _)
  by_contra hn
  rcases lt_or_gt_of_ne hn with h | h
  · have hh : ((p i).val : ℝ)+1 ≤ (q i).val := by exact_mod_cast h
    linarith
  · have hh : ((q i).val : ℝ)+1 ≤ (p i).val := by exact_mod_cast h
    linarith

theorem criticalHilbertUnitCell_integral_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ)
    (f : (ι → ℝ) → ℝ)
    (h : IntegrableOn f (univ.pi fun _ => Ico (1/2 : ℝ) (n+1/2))) :
    (∫ x in univ.pi (fun _ => Ico (1/2 : ℝ) (n+1/2)), f x) =
      ∑ p : ι → Fin n, ∫ x in criticalHilbertUnitCell p, f x := by
  rw [← criticalHilbertUnitCell_partition] at h ⊢
  rw [integral_iUnion criticalHilbertUnitCell_measurable criticalHilbertUnitCell_disjoint h,
    tsum_fintype]

end CornerActualScan
end IsingInAField
