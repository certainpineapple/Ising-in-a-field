import IsingInAField.CriticalFermionicReorder
import Mathlib.Data.ZMod.Basic

open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- Each arc contributes only the parity of its occupied modes. -/
def criticalSegmentParity {L s : ℕ} (arc : Fin L → Fin s) (a : Bits L)
    (c : Fin s) : ZMod 2 :=
  ∑ i ∈ Finset.univ.filter (fun i => arc i=c), if a i then 1 else 0

/-- The occupied inversion parity is a bilinear function of the segment
parities whenever the inversion relation is constant on segment pairs. -/
theorem criticalOccupiedInversions_segment_parity {L s : ℕ} (σ : Equiv.Perm (Fin L))
    (arc : Fin L → Fin s) (crossing : Fin s → Fin s → Bool)
    (h : ∀ i j, (i < j ∧ σ j < σ i) ↔ crossing (arc i) (arc j) = true)
    (a : Bits L) :
    (criticalOccupiedInversions σ a : ZMod 2) =
      ∑ u : Fin s, ∑ v : Fin s, if crossing u v then
        criticalSegmentParity arc a u * criticalSegmentParity arc a v else 0 := by
  unfold criticalOccupiedInversions
  rw [Finset.card_eq_sum_ones,Nat.cast_sum]
  simp only [Finset.sum_filter,Nat.cast_ite,Nat.cast_zero,Nat.cast_one]
  rw [Fintype.sum_prod_type]
  let o (i : Fin L) : ZMod 2 := if a i then 1 else 0
  let f (i j : Fin L) : ZMod 2 := if crossing (arc i) (arc j) then o i*o j else 0
  have he (i j : Fin L) :
      (if i < j ∧ σ j < σ i ∧ a i = true ∧ a j = true then (1 : ZMod 2) else 0) =
        f i j := by
    simp only [← and_assoc,h]
    cases hi : a i <;> cases hj : a j <;> cases hc : crossing (arc i) (arc j) <;>
      simp [f,o,hi,hj,hc]
  simp_rw [he]
  let g (u v : Fin s) := ∑ i ∈ Finset.univ.filter (fun i => arc i=u),
    ∑ j ∈ Finset.univ.filter (fun j => arc j=v), f i j
  have hg (u v : Fin s) : g u v = if crossing u v then
      criticalSegmentParity arc a u * criticalSegmentParity arc a v else 0 := by
    unfold g criticalSegmentParity
    split <;> rename_i hv
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      simp [f, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2,hv,o]
    · refine Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj => ?_
      simp [f, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2,hv]
  simp_rw [← hg]
  unfold g
  symm
  calc
    _ = ∑ u : Fin s, ∑ i ∈ Finset.univ.filter (fun i => arc i=u),
        ∑ v : Fin s, ∑ j ∈ Finset.univ.filter (fun j => arc j=v), f i j := by
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.sum_comm]
    _ = _ := by simp_rw [Finset.sum_fiberwise]

end CornerActualScan
end IsingInAField
