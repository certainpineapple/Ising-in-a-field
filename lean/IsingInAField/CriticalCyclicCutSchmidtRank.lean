import IsingInAField.CriticalStableCutCrossInversions
import IsingInAField.CriticalOneSidedSectorRank

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private def occ (x : Bool) : ZMod 2 := if x then 1 else 0

private def sector {p m : ℕ} (label : Fin p → Fin m) (a : Bits p) (u : Fin m) : ZMod 2 :=
  ∑ i ∈ Finset.univ.filter (fun i => label i=u), occ (a i)

private theorem sector_sum {p m : ℕ} (label : Fin p → Fin m) (a : Bits p)
    (good : Fin m → Bool) (c : ZMod 2) :
    (∑ i : Fin p, if good (label i) then c*occ (a i) else 0) =
      ∑ u : Fin m, if good u then c*sector label a u else 0 := by
  symm
  rw [← Finset.sum_fiberwise Finset.univ label (fun i => if good (label i) then c*occ (a i) else 0)]
  apply Finset.sum_congr rfl
  intro u _
  by_cases hu : good u = true
  · simp only [hu,if_pos,sector,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    simp [(Finset.mem_filter.mp hi).2,hu]
  · rw [if_neg hu]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    simp [(Finset.mem_filter.mp hi).2,hu]

/-- Rank at most 2^m times spin rank if only the complement's m arcs
are intact in the old linear coordinates. Selected arcs may wrap. -/
theorem criticalStableCut_rank_column_arcs {p q m : ℕ}
    (σ : Equiv.Perm (Fin (p+q))) (hs : criticalStableCut σ) (w : Bits (p+q) → ℂ)
    (label : Fin q → Fin m) (good : Fin p → Fin m → Bool)
    (hg : ∀ i j, (σ.symm (Fin.natAdd p j) < σ.symm (Fin.castAdd q i)) ↔
      good i (label j) = true) :
    (criticalCutCoefficients p q ((criticalFermionicReorder σ).mulVec w)).rank ≤
      2^m * (criticalSpinCutCoefficients σ w).rank := by
  let z (a : Bits p) (y : Fin m → ZMod 2) :=
    (-1 : ℂ)^((∑ i, ∑ u, if good i u then occ (a i)*y u else 0) : ZMod 2).val
  have hsign (a : Bits p) (b : Bits q) :
      (-1 : ℂ)^criticalOccupiedInversions σ
        ((criticalReorderedBits σ).symm (Fin.append a b)) = z a (sector label b) := by
    rw [criticalOccupationSign_pow_modTwo,criticalStableCut_cross_inversionParity σ hs]
    simp_rw [hg]
    change (-1 : ℂ)^((∑ i, ∑ j, if good i (label j) then occ (a i)*occ (b j) else 0) :
      ZMod 2).val = _
    simp_rw [sector_sum]
    rfl
  have h := criticalRank_column_sector_multiplier (criticalSpinCutCoefficients σ w) (sector label) z
  rw [show criticalCutCoefficients p q ((criticalFermionicReorder σ).mulVec w) =
    Matrix.of (fun a b => z a (sector label b) * criticalSpinCutCoefficients σ w a b) by
      ext a b
      simp only [criticalCutCoefficients,Matrix.of_apply,criticalFermionicReorder_mulVec_eq,hsign,
        criticalSpinCutCoefficients]]
  simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using h

/-- Row-sector counterpart: the selected arcs are intact, and a
complementary arc may wrap around the chosen linear origin. -/
theorem criticalStableCut_rank_row_arcs {p q m : ℕ}
    (σ : Equiv.Perm (Fin (p+q))) (hs : criticalStableCut σ) (w : Bits (p+q) → ℂ)
    (label : Fin p → Fin m) (good : Fin q → Fin m → Bool)
    (hg : ∀ i j, (σ.symm (Fin.natAdd p j) < σ.symm (Fin.castAdd q i)) ↔
      good j (label i) = true) :
    (criticalCutCoefficients p q ((criticalFermionicReorder σ).mulVec w)).rank ≤
      2^m * (criticalSpinCutCoefficients σ w).rank := by
  let z (b : Bits q) (x : Fin m → ZMod 2) :=
    (-1 : ℂ)^((∑ j, ∑ u, if good j u then occ (b j)*x u else 0) : ZMod 2).val
  have hsign (a : Bits p) (b : Bits q) :
      (-1 : ℂ)^criticalOccupiedInversions σ
        ((criticalReorderedBits σ).symm (Fin.append a b)) = z b (sector label a) := by
    rw [criticalOccupationSign_pow_modTwo,criticalStableCut_cross_inversionParity σ hs]
    simp_rw [hg]
    change (-1 : ℂ)^((∑ i, ∑ j, if good j (label i) then occ (a i)*occ (b j) else 0) :
      ZMod 2).val = _
    rw [Finset.sum_comm]
    simp_rw [mul_comm (occ (a _)) (occ (b _)),sector_sum]
    rfl
  have h := criticalRank_row_sector_multiplier (criticalSpinCutCoefficients σ w) (sector label) z
  rw [show criticalCutCoefficients p q ((criticalFermionicReorder σ).mulVec w) =
    Matrix.of (fun a b => z b (sector label a) * criticalSpinCutCoefficients σ w a b) by
      ext a b
      simp only [criticalCutCoefficients,Matrix.of_apply,criticalFermionicReorder_mulVec_eq,hsign,
        criticalSpinCutCoefficients]]
  simpa only [Fintype.card_fun,Fintype.card_fin,ZMod.card] using h

/-- Inclusive cyclic intervals in fixed linear coordinates.  When the
start is greater than the end the interval wraps through site zero. -/
def criticalCyclicArc {L : ℕ} (start finish x : Fin L) : Prop :=
  if start ≤ finish then start ≤ x ∧ x ≤ finish else start ≤ x ∨ x ≤ finish

/-- Arbitrary-origin rank bound for a cut whose two sides each consist
of m genuine cyclic arcs. The membership hypotheses give exact covers
on each side in old site coordinates, and cross-side disjointness.
Since any wrapping arc contains site zero, at least one side has all
its arcs intact in the old linear coordinates. -/
theorem criticalStableCyclicCut_schmidtRank_le {p q m : ℕ}
    (σ : Equiv.Perm (Fin (p+q))) (hs : criticalStableCut σ) (w : Bits (p+q) → ℂ)
    (rowLabel : Fin p → Fin m) (colLabel : Fin q → Fin m)
    (rowStart rowEnd colStart colEnd : Fin m → Fin (p+q))
    (hr : ∀ i, criticalCyclicArc (rowStart (rowLabel i)) (rowEnd (rowLabel i))
      (σ.symm (Fin.castAdd q i)))
    (hc : ∀ j, criticalCyclicArc (colStart (colLabel j)) (colEnd (colLabel j))
      (σ.symm (Fin.natAdd p j)))
    (hd : ∀ u v x, criticalCyclicArc (rowStart u) (rowEnd u) x →
      ¬ criticalCyclicArc (colStart v) (colEnd v) x) :
    (criticalCutCoefficients p q ((criticalFermionicReorder σ).mulVec w)).rank ≤
      2^m * (criticalSpinCutCoefficients σ w).rank := by
  by_cases hcol : ∀ u, colStart u ≤ colEnd u
  · apply criticalStableCut_rank_column_arcs σ hs w colLabel
      (fun i v => decide (colEnd v < σ.symm (Fin.castAdd q i)))
    intro i j
    let v := colLabel j
    let x := σ.symm (Fin.castAdd q i)
    let y := σ.symm (Fin.natAdd p j)
    have hy : colStart v ≤ y ∧ y ≤ colEnd v := by
      simpa [criticalCyclicArc,hcol] using hc j
    have hx : ¬ (colStart v ≤ x ∧ x ≤ colEnd v) := by
      simpa [criticalCyclicArc,hcol] using hd (rowLabel i) v x (hr i)
    simp only [decide_eq_true_eq]
    change y < x ↔ colEnd v < x
    constructor
    · intro h
      exact lt_of_not_ge (fun hh => hx ⟨hy.1.trans h.le,hh⟩)
    · exact fun h => lt_of_le_of_lt hy.2 h
  · push_neg at hcol
    obtain ⟨v,hv⟩ := hcol
    have hrow (u : Fin m) : rowStart u ≤ rowEnd u := by
      by_contra hu
      let x : Fin (p+q) := ⟨0,Nat.zero_lt_of_lt (colEnd v).isLt⟩
      have hx (a : Fin (p+q)) : x ≤ a := Nat.zero_le _
      have hR : criticalCyclicArc (rowStart u) (rowEnd u) x := by
        unfold criticalCyclicArc
        rw [if_neg hu]
        exact Or.inr (hx _)
      have hC : criticalCyclicArc (colStart v) (colEnd v) x := by
        unfold criticalCyclicArc
        rw [if_neg (not_le_of_gt hv)]
        exact Or.inr (hx _)
      exact hd u v x hR hC
    apply criticalStableCut_rank_row_arcs σ hs w rowLabel
      (fun j u => decide (σ.symm (Fin.natAdd p j) < rowStart u))
    intro i j
    let u := rowLabel i
    let x := σ.symm (Fin.castAdd q i)
    let y := σ.symm (Fin.natAdd p j)
    have hx : rowStart u ≤ x ∧ x ≤ rowEnd u := by
      simpa [criticalCyclicArc,hrow] using hr i
    have hy : ¬ (rowStart u ≤ y ∧ y ≤ rowEnd u) := by
      intro hy
      exact hd u (colLabel j) y (by simpa [criticalCyclicArc,hrow] using hy) (hc j)
    simp only [decide_eq_true_eq]
    change y < x ↔ y < rowStart u
    constructor
    · intro h
      exact lt_of_not_ge (fun hh => hy ⟨hh,h.le.trans hx.2⟩)
    · exact fun h => lt_of_lt_of_le h hx.1

end CornerActualScan
end IsingInAField
