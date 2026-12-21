import Mathlib.Data.Matrix.ColumnRowPartitioned
import IsingInAField.CriticalInterfaceOuterRectangles
import IsingInAField.CriticalHilbertSingularCount
import IsingInAField.CriticalSingularRankApproximation

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- Split an interval at k, preserving the natural order on each side. -/
def criticalIntervalSplit {n k : ℕ} (h : k ≤ n) : (Fin k ⊕ Fin (n-k)) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem criticalIntervalSplit_left {n k : ℕ} (h : k ≤ n) (i : Fin k) :
    (criticalIntervalSplit h (.inl i)).val = i.val := by
  simp [criticalIntervalSplit]

theorem criticalIntervalSplit_right {n k : ℕ} (h : k ≤ n) (i : Fin (n-k)) :
    (criticalIntervalSplit h (.inr i)).val = k+i.val := by
  simp [criticalIntervalSplit]

/-- The square kept near a single interface, in the ordinary
increasing distance coordinates. -/
noncomputable def criticalInterfaceCore {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.reindex (criticalIntervalSplit hm) (criticalIntervalSplit hn)
    (Matrix.fromBlocks (criticalHilbertCorner k) 0 0 0)

noncomputable def criticalInterfaceRowResidual (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.reindex (criticalIntervalSplit (show m/2 ≤ m by omega)) (Equiv.refl _)
    (Matrix.fromRows 0 (criticalInterfaceOuterRows m n))

noncomputable def criticalInterfaceColResidual {m n : ℕ} (hn : m/2 ≤ n) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.reindex (criticalIntervalSplit (show m/2 ≤ m by omega)) (criticalIntervalSplit hn)
    (Matrix.fromBlocks 0 (criticalInterfaceOuterCols m n) 0 0)

theorem criticalInterface_split {m n : ℕ} (hn : m/2 ≤ n) :
    criticalInterfaceHilbert m n =
      criticalInterfaceCore (show m/2 ≤ m by omega) hn +
        criticalInterfaceRowResidual m n + criticalInterfaceColResidual hn := by
  let R := criticalIntervalSplit (show m/2 ≤ m by omega)
  let C := criticalIntervalSplit hn
  ext i j
  obtain ⟨i,rfl⟩ := R.surjective i
  obtain ⟨j,rfl⟩ := C.surjective j
  cases i <;> cases j <;>
    simp [R,C,criticalInterfaceCore,criticalInterfaceRowResidual,criticalInterfaceColResidual,
      criticalInterfaceHilbert,criticalHilbertCorner,criticalInterfaceOuterRows,
      criticalInterfaceOuterCols,criticalIntervalSplit_left,criticalIntervalSplit_right,
      Matrix.reindex_apply] <;> push_cast <;> ring_nf <;> simp

theorem criticalInterfaceRowResidual_count {m : ℕ} (hm : 2 ≤ m) (n d : ℕ) :
    (criticalSingularHigh (criticalInterfaceRowResidual m n)
      (2/Real.pi*(1/3 : ℝ)^d)).card ≤ d := by
  let A := criticalInterfaceOuterRows m n
  let t := 2/Real.pi*(1/3 : ℝ)^d
  have ht : 0 ≤ t := by unfold t; positivity
  have hG : criticalRightGram (Matrix.fromRows (0 : Matrix (Fin (m/2)) (Fin n) ℝ) A) =
      criticalRightGram A := by
    ext i j
    simp [criticalRightGram,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.fromRows]
  rw [criticalInterfaceRowResidual,criticalSingularHigh_reindex _ _ _ ht,
    criticalSingularHigh_card_eq_gram_roots _ ht,hG,← criticalSingularHigh_card_eq_gram_roots _ ht]
  exact criticalInterfaceOuterRows_count hm n d

theorem criticalInterfaceColResidual_count {m n : ℕ} (hm : 2 ≤ m) (hn : m/2 ≤ n) (d : ℕ) :
    (criticalSingularHigh (criticalInterfaceColResidual hn)
      (2/Real.pi*(1/3 : ℝ)^d)).card ≤ d := by
  let A := criticalInterfaceOuterCols m n
  let E := (0 : Matrix (Fin (m-m/2)) (Fin (m/2)) ℝ)
  let t := 2/Real.pi*(1/3 : ℝ)^d
  have ht : 0 ≤ t := by unfold t; positivity
  have hB : (Matrix.fromBlocks 0 A 0 0 : Matrix
      (Fin (m/2) ⊕ Fin (m-m/2)) (Fin (m/2) ⊕ Fin (n-m/2)) ℝ) =
      Matrix.reindex (Equiv.refl _) (Equiv.sumComm _ _) (Matrix.fromBlocks A 0 0 E) := by
    ext (i|i) (j|j) <;> simp [E,Matrix.reindex_apply]
  unfold criticalInterfaceColResidual
  rw [criticalSingularHigh_reindex _ _ _ ht,hB,criticalSingularHigh_reindex _ _ _ ht,
    criticalSingularHigh_fromBlocks _ _ ht]
  have h0 : (criticalSingularHigh E t).card = 0 := by
    have h := criticalSingularHigh_card_le_rank_of_frobenius E 0 ht (by unfold E; simp; exact sq_nonneg _)
    simpa using h
  rw [h0,add_zero]
  exact criticalInterfaceOuterCols_count hm d

end CornerActualScan
end IsingInAField
