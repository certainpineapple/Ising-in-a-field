import IsingInAField.CornerDiagonalReflection
import IsingInAField.CornerScanProduct
import IsingInAField.CornerBasisMatrix

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- An initial-to-diagonal history carries each previously visited
diagonal bit on subsequent rows. -/
def halfCornerCarry {N : ℕ} (p : Fin (N+1) → Bits (N+1)) : Prop :=
  ∀ (j : Fin N) (i : Fin (N+1)), i.val ≤ j.val → p j.castSucc i = p j.succ i

/-- Allowed histories with prescribed final diagonal. -/
abbrev HalfCornerHistory (N : ℕ) (d : Bits (N+1)) :=
  {p : Fin (N+1) → Bits (N+1) // halfCornerCarry p ∧ p (Fin.last N) = d}

noncomputable instance (N : ℕ) (d : Bits (N+1)) : Fintype (HalfCornerHistory N d) := by
  classical
  exact Subtype.fintype _

/-- A carried bit at or below the row index has its final diagonal value. -/
theorem halfCornerHistory_diag {N : ℕ} {d : Bits (N+1)} (p : HalfCornerHistory N d)
    (row i : Fin (N+1)) (hi : i ≤ row) : p.val row i = d i := by
  have hc (j : ℕ) (hj : row.val ≤ j) (hj' : j < N+1) : p.val ⟨j,hj'⟩ i = p.val row i := by
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ j hj ih =>
      have hN : j < N := by omega
      have ht := p.property.1 ⟨j,hN⟩ i (by change i.val ≤ j; exact (show i.val ≤ row.val from hi).trans hj)
      change p.val ⟨j,by omega⟩ i = p.val ⟨j+1,hj'⟩ i at ht
      exact ht.symm.trans (ih (by omega))
  have hlast := hc N (by have := row.isLt; omega) (Nat.lt_succ_self N)
  change p.val (Fin.last N) i = p.val row i at hlast
  rw [p.property.2] at hlast
  exact hlast.symm

/-- Whole allowed histories and physical strict lower-half spin assignments
are in bijection for each fixed diagonal. -/
def halfCornerHistoryEquiv (N : ℕ) (d : Bits (N+1)) :
    (LowerCorner (N+1) → Bool) ≃ HalfCornerHistory N d where
  toFun s := ⟨fun j i => if h : j < i then s ⟨(i,j),h⟩ else d i, by
    constructor
    · intro j i hi
      have hl : ¬ j.castSucc < i := by change ¬ j.val < i.val; omega
      have hr : ¬ j.succ < i := by change ¬ j.val+1 < i.val; omega
      simp [hl,hr]
    · funext i
      have hi : ¬ Fin.last N < i := by change ¬ N < i.val; exact Nat.not_lt_of_ge (Nat.le_of_lt_succ i.isLt)
      simp [hi]⟩
  invFun p v := p.val v.val.2 v.val.1
  left_inv s := by
    funext v
    simp [v.property]
  right_inv p := by
    apply Subtype.ext
    funext j i
    change (if h : j < i then p.val j i else d i) = p.val j i
    by_cases h : j < i
    · simp [h]
    · rw [dif_neg h,halfCornerHistory_diag p j i (le_of_not_gt h)]

/-- Each transition charges the incoming vertical bonds on the still
active bits and enforces the identity on earlier bits. -/
def halfCornerIncoming (N : ℕ) (q : ℝ) (row : Fin (N+1)) :
    Matrix (Bits (N+1)) (Bits (N+1)) ℝ :=
  Matrix.of fun a b => ∏ i : Fin (N+1),
    if i < row then (if a i = b i then 1 else 0) else cornerSpinBond q (a i) (b i)

/-- The lower half's chronological transfers are the transpose of the
reverse-ordered lower factors in the manuscript. -/
noncomputable def halfCornerRowValue (N : ℕ) (q x : ℝ) (row : Fin (N+1))
    (a : Bits (N+1)) : ℝ :=
  (Real.sqrt x)^(bitOccupation (a row)) *
    (∏ i ∈ Finset.univ.filter (fun i : Fin (N+1) => row < i), x^(bitOccupation (a i))) *
    q^(bitOccupation (a (Fin.last N))) *
    ∏ i ∈ Finset.univ.filter (fun i : Fin N => row ≤ i.castSucc),
      cornerSpinBond q (a i.castSucc) (a i.succ)

noncomputable def halfCornerChronological (N : ℕ) (q x : ℝ) :
    Matrix (Bits (N+1)) (Bits (N+1)) ℝ :=
  diagonal (halfCornerRowValue N q x 0) *
    scanMatrixProduct N (fun j => halfCornerIncoming N q j.succ *
      diagonal (halfCornerRowValue N q x j.succ))

/-- The explicit half transfer entering the positive Gram factorization. -/
noncomputable def halfCornerTransfer (N : ℕ) (q x : ℝ) :
    Matrix (Bits (N+1)) (Bits (N+1)) ℝ :=
  (halfCornerChronological N q x).transpose *
    (cornerBasisMatrix (N+1) q (Real.sqrt (1-q^2))).transpose



/-- The contribution from vertical bonds between two consecutive rows. -/
def halfCornerVerticalValue (N : ℕ) (q : ℝ) (p : Fin (N+1) → Bits (N+1)) (j : Fin N) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin (N+1) => j.succ ≤ i),
    cornerSpinBond q (p j.castSucc i) (p j.succ i)

private theorem halfCornerIncoming_apply (N : ℕ) (q : ℝ) (row : Fin (N+1)) (a b : Bits (N+1)) :
    halfCornerIncoming N q row a b =
      if ∀ i : Fin (N+1), i < row → a i = b i then
        ∏ i ∈ Finset.univ.filter (fun i : Fin (N+1) => row ≤ i), cornerSpinBond q (a i) (b i)
      else 0 := by
  classical
  unfold halfCornerIncoming
  rw [Matrix.of_apply]
  split_ifs with h
  · rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro i _
    by_cases hi : i < row
    · simp [hi,h i hi,not_le_of_gt hi]
    · simp [hi,le_of_not_gt hi]
  · push_neg at h
    obtain ⟨i,hi,hne⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi,hne])

/-- The chronological matrix has precisely the physical half-row histories,
with earlier diagonal bits fixed by carry and the last row. -/
theorem halfCornerChronological_path_sum (N : ℕ) (q x : ℝ) (a d : Bits (N+1)) :
    halfCornerChronological N q x a d =
      ∑ p : HalfCornerHistory N d,
        (if p.val 0 = a then 1 else 0) *
        (∏ j : Fin (N+1), halfCornerRowValue N q x j (p.val j)) *
        ∏ j : Fin N, halfCornerVerticalValue N q p.val j := by
  classical
  let wt := fun p : Fin (N+1) → Bits (N+1) =>
    (if p 0 = a then 1 else 0) *
      (∏ j : Fin (N+1), halfCornerRowValue N q x j (p j)) *
      ∏ j : Fin N, halfCornerVerticalValue N q p j
  rw [halfCornerChronological,scanMatrixProduct_initial_diagonal]
  have hsplit (p : Fin (N+1) → Bits (N+1)) :
      (if p 0 = a then halfCornerRowValue N q x 0 a else 0) *
      (∏ j : Fin N, (halfCornerIncoming N q j.succ *
        diagonal (halfCornerRowValue N q x j.succ)) (p j.castSucc) (p j.succ)) *
      (if p (Fin.last N) = d then 1 else 0) =
      if halfCornerCarry p ∧ p (Fin.last N) = d then wt p else 0 := by
    by_cases hed : p (Fin.last N) = d
    · by_cases hc : halfCornerCarry p
      · simp only [hed,hc,and_self,dif_pos,if_pos,mul_one]
        simp_rw [Matrix.mul_diagonal,halfCornerIncoming_apply]
        have hh (j : Fin N) : ∀ i : Fin (N+1), i < j.succ → p j.castSucc i = p j.succ i := by
          intro i hi
          apply hc j i
          exact Nat.le_of_lt_succ hi
        simp_rw [if_pos (hh _),Finset.prod_mul_distrib]
        unfold wt halfCornerVerticalValue
        rw [Fin.prod_univ_succ]
        split_ifs with h₀
        · rw [h₀]
          ring
        · simp
      · have hbad := hc
        unfold halfCornerCarry at hbad
        push_neg at hbad
        obtain ⟨j,i,hi,hne⟩ := hbad
        have hj : ¬ ∀ i : Fin (N+1), i < j.succ → p j.castSucc i = p j.succ i :=
          fun h => hne (h i (Nat.lt_succ_of_le hi))
        have hz : (halfCornerIncoming N q j.succ * diagonal (halfCornerRowValue N q x j.succ))
            (p j.castSucc) (p j.succ) = 0 := by
          rw [Matrix.mul_diagonal,halfCornerIncoming_apply,if_neg hj,zero_mul]
        rw [Finset.prod_eq_zero (Finset.mem_univ j) hz]
        simp [hed,hc]
    · simp [hed]
  simp_rw [hsplit]
  rw [← Finset.sum_filter,← Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]
end CornerActualScan
end IsingInAField
