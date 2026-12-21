import IsingInAField.CriticalPeriodicTransfer

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- One column of V in the original bit basis. -/
noncomputable def criticalLocalColumn (q : ℝ) (s a : Bool) : ℝ :=
  if a then (if s then Real.sqrt (1-q^2) else 0) else if s then q else 1

/-- The one-column transfer tensor with its two outer indices fixed. -/
noncomputable def criticalLocalSlice (q : ℝ) (a b : Bool) : Matrix Bool Bool ℝ :=
  ∑ s : Bool, (criticalLocalColumn q s a * criticalLocalColumn q s b) •
    vecMulVec (criticalLocalColumn q s) (criticalLocalColumn q s)

private theorem dot_criticalLocalColumn (q : ℝ) (hq : q^2 ≤ 1) (s t : Bool) :
    (criticalLocalColumn q s) ⬝ᵥ (criticalLocalColumn q t) = cornerSpinBond q s t := by
  cases s <;> cases t <;>
    simp [criticalLocalColumn,cornerSpinBond,dotProduct,Fintype.sum_bool,← pow_two,
      Real.sq_sqrt (sub_nonneg.mpr hq)]

private def finArrowHeadTail {S : Type*} (m : ℕ) : (Fin (m+1) → S) ≃ S × (Fin m → S) where
  toFun p := (p 0,fun i => p i.succ)
  invFun p := Fin.cons (α := fun _ => S) p.1 p.2
  left_inv p := by funext i; exact Fin.cases (by simp) (fun j => by simp) i
  right_inv p := by cases p; simp

theorem scanMatrixProduct_sum_choices {ι S R : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype S] [CommSemiring R]
    (m : ℕ) (A : Fin m → S → Matrix ι ι R) :
    scanMatrixProduct m (fun i => ∑ s, A i s) =
      ∑ p : Fin m → S, scanMatrixProduct m (fun i => A i (p i)) := by
  induction m with
  | zero => simp [scanMatrixProduct,Fintype.sum_unique]
  | succ m ih =>
    rw [scanMatrixProduct,ih]
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (finArrowHeadTail m).symm
    intro p
    simp only [scanMatrixProduct]
    rfl

theorem scanMatrixProduct_scalar {ι R : Type*}
    [Fintype ι] [DecidableEq ι] [CommSemiring R] (m : ℕ)
    (A : Fin m → Matrix ι ι R) (c : Fin m → R) :
    scanMatrixProduct m (fun j => c j • A j) =
      (∏ j, c j) • scanMatrixProduct m A := by
  induction m with
  | zero => simp [scanMatrixProduct]
  | succ m ih =>
    rw [scanMatrixProduct,ih,Fin.prod_univ_succ,scanMatrixProduct,
      smul_mul_assoc,mul_smul_comm,smul_smul]

private theorem vecMulVec_mul_vecMulVec' {ι R : Type*} [Fintype ι] [CommSemiring R]
    (a b c d : ι → R) :
    vecMulVec a b * vecMulVec c d = (b ⬝ᵥ c) • vecMulVec a d := by
  ext i j
  simp [Matrix.mul_apply,Matrix.vecMulVec,dotProduct,Finset.mul_sum,Finset.sum_mul,mul_comm,mul_left_comm]

private theorem trace_vecMulVec' {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (a b : ι → R) : trace (vecMulVec a b) = a ⬝ᵥ b := by
  simp [trace,diag_apply,Matrix.vecMulVec,dotProduct]

private theorem scan_rankOne {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (m : ℕ) (u : Fin (m+1) → ι → R) :
    scanMatrixProduct (m+1) (fun j => vecMulVec (u j) (u j)) =
      (∏ j : Fin m, u j.castSucc ⬝ᵥ u j.succ) • vecMulVec (u 0) (u (Fin.last m)) := by
  induction m with
  | zero => simp [scanMatrixProduct,show Fin.last 0 = (0 : Fin 1) from rfl]
  | succ m ih =>
    rw [scanMatrixProduct,ih,Fin.prod_univ_succ,mul_smul_comm,vecMulVec_mul_vecMulVec',smul_smul]
    simp only [Fin.succ_castSucc,Fin.succ_last,show (0 : Fin (m+1)).castSucc = 0 from rfl]
    rw [mul_comm]

private theorem criticalPeriodicSuccessor_castSucc {m : ℕ} (j : Fin m) :
    criticalPeriodicSuccessor j.castSucc = j.succ := by
  apply Fin.ext
  change (j.val+1)%(m+1) = j.val+1
  rw [Nat.mod_eq_of_lt (Nat.succ_lt_succ j.isLt)]

private theorem criticalPeriodicSuccessor_last (m : ℕ) :
    criticalPeriodicSuccessor (Fin.last m) = 0 := by
  apply Fin.ext
  change (m+1)%(m+1) = 0
  exact Nat.mod_self _

private theorem trace_rankOne_cyclic {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (m : ℕ) (u : Fin (m+1) → ι → R) :
    trace (scanMatrixProduct (m+1) (fun j => vecMulVec (u j) (u j))) =
      ∏ j, u j ⬝ᵥ u (criticalPeriodicSuccessor j) := by
  rw [scan_rankOne,Matrix.trace_smul,trace_vecMulVec',Fin.prod_univ_castSucc]
  simp only [smul_eq_mul,criticalPeriodicSuccessor_castSucc,criticalPeriodicSuccessor_last]
  rw [dotProduct_comm (u 0)]

/-- The periodic row transfer entry is the trace of the product of the
single-column contractions, including the closing spin bond. -/
theorem criticalPeriodicTransfer_apply_eq_localTrace (m : ℕ) (q : ℝ) (hq : q^2 ≤ 1)
    (a b : Bits (m+1)) :
    criticalPeriodicTransfer (m+1) q a b =
      trace (scanMatrixProduct (m+1) (fun j => criticalLocalSlice q (a j) (b j))) := by
  unfold criticalLocalSlice
  rw [scanMatrixProduct_sum_choices,Matrix.trace_sum]
  simp_rw [scanMatrixProduct_scalar,Matrix.trace_smul,trace_rankOne_cyclic,
    dot_criticalLocalColumn q hq,smul_eq_mul]
  unfold criticalPeriodicTransfer
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.transpose_apply,cornerBasisMatrix,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro s _
  change ((∏ j, criticalLocalColumn q (s j) (a j)) *
    criticalPeriodicRowWeight (m+1) q s) * (∏ j, criticalLocalColumn q (s j) (b j)) = _
  unfold criticalPeriodicRowWeight
  rw [mul_right_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]

end CornerActualScan
end IsingInAField
