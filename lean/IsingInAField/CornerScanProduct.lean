import IsingInAField.CornerScanHistory
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

open Matrix
open scoped BigOperators

namespace IsingInAField

variable {B K : Type*} [Fintype B] [DecidableEq B] [CommSemiring K]

/-- The chronological product of possibly different transfer matrices. -/
def scanMatrixProduct : (m : ℕ) → (Fin m → Matrix B B K) → Matrix B B K
  | 0, _ => 1
  | m+1, M => M 0 * scanMatrixProduct m (fun i => M i.succ)

private def scanPathWeight : (m : ℕ) → (Fin m → Matrix B B K) →
    B → B → (Fin m → B) → K
  | 0, _, a, b, _ => if a = b then 1 else 0
  | m+1, M, a, b, p => M 0 a (p 0) * scanPathWeight m (fun i => M i.succ) (p 0) b (fun i => p i.succ)

private def scanPathHeadTail (m : ℕ) : (Fin (m+1) → B) ≃ B × (Fin m → B) where
  toFun p := (p 0, fun i => p i.succ)
  invFun p := Fin.cons (α := fun _ => B) p.1 p.2
  left_inv p := by
    funext i
    exact Fin.cases (by simp) (fun j => by simp) i
  right_inv p := by
    apply Prod.ext
    · simp
    · funext i
      simp

private theorem scanMatrixProduct_eq_path_sum (m : ℕ) (M : Fin m → Matrix B B K) (a b : B) :
    scanMatrixProduct m M a b = ∑ p : Fin m → B, scanPathWeight m M a b p := by
  classical
  induction m generalizing a with
  | zero => simp [scanMatrixProduct, scanPathWeight, Fintype.sum_unique, Matrix.one_apply]
  | succ m ih =>
    rw [scanMatrixProduct, Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    symm
    apply Fintype.sum_equiv (scanPathHeadTail (B := B) m)
    intro p
    rfl

omit [Fintype B] in
private theorem scanPathWeight_eq_whole_path (m : ℕ) (M : Fin m → Matrix B B K)
    (a b : B) (p : Fin m → B) :
    scanPathWeight m M a b p =
      (∏ t : Fin m, M t (Fin.cons (α := fun _ => B) a p t.castSucc) (Fin.cons (α := fun _ => B) a p t.succ)) *
        (if Fin.cons (α := fun _ => B) a p (Fin.last m) = b then 1 else 0) := by
  induction m generalizing a with
  | zero => simp [scanPathWeight, show Fin.last 0 = (0 : Fin 1) by decide]
  | succ m ih =>
    have hcons : Fin.cons (α := fun _ => B) (p 0) (fun i => p i.succ) = p := by
      funext t
      exact Fin.cases (by simp) (fun j => by simp) t
    rw [scanPathWeight, ih, hcons, Fin.prod_univ_succ, mul_assoc]
    simp only [show (0 : Fin (m+1)).castSucc = 0 from rfl, Fin.cons_zero, Fin.cons_succ,
      ← Fin.succ_last, ← Fin.succ_castSucc]

/-- The chronological matrix product sums over whole histories with
the two fixed boundary rows enforced by equality indicators. -/
theorem scanMatrixProduct_eq_whole_path_sum (m : ℕ) (M : Fin m → Matrix B B K) (a b : B) :
    scanMatrixProduct m M a b = ∑ p : Fin (m+1) → B,
      (if p 0 = a then 1 else 0) *
        (∏ t : Fin m, M t (p t.castSucc) (p t.succ)) *
          (if p (Fin.last m) = b then 1 else 0) := by
  classical
  rw [scanMatrixProduct_eq_path_sum]
  simp_rw [scanPathWeight_eq_whole_path]
  symm
  rw [← (scanPathHeadTail (B := B) m).symm.sum_comp, Fintype.sum_prod_type]
  change (∑ x : B, ∑ p : Fin m → B,
    (if Fin.cons (α := fun _ => B) x p 0 = a then 1 else 0) *
      (∏ t : Fin m, M t (Fin.cons (α := fun _ => B) x p t.castSucc)
        (Fin.cons (α := fun _ => B) x p t.succ)) *
      (if Fin.cons (α := fun _ => B) x p (Fin.last m) = b then 1 else 0)) = _
  rw [Finset.sum_eq_single a]
  · simp only [Fin.cons_zero, if_true, one_mul]
  · intro x _ hx
    simp [hx]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- A diagonal initial weight charges the first cut exactly once. -/
theorem scanMatrixProduct_initial_diagonal (m : ℕ) (M : Fin m → Matrix B B K)
    (initial : B → K) (a b : B) :
    (diagonal initial * scanMatrixProduct m M) a b = ∑ p : Fin (m+1) → B,
      (if p 0 = a then initial a else 0) *
        (∏ t : Fin m, M t (p t.castSucc) (p t.succ)) *
          (if p (Fin.last m) = b then 1 else 0) := by
  rw [diagonal_mul, scanMatrixProduct_eq_whole_path_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs <;> simp [mul_assoc]

end IsingInAField
