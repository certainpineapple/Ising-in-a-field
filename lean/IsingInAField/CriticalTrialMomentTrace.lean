import IsingInAField.CriticalAssignedColumnTrace
import IsingInAField.CriticalTrialMomentPaths

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private def columnAssignmentEquiv (j L : ℕ) :
    (Fin (j+1) → Bits L) ≃ (Fin L → Bits (j+1)) where
  toFun b x i := b i x
  invFun c i x := c x i
  left_inv _ := rfl
  right_inv _ := rfl

private def columnChoiceHeadTail {S : Type*} (m : ℕ) : (Fin (m+1) → S) ≃ S × (Fin m → S) where
  toFun p := (p 0, fun i => p i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv p := by funext i; exact Fin.cases (by simp) (fun _ => by simp) i
  right_inv p := by cases p; simp

/-- Multilinearity of the ordered product permits independent
column assignments before the trace. -/
private theorem criticalColumn_scan_sum {B S : Type*} [Fintype B] [DecidableEq B] [Fintype S]
    (L : ℕ) (A : Fin L → S → Matrix B B ℂ) :
    scanMatrixProduct L (fun i => ∑ s, A i s) =
      ∑ b : Fin L → S, scanMatrixProduct L (fun i => A i (b i)) := by
  induction L with
  | zero => simp [scanMatrixProduct,Fintype.sum_unique]
  | succ L ih =>
    rw [scanMatrixProduct,ih]
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    apply Fintype.sum_equiv (columnChoiceHeadTail L).symm
    intro p
    simp only [scanMatrixProduct]
    rfl

private theorem criticalColumn_scan_pairs {B : Type*} [Fintype B] [DecidableEq B] (k : ℕ)
    (M : Fin (2*k) → Matrix B B ℂ) :
    scanMatrixProduct (2*k) M =
      scanMatrixProduct k (fun i => M ⟨2*i.val,by have := i.isLt; omega⟩ *
        M ⟨2*i.val+1,by have := i.isLt; omega⟩) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change scanMatrixProduct (2*k+1+1) M = _
    rw [scanMatrixProduct,scanMatrixProduct,scanMatrixProduct,ih,Matrix.mul_assoc]
    congr 1

private theorem criticalColumnAlternating_scan {B : Type*} [Fintype B] [DecidableEq B]
    (k : ℕ) (C : Matrix B B ℂ) :
    scanMatrixProduct (2*k) (fun x => if x.val%2=0 then C else Cᴴ) = (C*Cᴴ)^k := by
  rw [criticalColumn_scan_pairs]
  have h (i : Fin k) :
      (if (2*i.val)%2=0 then C else Cᴴ) *
        (if (2*i.val+1)%2=0 then C else Cᴴ) = C*Cᴴ := by
    rw [if_pos (by omega),if_neg (by omega)]
  simp_rw [h]
  clear h
  induction k with
  | zero => rfl
  | succ k ih => rw [scanMatrixProduct,ih,pow_succ']

/-- The first half of E23 L232–234: the exact finite transfer moment
for all vertical heights j, with no asymptotic or optimizer assumption.
The L=2(k+1) convention covers every positive even physical width. -/
theorem criticalAlternatingTrial_transferMoment_trace {D : ℕ} (q : ℝ) (hq : q^2 ≤ 1)
    (A : Bool → Matrix (Fin D) (Fin D) ℂ) (j k : ℕ) :
    (∑ a, star (criticalAlternatingTrial A (k+1) a) *
      ((((criticalPeriodicTransfer (2*(k+1)) q).map Complex.ofRealHom)^j).mulVec
        (criticalAlternatingTrial A (k+1))) a) =
      Matrix.trace ((criticalTrialColumn q A j * (criticalTrialColumn q A j)ᴴ)^(k+1)) := by
  let L := 2*(k+1)
  let C := criticalTrialColumn q A j
  let G (x : Fin L) (b : Bits (j+1)) :=
    if x.val%2=0 then criticalAssignedColumn q A j b else (criticalAssignedColumn q A j b)ᴴ
  rw [criticalSymmetricMoment_paths _ (criticalTrialTransfer_map_transpose L q)]
  have hG (x : Fin L) :
      (∑ b, G x b) = if x.val%2=0 then C else Cᴴ := by
    by_cases hx : x.val%2=0
    · simp only [G,hx,if_pos,C,criticalTrialColumn_eq_sum_assigned]
    · simp only [G,hx,if_neg,if_false,C,criticalTrialColumn_eq_sum_assigned]
      ext a b
      simp only [Matrix.sum_apply,Matrix.conjTranspose_apply,star_sum]
  have hscan := criticalColumn_scan_sum L G
  simp_rw [hG] at hscan
  rw [criticalColumnAlternating_scan] at hscan
  change _ = Matrix.trace ((C*Cᴴ)^(k+1))
  rw [hscan,Matrix.trace_sum]
  apply Fintype.sum_equiv (columnAssignmentEquiv j L)
  intro b
  symm
  exact criticalAssigned_trace_factor q hq A j k b

end CornerActualScan
end IsingInAField
