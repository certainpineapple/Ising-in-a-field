import IsingInAField.CriticalAlternatingColumn
import IsingInAField.CornerScanProduct

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem criticalScan_constant {B R : Type*} [Fintype B] [DecidableEq B]
    [CommSemiring R] (M : Matrix B B R) (j : ℕ) :
    scanMatrixProduct j (fun _ => M) = M^j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [scanMatrixProduct,ih,pow_succ']

/-- A finite moment expansion in ket-to-bra chronological order, with
no independent endpoint at j=0 (the path has a single row). -/
theorem criticalSymmetricMoment_paths {B : Type*} [Fintype B] [DecidableEq B]
    (M : Matrix B B ℂ) (hM : M.transpose=M) (ψ : B → ℂ) (j : ℕ) :
    (∑ a, star (ψ a) * ((M^j).mulVec ψ) a) =
      ∑ p : Fin (j+1) → B,
        (∏ i : Fin j, M (p i.succ) (p i.castSucc))*ψ (p 0)*star (ψ (p (Fin.last j))) := by
  classical
  have hp : (M^j).transpose=M^j := by rw [Matrix.transpose_pow,hM]
  have hm (a b : B) : (M^j) a b = (M^j) b a :=
    (congrFun (congrFun hp a) b).symm
  have hs (a b : B) : M a b = M b a :=
    (congrFun (congrFun hM a) b).symm
  let f (p : Fin (j+1) → B) := ∏ i : Fin j, M (p i.succ) (p i.castSucc)
  have hentry (a b : B) :
      (M^j) a b = ∑ p : Fin (j+1) → B,
        (if p 0=b then 1 else 0)*f p*(if p (Fin.last j)=a then 1 else 0) := by
    rw [hm a b,← criticalScan_constant M,scanMatrixProduct_eq_whole_path_sum]
    apply Finset.sum_congr rfl
    intro p _
    have he : (∏ t : Fin j, M (p t.castSucc) (p t.succ)) = f p :=
      Finset.prod_congr rfl (fun t _ => hs _ _)
    rw [he]
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,hentry,Finset.sum_mul]
  conv_lhs =>
    enter [2,a]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single (p (Fin.last j))]
  · rw [Finset.sum_eq_single (p 0)]
    · simp
      ring
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro a _ ha
    apply Finset.sum_eq_zero
    intro b _
    simp [Ne.symm ha]
  · simp

/-- The original transfer is real symmetric without assuming
positivity or replacing it with its rotated version. -/
theorem criticalTrialTransfer_map_transpose (L : ℕ) (q : ℝ) :
    ((criticalPeriodicTransfer L q).map Complex.ofRealHom).transpose =
      (criticalPeriodicTransfer L q).map Complex.ofRealHom := by
  have h : (criticalPeriodicTransfer L q).transpose = criticalPeriodicTransfer L q := by
    simp [criticalPeriodicTransfer, Matrix.transpose_mul,Matrix.mul_assoc]
  ext a b
  exact congrArg Complex.ofReal (congrFun (congrFun h a) b)

end CornerActualScan
end IsingInAField
