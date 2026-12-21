import IsingInAField.CriticalMPSCutRank
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Group.List.Basic

open Matrix

namespace IsingInAField
namespace CornerActualScan

theorem criticalMPS_scan_eq_list_prod {B : Type*} [Fintype B] [DecidableEq B]
    (n : ℕ) (M : Fin n → Matrix B B ℂ) :
    scanMatrixProduct n M = (List.ofFn M).prod := by
  induction n with
  | zero => simp [scanMatrixProduct]
  | succ n ih => rw [scanMatrixProduct,List.ofFn_succ,List.prod_cons,ih]

/-- Exact chronological block grouping of equal-length arcs, before the
periodic trace is taken. Valid also for blocks of one site. -/
theorem criticalMPS_scan_equal_arcs {B : Type*} [Fintype B] [DecidableEq B]
    (a n : ℕ) (M : Fin (a*n) → Matrix B B ℂ) :
    scanMatrixProduct (a*n) M = scanMatrixProduct a
      (fun i => scanMatrixProduct n (fun j => M (finProdFinEquiv (i,j)))) := by
  simp only [criticalMPS_scan_eq_list_prod]
  rw [List.ofFn_mul,List.prod_flatten,List.map_ofFn]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  change (List.ofFn fun j : Fin n => M ⟨i.val*n+j.val, (Nat.add_lt_add_left j.isLt _).trans_le
    (by simpa [Nat.add_mul] using Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt))⟩).prod =
    (List.ofFn fun j : Fin n => M (finProdFinEquiv (i,j))).prod
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext j
  apply congrArg M
  apply Fin.ext
  simp only [finProdFinEquiv_apply_val]
  ring

end CornerActualScan
end IsingInAField
