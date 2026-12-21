import IsingInAField.CriticalMPSArcProduct
import IsingInAField.CriticalPeriodicLocalTrace

open Matrix
open scoped BigOperators
namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalFoldingWordSlice {m : ℕ} (q : ℝ) (a b : Bits m) : Matrix Bool Bool ℝ :=
  scanMatrixProduct m (fun i => criticalLocalSlice q (a i) (b i))

theorem criticalFolding_localSlice_symmetric (q : ℝ) (a b : Bool) :
    (criticalLocalSlice q a b).transpose = criticalLocalSlice q a b := by
  ext i j
  simp only [criticalLocalSlice,Matrix.transpose_apply,Matrix.sum_apply,Matrix.smul_apply,
    Matrix.vecMulVec_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro s _
  ring

private theorem criticalFolding_ofFn_reverse {R : Type*} (n : ℕ) (f : Fin n→R) :
    List.ofFn (fun i => f i.rev)=(List.ofFn f).reverse := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.ofFn_succ' f,List.concat_eq_append,List.reverse_concat]
    simp only [Fin.rev_zero,Fin.rev_succ]
    rw [ih (fun i => f i.castSucc)]

private theorem criticalFolding_scanReal_eq_list_prod {B : Type*} [Fintype B] [DecidableEq B]
    (n : ℕ) (M : Fin n → Matrix B B ℝ) :
    scanMatrixProduct n M = (List.ofFn M).prod := by
  induction n with
  | zero => simp [scanMatrixProduct]
  | succ n ih => rw [scanMatrixProduct,List.ofFn_succ,List.prod_cons,ih]

private theorem criticalFolding_list_transpose {B : Type*} [Fintype B] [DecidableEq B]
    (l : List (Matrix B B ℝ)) : l.prodᵀ = (l.reverse.map Matrix.transpose).prod := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.prod_cons,Matrix.transpose_mul,ih,List.reverse_cons,List.map_append,List.prod_append]
    simp

/-- Reversing a word transposes its horizontal transfer. The distinction
between symmetric single-site factors and their noncommuting product is kept. -/
theorem criticalFolding_word_reflect {m : ℕ} (q : ℝ) (a b : Bits m) :
    criticalFoldingWordSlice q (fun i => a i.rev) (fun i => b i.rev) =
      (criticalFoldingWordSlice q a b)ᵀ := by
  unfold criticalFoldingWordSlice
  rw [criticalFolding_scanReal_eq_list_prod,criticalFolding_scanReal_eq_list_prod]
  let M (i : Fin m) := criticalLocalSlice q (a i) (b i)
  change (List.ofFn (fun i => M i.rev)).prod = (List.ofFn M).prodᵀ
  rw [criticalFolding_list_transpose,← criticalFolding_ofFn_reverse,List.map_ofFn]
  congr 1
  apply congrArg List.ofFn
  funext i
  exact (criticalFolding_localSlice_symmetric q _ _).symm

/-- The reflected endpoint kernel is the actual transfer entry of the doubled
word. In particular the seam contributes a trace, rather than an extra
horizontal dimension factor. -/
theorem criticalFolding_reflected_row_entry {m : ℕ} (hm : 0<m) (q : ℝ) (hq : q^2≤1)
    (a b c d : Bits m) :
    criticalPeriodicTransfer (m+m) q (Fin.append a (fun i => c i.rev))
      (Fin.append b (fun i => d i.rev)) =
        Matrix.trace (criticalFoldingWordSlice q a b*(criticalFoldingWordSlice q c d)ᵀ) := by
  have hentry (N : ℕ) (hN : 0<N) (a b : Bits N) :
      criticalPeriodicTransfer N q a b =
        Matrix.trace (scanMatrixProduct N (fun i => criticalLocalSlice q (a i) (b i))) := by
    cases N with
    | zero => omega
    | succ t => exact criticalPeriodicTransfer_apply_eq_localTrace t q hq a b
  rw [hentry _ (by omega),← criticalFolding_word_reflect]
  unfold criticalFoldingWordSlice
  simp only [criticalFolding_scanReal_eq_list_prod,← List.prod_append]
  apply congrArg Matrix.trace
  apply congrArg List.prod
  rw [← List.ofFn_fin_append]
  apply congrArg List.ofFn
  funext i
  refine Fin.addCases (motive := fun i =>
    criticalLocalSlice q (Fin.append a (fun i => c i.rev) i) (Fin.append b (fun i => d i.rev) i) =
      Fin.append (fun i => criticalLocalSlice q (a i) (b i))
        (fun i => criticalLocalSlice q (c i.rev) (d i.rev)) i)
    (fun j => by simp only [Fin.append_left]) (fun j => by simp only [Fin.append_right]) i

end CornerActualScan
end IsingInAField
