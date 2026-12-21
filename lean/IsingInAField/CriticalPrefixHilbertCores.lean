import IsingInAField.CriticalPrefixHilbertSplit
import IsingInAField.CriticalHilbertCorner

open Matrix

namespace IsingInAField
namespace CornerActualScan

private def criticalInterfaceIndex {k m : ℕ} (h : k ≤ m) (i : Fin k) : Fin m :=
  ⟨i.val, i.isLt.trans_le h⟩

/-- Both directed prefix interfaces have precisely the same finite
Hilbert corner when read inward from the endpoint. -/
theorem criticalInterfaceHilbert_prefix_cores {m n k : ℕ} (hm : k ≤ m) (hn : k ≤ n) :
    ((criticalInterfaceHilbert m n).submatrix
      (criticalInterfaceIndex hm) (criticalInterfaceIndex hn) = criticalHilbertCorner k) ∧
    ((Matrix.of fun (i : Fin m) (j : Fin n) => criticalInterfaceHilbert m n i.rev j).submatrix
      (fun i => (criticalInterfaceIndex hm i).rev) (criticalInterfaceIndex hn) =
      criticalHilbertCorner k) ∧
    ((Matrix.of fun (i : Fin m) (j : Fin n) => criticalInterfaceHilbert m n i j.rev).submatrix
      (criticalInterfaceIndex hm) (fun j => (criticalInterfaceIndex hn j).rev) =
      criticalHilbertCorner k) := by
  refine ⟨?_,?_,?_⟩ <;> ext i j <;> simp only [Matrix.submatrix_apply,Matrix.of_apply,Fin.rev_rev] <;> simp [criticalInterfaceHilbert,criticalHilbertCorner,criticalInterfaceIndex]

/-- Prefix cores of side at most half the shorter arc have disjoint row
ranges and disjoint column ranges. -/
theorem criticalInterfaceHilbert_prefix_core_disjoint {m n k : ℕ}
    (hm : 2*k ≤ m) (hn : 2*k ≤ n) :
    Disjoint (Set.range (criticalInterfaceIndex (show k ≤ m by omega)))
      (Set.range (fun i => (criticalInterfaceIndex (show k ≤ m by omega) i).rev)) ∧
    Disjoint (Set.range (criticalInterfaceIndex (show k ≤ n by omega)))
      (Set.range (fun i => (criticalInterfaceIndex (show k ≤ n by omega) i).rev)) := by
  have H (l : ℕ) (h : 2*k ≤ l) :
      Disjoint (Set.range (criticalInterfaceIndex (show k ≤ l by omega)))
        (Set.range (fun i => (criticalInterfaceIndex (show k ≤ l by omega) i).rev)) := by
    rw [Set.disjoint_left]
    rintro i ⟨a,rfl⟩ ⟨b,hb⟩
    have he := congrArg (Fin.val : Fin l → ℕ) hb
    rw [Fin.val_rev] at he
    change l-((b.val)+1) = a.val at he
    have := a.isLt
    have := b.isLt
    omega
  exact ⟨H m hm,H n hn⟩

end CornerActualScan
end IsingInAField
