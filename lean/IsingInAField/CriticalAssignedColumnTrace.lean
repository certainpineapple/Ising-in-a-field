import IsingInAField.CriticalFiniteColumnTensor
import IsingInAField.CornerScanProduct

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem criticalColumn_scanMap {B R S : Type*} [Fintype B] [DecidableEq B]
    [CommSemiring R] [CommSemiring S] (g : R →+* S) (L : ℕ)
    (A : Fin L → Matrix B B R) :
    (scanMatrixProduct L A).map g = scanMatrixProduct L (fun i => (A i).map g) := by
  induction L with
  | zero => simp [scanMatrixProduct,Matrix.map_one, map_zero, map_one]
  | succ L ih => rw [scanMatrixProduct,scanMatrixProduct,Matrix.map_mul,ih]

private theorem criticalColumn_traceMap {B R S : Type*} [Fintype B]
    [CommSemiring R] [CommSemiring S] (g : R →+* S) (A : Matrix B B R) :
    (A.map g).trace = g A.trace := by
  simp [Matrix.trace,Matrix.diag_apply,map_sum]

/-- W is symmetric separately in the two horizontal registers. -/
theorem criticalLocalSlice_transpose (q : ℝ) (a b : Bool) :
    (criticalLocalSlice q a b).transpose = criticalLocalSlice q a b := by
  ext x y
  simp [criticalLocalSlice,Matrix.transpose_apply,Matrix.vecMulVec_apply,mul_comm]

/-- W is also invariant under interchanging the two vertical spins. -/
theorem criticalLocalSlice_swap_bits (q : ℝ) (a b : Bool) :
    criticalLocalSlice q a b = criticalLocalSlice q b a := by
  simp [criticalLocalSlice,mul_comm]

/-- Un-summed column tensor for a single vertical word. -/
noncomputable def criticalAssignedColumn {D : ℕ} (q : ℝ)
    (A : Bool → Matrix (Fin D) (Fin D) ℂ) (j : ℕ) (b : Bits (j+1)) :
    Matrix (Bits j × (Fin D × Fin D)) (Bits j × (Fin D × Fin D)) ℂ :=
  criticalColumnTensor (fun i => (criticalLocalSlice q (b i.succ) (b i.castSucc)).map Complex.ofRealHom)
    (A (b 0)) ((A (b (Fin.last j))).map (starRingEnd ℂ))

theorem criticalTrialColumn_eq_sum_assigned {D : ℕ} (q : ℝ)
    (A : Bool → Matrix (Fin D) (Fin D) ℂ) (j : ℕ) :
    criticalTrialColumn q A j = ∑ b, criticalAssignedColumn q A j b := by
  ext x y
  simp [criticalTrialColumn,criticalAssignedColumn,criticalColumnTensor,Complex.ofReal_prod,Matrix.sum_apply]

/-- The horizontal slice is real symmetric; taking a column adjoint
therefore adjoints the two auxiliary slots without reversing W order. -/
theorem criticalAssignedColumn_adjoint {D : ℕ} (q : ℝ)
    (A : Bool → Matrix (Fin D) (Fin D) ℂ) (j : ℕ) (b : Bits (j+1)) :
    (criticalAssignedColumn q A j b)ᴴ =
      criticalColumnTensor
        (fun i => (criticalLocalSlice q (b i.succ) (b i.castSucc)).map Complex.ofRealHom)
        (A (b 0))ᴴ (((A (b (Fin.last j)))ᴴ).map (starRingEnd ℂ)) := by
  rw [criticalAssignedColumn,criticalColumnTensor_adjoint]
  have hW (i : Fin j) :
      ((criticalLocalSlice q (b i.succ) (b i.castSucc)).map Complex.ofRealHom)ᴴ =
        (criticalLocalSlice q (b i.succ) (b i.castSucc)).map Complex.ofRealHom := by
    ext x y
    simp only [Matrix.conjTranspose_apply,Matrix.map_apply,Complex.ofRealHom_eq_coe]
    rw [Complex.star_def,Complex.conj_ofReal]
    exact congrArg Complex.ofReal (congrFun (congrFun (criticalLocalSlice_transpose q (b i.succ) (b i.castSucc)) x) y)
  simp_rw [hW]
  rfl

/-- For one fixed stack of row words, multiply the physical row
transfers and the two amplitudes by tracing a single tensorized row
of assigned columns. Odd indices use the full column adjoint. -/
theorem criticalAssigned_trace_factor {D : ℕ} (q : ℝ) (hq : q^2 ≤ 1)
    (A : Bool → Matrix (Fin D) (Fin D) ℂ) (j k : ℕ) (b : Fin (j+1) → Bits (2*(k+1))) :
    Matrix.trace (scanMatrixProduct (2*(k+1)) (fun x =>
      if x.val%2=0 then criticalAssignedColumn q A j (fun i => b i x)
      else (criticalAssignedColumn q A j (fun i => b i x))ᴴ)) =
      (∏ i : Fin j, (criticalPeriodicTransfer (2*(k+1)) q (b i.succ) (b i.castSucc) : ℂ)) *
        criticalAlternatingTrial A (k+1) (b 0) *
          star (criticalAlternatingTrial A (k+1) (b (Fin.last j))) := by
  let L := 2*(k+1)
  let W (x : Fin L) (i : Fin j) :=
    (criticalLocalSlice q (b i.succ x) (b i.castSucc x)).map Complex.ofRealHom
  let P (a : Bits L) (x : Fin L) := if x.val%2=0 then A (a x) else (A (a x))ᴴ
  have he (x : Fin L) :
      (if x.val%2=0 then criticalAssignedColumn q A j (fun i => b i x)
        else (criticalAssignedColumn q A j (fun i => b i x))ᴴ) =
      criticalColumnTensor (W x) (P (b 0) x) ((P (b (Fin.last j)) x).map (starRingEnd ℂ)) := by
    by_cases hx : x.val%2=0
    · simp only [hx,if_pos,criticalAssignedColumn,W,P]
    · simp [hx,criticalAssignedColumn_adjoint,W,P]
  simp_rw [he]
  rw [criticalColumnTensor_scan,criticalColumnTensor_trace]
  unfold criticalAlternatingTrial
  rw [← criticalColumn_scanMap,criticalColumn_traceMap]
  congr 2
  apply Finset.prod_congr rfl
  intro i _
  unfold W
  rw [← criticalColumn_scanMap,criticalColumn_traceMap]
  exact congrArg Complex.ofReal (criticalPeriodicTransfer_apply_eq_localTrace (2*k+1) q hq _ _).symm

end CornerActualScan
end IsingInAField
