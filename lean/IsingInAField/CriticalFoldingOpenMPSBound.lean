import IsingInAField.CriticalFoldingPeriodicContraction
import IsingInAField.CriticalTrialOptimizer

open Matrix
open scoped BigOperators Matrix.L2OpNorm ComplexOrder
namespace IsingInAField
namespace CornerActualScan

private theorem criticalFolding_middle_norm_bound {B : Type*} [Fintype B] [DecidableEq B]
    [Nonempty B] (k : ℕ) (A : Fin k→Matrix B B ℂ) {F : ℝ} (hF : 0≤F)
    (hA : ∀ i, ‖A i‖≤F) : ‖scanMatrixProduct k A‖≤F^k := by
  induction k with
  | zero => simp [scanMatrixProduct]
  | succ k ih =>
    rw [scanMatrixProduct,pow_succ']
    exact (Matrix.l2_opNorm_mul _ _).trans
      (mul_le_mul (hA 0) (ih _ (fun i => hA i.succ)) (norm_nonneg _) hF)

/-- The folded periodic bound for an open-MPS witness with balanced end
frames and bounded middle transfers. Distinct bond dimensions can be
represented by exact zero padding before applying this result. -/
theorem criticalFolding_openMPS_witness_bound {D m k : ℕ} [NeZero D]
    (hm : 0<m) (hD : 0<D)
    (left right : Fin m → Bool → Matrix (Fin D) (Fin D) ℂ)
    (middle : Fin k → Bool → Matrix (Fin D) (Fin D) ℂ)
    (hL : let U : Matrix (Bits m) (Fin D) ℂ := Matrix.of fun a j =>
      scanMatrixProduct m (fun i => left i (a i)) 0 j
      (∑ i, ∑ j, Complex.normSq ((Uᴴ*U) i j))=1)
    (hR : let U : Matrix (Bits m) (Fin D) ℂ := Matrix.of fun a j =>
      scanMatrixProduct m (fun i => right i (a i.rev)) j 0
      (∑ i, ∑ j, Complex.normSq ((Uᴴ*U) i j))=1)
    (hM : ∀ i, ‖criticalFoldingB (Real.exp (-2*criticalSquareCoupling)) (middle i)‖ ≤
      criticalTrialFD D (Real.exp (-2*criticalSquareCoupling))) :
    let A := Fin.append (Fin.append left middle) right
    let φ := criticalFoldingOpenAmplitude A
    (dotProduct (star φ) ((criticalComplexPhysicalTransfer (m+k+m)).mulVec φ)).re ≤
      criticalTrialFD D (Real.exp (-2*criticalSquareCoupling))^k *
        criticalPeriodicTopEigenvalue (m+m) criticalSquareCoupling criticalSquareCoupling_pos := by
  classical
  let q := Real.exp (-2*criticalSquareCoupling)
  let F := criticalTrialFD D q
  let L := m+k+m
  let A := Fin.append (Fin.append left middle) right
  let φ := criticalFoldingOpenAmplitude A
  let CL := scanMatrixProduct m (fun i => criticalFoldingB q (left i))
  let CM := scanMatrixProduct k (fun i => criticalFoldingB q (middle i))
  let CR := scanMatrixProduct m (fun i => criticalFoldingB q (right i))
  let U : Matrix Bool (Bool×(Fin D×Fin D)) ℂ := Matrix.of fun h x => CL (h,(0,0)) x
  let V : Matrix (Bool×(Fin D×Fin D)) Bool ℂ := Matrix.of fun x h => CR x (h,(0,0))
  let lam := criticalPeriodicTopEigenvalue (m+m) criticalSquareCoupling criticalSquareCoupling_pos
  have hq0 : 0<q := Real.exp_pos _
  have hq1 : q<1 := Real.exp_lt_one_iff.mpr (by linarith [criticalSquareCoupling_pos])
  have hq2 : q^2≤1 := by nlinarith [mul_pos hq0 (sub_pos.mpr hq1)]
  have hsplit : scanMatrixProduct L (fun i => criticalFoldingB q (A i)) = CL*CM*CR := by
    have ha {a b : ℕ} (X : Fin a → Bool → Matrix (Fin D) (Fin D) ℂ)
        (Y : Fin b → Bool → Matrix (Fin D) (Fin D) ℂ) :
        (fun i => criticalFoldingB q (Fin.append X Y i)) =
          Fin.append (fun i => criticalFoldingB q (X i)) (fun i => criticalFoldingB q (Y i)) := by
      funext i
      exact Fin.addCases (motive := fun i =>
        criticalFoldingB q (Fin.append X Y i) =
          Fin.append (fun i => criticalFoldingB q (X i)) (fun i => criticalFoldingB q (Y i)) i)
        (fun j => by simp) (fun j => by simp) i
    simp only [L,A,ha,criticalFolding_scan_append,CL,CM,CR]
  have htr : Matrix.trace (U*CM*V) =
      dotProduct (star φ) ((criticalComplexPhysicalTransfer L).mulVec φ) := by
    have he : Matrix.trace (U*CM*V) =
        ∑ h : Bool, (CL*CM*CR) (h,(0,0)) (h,(0,0)) := by
      simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,U,V,Matrix.of_apply]
    rw [he,← hsplit]
    exact criticalFolding_open_expectation (show 0<L by dsimp [L]; omega) q hq2 A
  let UL : Matrix (Bits m) (Fin D) ℂ := Matrix.of fun a j =>
      scanMatrixProduct m (fun i => left i (a i)) 0 j
  let UR : Matrix (Bits m) (Fin D) ℂ := Matrix.of fun a j =>
      scanMatrixProduct m (fun i => right i (a i.rev)) j 0
  have hu : criticalFoldingFrobSq U ≤ lam := by
    change (∑ h : Bool, ∑ x : Bool×(Fin D×Fin D),
      Complex.normSq (scanMatrixProduct m (fun i => criticalFoldingB q (left i)) (h,(0,0)) x)) ≤ lam
    simp_rw [Fintype.sum_prod_type (fun x : Bool×(Fin D×Fin D) =>
      Complex.normSq (scanMatrixProduct m (fun i => criticalFoldingB q (left i)) (_, (0,0)) x))]
    simp_rw [criticalFolding_left_endpoint_eq]
    let Y : Matrix (Bool×Bool) (Fin D×Fin D) ℂ :=
      criticalFoldingEndFeature q*criticalFoldingEndPair UL
    have hh := criticalFolding_end_rayleigh hm UL hL
    change (∑ h, ∑ j, Complex.normSq (Y h j)) ≤ lam at hh
    rw [Fintype.sum_prod_type (fun h : Bool×Bool =>
      ∑ j : Fin D×Fin D, Complex.normSq (Y h j))] at hh
    exact hh
  have hv : criticalFoldingFrobSq V ≤ lam := by
    unfold criticalFoldingFrobSq
    rw [Finset.sum_comm]
    change (∑ h : Bool, ∑ x : Bool×(Fin D×Fin D),
      Complex.normSq (scanMatrixProduct m (fun i => criticalFoldingB q (right i)) x (h,(0,0)))) ≤ lam
    simp_rw [Fintype.sum_prod_type (fun x : Bool×(Fin D×Fin D) =>
      Complex.normSq (scanMatrixProduct m (fun i => criticalFoldingB q (right i)) x (_, (0,0))))]
    simp_rw [criticalFolding_right_endpoint_eq]
    let Y : Matrix (Bool×Bool) (Fin D×Fin D) ℂ :=
      criticalFoldingEndFeature q*criticalFoldingEndPair UR
    have hh := criticalFolding_end_rayleigh hm UR hR
    change (∑ h, ∑ j, Complex.normSq (Y h j)) ≤ lam at hh
    rw [Fintype.sum_prod_type (fun h : Bool×Bool =>
      ∑ j : Fin D×Fin D, Complex.normSq (Y h j))] at hh
    exact hh
  have hu0 : 0≤criticalFoldingFrobSq U :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hv0 : 0≤criticalFoldingFrobSq V :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hlam : 0≤lam := hu0.trans hu
  have hnorm := criticalFolding_trace_normSq_le U CM V
  have hprod : ‖CM‖≤F^k := criticalFolding_middle_norm_bound k _ (criticalTrialFD_pos q).le hM
  have hsq : ‖Matrix.trace (U*CM*V)‖^2 ≤ (‖CM‖*lam)^2 := by
    rw [← Complex.normSq_eq_norm_sq]
    refine hnorm.trans ((mul_le_mul hu (mul_le_mul_of_nonneg_left hv (sq_nonneg _))
      (mul_nonneg (sq_nonneg _) hv0) hlam).trans_eq ?_)
    ring
  calc
    _ = (Matrix.trace (U*CM*V)).re := by rw [htr]
    _ ≤ ‖Matrix.trace (U*CM*V)‖ := Complex.re_le_norm _
    _ ≤ ‖CM‖*lam := le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) hlam)
    _ ≤ _ := mul_le_mul_of_nonneg_right hprod hlam

end CornerActualScan
end IsingInAField
