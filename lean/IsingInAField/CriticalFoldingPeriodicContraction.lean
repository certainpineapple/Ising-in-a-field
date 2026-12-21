import IsingInAField.CriticalFoldingWordExpansion
import IsingInAField.CriticalFoldingEndRayleigh
import IsingInAField.CriticalFoldingTraceBound

open Matrix
open scoped BigOperators Matrix.L2OpNorm
namespace IsingInAField
namespace CornerActualScan

/-- A positive-dimensional constant padded bond space, with fixed
scalar exterior index. -/
noncomputable def criticalFoldingOpenAmplitude {D n : ℕ} [NeZero D]
    (A : Fin n → Bool → Matrix (Fin D) (Fin D) ℂ) (a : Bits n) : ℂ :=
  scanMatrixProduct n (fun i => A i (a i)) 0 0

theorem criticalFolding_scan_append {I : Type*} [Fintype I] [DecidableEq I]
    {m n : ℕ} (A : Fin m → Matrix I I ℂ) (B : Fin n → Matrix I I ℂ) :
    scanMatrixProduct (m+n) (Fin.append A B) = scanMatrixProduct m A * scanMatrixProduct n B := by
  rw [criticalMPS_scan_eq_list_prod,criticalMPS_scan_eq_list_prod,criticalMPS_scan_eq_list_prod,
    List.ofFn_fin_append,List.prod_append]

/-- The periodic expectation is the horizontal seam trace with both
exterior doubled auxiliary indices fixed to zero. -/
theorem criticalFolding_open_expectation {D n : ℕ} [NeZero D] (hn : 0<n)
    (q : ℝ) (hq : q^2≤1) (A : Fin n → Bool → Matrix (Fin D) (Fin D) ℂ) :
    let φ := criticalFoldingOpenAmplitude A
    (∑ h : Bool, scanMatrixProduct n (fun i => criticalFoldingB q (A i)) (h,(0,0)) (h,(0,0))) =
      dotProduct (star φ) (((criticalPeriodicTransfer n q).map Complex.ofReal).mulVec φ) := by
  dsimp only
  simp_rw [criticalFolding_word_expansion]
  rw [Finset.sum_comm]
  conv_lhs =>
    enter [2,a]
    rw [Finset.sum_comm]
  have htrace (a b : Bits n) : (∑ h : Bool, (criticalFoldingWordSlice q a b h h : ℂ)) =
      (criticalPeriodicTransfer n q a b : ℂ) := by
    rw [← Complex.ofReal_sum]
    apply congrArg Complex.ofReal
    cases n with
    | zero => omega
    | succ k => exact (criticalPeriodicTransfer_apply_eq_localTrace k q hq a b).symm
  let φ := criticalFoldingOpenAmplitude A
  change (∑ a : Bits n, ∑ b : Bits n, ∑ h : Bool,
    (criticalFoldingWordSlice q a b h h : ℂ)*φ a*star (φ b)) = _
  simp_rw [← Finset.sum_mul,htrace]
  change (∑ a : Bits n, ∑ b : Bits n, (criticalPeriodicTransfer n q a b : ℂ)*φ a*star (φ b)) =
    ∑ a : Bits n, star (φ a)*(∑ b : Bits n, (criticalPeriodicTransfer n q a b : ℂ)*φ b)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have hT : criticalPeriodicTransfer n q a b = criticalPeriodicTransfer n q b a := by
    have hword (i : Fin n) : criticalLocalSlice q (a i) (b i) =
        criticalLocalSlice q (b i) (a i) := by
      unfold criticalLocalSlice
      apply Finset.sum_congr rfl
      intro s _
      rw [mul_comm (criticalLocalColumn q s (a i))]
    have hh : (criticalPeriodicTransfer n q a b : ℂ) =
        (criticalPeriodicTransfer n q b a : ℂ) := by
      rw [← htrace a b,← htrace b a]
      simp only [criticalFoldingWordSlice,hword]
    exact Complex.ofReal_injective hh
  rw [hT]
  ring

/-- Left outer block expressed as an endpoint contraction F*P. -/
theorem criticalFolding_left_endpoint_eq {D m : ℕ} [NeZero D]
    (q : ℝ) (A : Fin m → Bool → Matrix (Fin D) (Fin D) ℂ) :
    let U : Matrix (Bits m) (Fin D) ℂ := Matrix.of fun a j =>
      scanMatrixProduct m (fun i => A i (a i)) 0 j
    ∀ h i : Bool, ∀ x : Fin D×Fin D,
      scanMatrixProduct m (fun i => criticalFoldingB q (A i)) (h,(0,0)) (i,x) =
        ((criticalFoldingEndFeature (m:=m) q * criticalFoldingEndPair U) : Matrix (Bool×Bool) (Fin D×Fin D) ℂ) (h,i) x := by
  dsimp only
  intro h i x
  rw [criticalFolding_word_expansion,Matrix.mul_apply]
  let W : Matrix (Bits m) (Fin D) ℂ := Matrix.of fun a j => scanMatrixProduct m (fun i => A i (a i)) 0 j
  change _ = ∑ p : Bits m×Bits m,
    criticalFoldingEndFeature q (h,i) p * criticalFoldingEndPair W p x
  rw [Fintype.sum_prod_type (fun p : Bits m×Bits m =>
    criticalFoldingEndFeature q (h,i) p * criticalFoldingEndPair W p x)]
  dsimp only [W]
  simp only [criticalFoldingEndFeature,criticalFoldingEndPair,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- Reflected right block: swapping only the two horizontal legs and
reversing the physical word puts it in the exact same endpoint form. -/
theorem criticalFolding_right_endpoint_eq {D m : ℕ} [NeZero D]
    (q : ℝ) (A : Fin m → Bool → Matrix (Fin D) (Fin D) ℂ) :
    let U : Matrix (Bits m) (Fin D) ℂ := Matrix.of fun a j =>
      scanMatrixProduct m (fun i => A i (a i.rev)) j 0
    ∀ h i : Bool, ∀ x : Fin D×Fin D,
      scanMatrixProduct m (fun i => criticalFoldingB q (A i)) (i,x) (h,(0,0)) =
        ((criticalFoldingEndFeature (m:=m) q * criticalFoldingEndPair U) : Matrix (Bool×Bool) (Fin D×Fin D) ℂ) (h,i) x := by
  classical
  dsimp only
  intro h i x
  rw [criticalFolding_word_expansion,Matrix.mul_apply]
  let W : Matrix (Bits m) (Fin D) ℂ := Matrix.of fun a j => scanMatrixProduct m (fun i => A i (a i.rev)) j 0
  change _ = ∑ p : Bits m×Bits m,
    criticalFoldingEndFeature q (h,i) p * criticalFoldingEndPair W p x
  rw [Fintype.sum_prod_type (fun p : Bits m×Bits m =>
    criticalFoldingEndFeature q (h,i) p * criticalFoldingEndPair W p x)]
  dsimp only [W]
  let rev : Equiv.Perm (Bits m) :=
    { toFun := fun a i => a i.rev, invFun := fun a i => a i.rev,
      left_inv := by intro a; funext i; simp, right_inv := by intro a; funext i; simp }
  rw [← Equiv.sum_comp rev]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Equiv.sum_comp rev]
  apply Finset.sum_congr rfl
  intro b _
  have hr (a : Bits m) : rev a = fun i => a i.rev := rfl
  simp only [hr,criticalFolding_word_reflect,Matrix.transpose_apply,
    criticalFoldingEndFeature,criticalFoldingEndPair,Matrix.of_apply]
  ring

end CornerActualScan
end IsingInAField
