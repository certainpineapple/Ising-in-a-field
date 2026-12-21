import IsingInAField.CriticalEqualArcCoreSpectrum
import IsingInAField.CriticalPrefixCoreEntries

open Matrix

namespace IsingInAField
namespace CornerActualScan

private theorem criticalEqualArcCoreOrder_right {m n k : ℕ} (h : 2*k ≤ n)
    (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) (i : Fin k × Fin m) :
    criticalEqualArcCoreOrder h p q (.inl (.inl i)) =
      (i.2, q (criticalEndpointOrder h (.inl (.inl i.1)))) := rfl

private theorem criticalEqualArcCoreOrder_left {m n k : ℕ} (h : 2*k ≤ n)
    (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) (i : Fin k × Fin m) :
    criticalEqualArcCoreOrder h p q (.inl (.inr i)) =
      (p i.2, q (criticalEndpointOrder h (.inl (.inr i.1)))) := rfl

private theorem criticalEqualArcCoreOrder_middle {m n k : ℕ} (h : 2*k ≤ n)
    (p : Equiv.Perm (Fin m)) (q : Equiv.Perm (Fin n)) (i : Fin (n-2*k) × Fin m) :
    criticalEqualArcCoreOrder h p q (.inr i) =
      (i.2, q (criticalEndpointOrder h (.inr i.1))) := rfl

theorem criticalEqualArcHilbertCore_entry {m n k : ℕ} (h : 2*k ≤ n)
    (a b : Fin m) (i j : Fin n) :
    criticalEqualArcHilbertCore m n k h (a,i) (b,j) =
      (if a=b then criticalInterfaceCore (show k ≤ n by omega) (show k ≤ n by omega) i.rev j else 0) +
      (if (finRotate m).symm a=b then
        criticalEqualArcCoreSign a *
          criticalInterfaceCore (show k ≤ n by omega) (show k ≤ n by omega) i j.rev else 0) := by
  let R := criticalEqualArcCoreOrder h (Equiv.refl (Fin m)) Fin.revPerm
  let C := criticalEqualArcCoreOrder h (finRotate m).symm (Equiv.refl (Fin n))
  have hp (x : Fin m) : (Equiv.refl (Fin m)) x = x := rfl
  have hq (x : Fin n) : Fin.revPerm x = x.rev := rfl
  have he (x y : Fin m × Fin n) :
      criticalEqualArcHilbertCore m n k h x y =
        (if x.1=y.1 then criticalInterfaceCore (show k ≤ n by omega) (show k ≤ n by omega) x.2.rev y.2 else 0) +
        (if (finRotate m).symm x.1=y.1 then criticalEqualArcCoreSign x.1 *
          criticalInterfaceCore (show k ≤ n by omega) (show k ≤ n by omega) x.2 y.2.rev else 0) := by
    obtain ⟨x,rfl⟩ := R.surjective x
    obtain ⟨y,rfl⟩ := C.surjective y
    let B := Matrix.fromBlocks
      (Matrix.fromBlocks (Matrix.blockDiagonal (fun _ : Fin m => criticalHilbertCorner k)) 0 0
        (Matrix.blockDiagonal (fun a : Fin m => criticalEqualArcCoreSign a • criticalHilbertCorner k)))
      0 0 (0 : Matrix (Fin (n-2*k) × Fin m) (Fin (n-2*k) × Fin m) ℝ)
    have hB : criticalEqualArcHilbertCore m n k h (R x) (C y) = B x y := by
      change B.submatrix R.symm C.symm (R x) (C y)=_
      rw [Matrix.submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    rw [hB]
    rcases x with (x|x)|x <;> rcases y with (y|y)|y <;>
      simp only [B,R,C,criticalEqualArcCoreOrder_right,criticalEqualArcCoreOrder_left,
        criticalEqualArcCoreOrder_middle,hp,hq,Equiv.refl_apply,
        Matrix.fromBlocks_apply₁₁,Matrix.fromBlocks_apply₁₂,Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂,Matrix.zero_apply,criticalInterfaceCore_entry,
        Fin.rev_rev,criticalEndpointOrder_left,criticalEndpointOrder_right,
        criticalEndpointOrder_center,criticalEndpointOrder_left_rev,
        criticalEndpointOrder_right_rev,criticalEndpointOrder_center_rev,
        Matrix.blockDiagonal_apply,Matrix.smul_apply,smul_eq_mul]
    all_goals
      have hx := x.1.isLt
      have hy := y.1.isLt
      split_ifs
    all_goals try omega
    all_goals try simp_all [criticalInterfaceHilbert,criticalHilbertCorner,
      criticalEndpointOrder_left,criticalEndpointOrder_right_rev,criticalEndpointOrder_right]
    all_goals
      have hx := x.1.isLt
      have hy := y.1.isLt
      have h₀ : n-(n-(x.1.val+1)+1)=x.1.val := by omega
      have h₁ : n-(n-(y.1.val+1)+1)=y.1.val := by omega
      simp [h₀,h₁]
  exact he (a,i) (b,j)

end CornerActualScan
end IsingInAField
