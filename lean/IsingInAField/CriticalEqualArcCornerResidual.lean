import IsingInAField.CriticalEqualArcCoreEntries
import IsingInAField.CriticalEqualArcRegularRestriction
import IsingInAField.CriticalEqualArcShiftedPole

open Matrix Complex

namespace IsingInAField
namespace CornerActualScan

theorem criticalEqualArcOffset_backward_zero_iff {m : ℕ} (a b : Fin m) :
    criticalEqualArcOffset a b + 1 = 2*m ↔ (finRotate m).symm a=b := by
  rw [(criticalEqualArcPole_zero_shifts a b).2, Equiv.symm_apply_eq]
  cases m with
  | zero => exact Fin.elim0 a
  | succ m =>
    rw [Fin.ext_iff, coe_finRotate]
    by_cases hb : b=Fin.last m
    · simp only [if_pos hb]
      have he : b.val=m := congrArg Fin.val hb
      omega
    · simp only [if_neg hb]
      have he := Fin.val_lt_last hb
      omega

/-- The zero shift removes exactly the length-floor(n/2) corner;
nonzero shifts retain their entire pole block. -/
noncomputable def criticalEqualArcCornerResidual (s n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  if s=0 then criticalInterfaceRowResidual n n +
    criticalInterfaceColResidual (show n/2 ≤ n by omega)
  else criticalEqualArcShiftedPole s n

theorem criticalEqualArcCornerResidual_entry (s : ℕ) {n : ℕ} (i j : Fin n) :
    criticalEqualArcCornerResidual s n i j =
      1/(Real.pi*((s : ℝ)+i.val+j.val+1)) -
        (if s=0 then
          criticalInterfaceCore (show n/2 ≤ n by omega) (show n/2 ≤ n by omega) i j
        else 0) := by
  by_cases hs : s=0
  · subst s
    have h := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ => A i j)
      (criticalInterface_split (show n/2 ≤ n by omega))
    simp only [Matrix.add_apply] at h
    simp only [criticalEqualArcCornerResidual, if_pos (show (0 : ℕ) = 0 from rfl), if_true, Matrix.add_apply,
      Nat.cast_zero, zero_add]
    rw [show 1/(Real.pi*((i.val : ℝ)+j.val+1)) = criticalInterfaceHilbert n n i j by rfl, h]
    ring
  · simp [criticalEqualArcCornerResidual,criticalEqualArcShiftedPole,hs]

/-- Subtract both embedded corners after imposing the correct seam
sign. The two subtractions are independent, including when m=1. -/
theorem criticalEqualArcCross_sub_core_entry {m n : ℕ} (a b : Fin m) (i j : Fin n) :
    let e := criticalEqualArcOffset a b
    let ε : ℝ := if a.val ≤ b.val then 1 else -1
    (criticalEqualArcCross m n - criticalEqualArcHilbertCore m n (n/2)
      (show 2*(n/2) ≤ n by omega)) (a,i) (b,j) =
        ε * (criticalEqualArcCornerResidual ((e-1)*n) n i.rev j +
          criticalEqualArcCornerResidual ((2*m-e-1)*n) n i j.rev) +
          criticalEqualArcRegularBlock n a b i j := by
  let e := criticalEqualArcOffset a b
  let ε : ℝ := if a.val ≤ b.val then 1 else -1
  have he := criticalEqualArcOffset_bounds a b
  change 1 ≤ e ∧ e < 2*m at he
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  have hF : (e-1)*n=0 ↔ a=b := by
    rw [Nat.mul_eq_zero, or_iff_left hn.ne', show e-1=0 ↔ e=1 by omega]
    exact (criticalEqualArcPole_zero_shifts a b).1
  have hB : (2*m-e-1)*n=0 ↔ (finRotate m).symm a=b := by
    rw [Nat.mul_eq_zero, or_iff_left hn.ne', show 2*m-e-1=0 ↔ e+1=2*m by omega]
    exact criticalEqualArcOffset_backward_zero_iff a b
  have hsF : (((e-1)*n : ℕ) : ℝ) = ((e : ℝ)-1)*n := by
    rw [Nat.cast_mul,Nat.cast_sub he.1,Nat.cast_one]
  have hsB : (((2*m-e-1)*n : ℕ) : ℝ) = (2*(m : ℝ)-(e : ℝ)-1)*n := by
    push_cast [Nat.cast_sub (show 1 ≤ 2*m-e by omega), Nat.cast_sub he.2.le]
    rfl
  have hsplit := congrArg Complex.re (criticalEqualArcCross_pole_split a b i j)
  simp only [Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
    zero_mul, sub_zero,Complex.sub_re] at hsplit
  change (criticalEqualArcCross m n (a,i) (b,j)) = ε * _ at hsplit
  change (criticalEqualArcCross m n - _) (a,i) (b,j) =
      ε * (_ + _) + _
  rw [Matrix.sub_apply,criticalEqualArcHilbertCore_entry,hsplit,
    criticalEqualArcCornerResidual_entry,criticalEqualArcCornerResidual_entry]
  dsimp only [e] at hF hB hsF hsB
  simp only [hF,hB,hsF,hsB]
  simp only [criticalEqualArcRegularBlock,Matrix.of_apply]
  change _ = ε * (_ + _) + ε * (_ - _)
  let K := criticalInterfaceCore (show n/2 ≤ n by omega) (show n/2 ≤ n by omega)
  have hsignF : (if a=b then K i.rev j else 0) = ε * (if a=b then K i.rev j else 0) := by
    split_ifs with h
    · have hε : ε=1 := if_pos (by rw [h])
      rw [hε,one_mul]
    · rw [mul_zero]
  have hsignB : (if (finRotate m).symm a=b then criticalEqualArcCoreSign a * K i j.rev else 0) =
      ε * (if (finRotate m).symm a=b then K i j.rev else 0) := by
    split_ifs with h
    · have heq : criticalEqualArcCoreSign a=ε := by
        unfold criticalEqualArcCoreSign ε
        rw [h]
      rw [heq]
    · rw [mul_zero]
  nth_rewrite 1 [hsignF]
  rw [hsignB]
  dsimp only [K]
  ring

end CornerActualScan
end IsingInAField
