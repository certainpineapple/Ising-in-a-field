import IsingInAField.CriticalPhaseKernel
import Mathlib.Logic.Equiv.Fin.Rotate

open Matrix Complex

namespace IsingInAField
namespace CornerActualScan

/-- Add a cyclic offset to a site. -/
def criticalCutCyclicShift {L : ℕ} (k : Fin L) : Equiv.Perm (Fin L) :=
  letI : NeZero L := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt k.isLt)⟩
  Equiv.addRight k

/-- The antiperiodic gauge sign records whether a site crosses the seam. -/
def criticalCutCyclicSign {L : ℕ} (k i : Fin L) : ℝ :=
  if i.val+k.val < L then 1 else -1

theorem criticalCutCyclicSign_sq {L : ℕ} (k i : Fin L) :
    (criticalCutCyclicSign k i)^2=1 := by
  unfold criticalCutCyclicSign
  split <;> norm_num

private theorem criticalCutCyclicRoot {L : ℕ} (k i j : Fin L) :
    (criticalMomentumRoot true j)^((criticalCutCyclicShift k i).val) =
      (criticalCutCyclicSign k i : ℂ)*(criticalMomentumRoot true j)^i.val*
        (criticalMomentumRoot true j)^k.val := by
  letI : NeZero L := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt k.isLt)⟩
  let z := criticalMomentumRoot true j
  have hzL : z^L = -1 := by simpa [z,criticalMomentumParity] using criticalMomentumRoot_pow true j
  change z^((i+k).val) = _
  rw [Fin.val_add]
  unfold criticalCutCyclicSign
  split_ifs with h
  · rw [Nat.mod_eq_of_lt h,pow_add]
    simp [z]
  · have hk := k.isLt
    have hi := i.isLt
    have hmod : (i.val+k.val)%L = i.val+k.val-L := by
      calc
        _ = (i.val+k.val-L+L)%L := congrArg (fun n : ℕ => n%L)
          (show i.val+k.val = i.val+k.val-L+L by omega)
        _ = _ := by rw [Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    rw [hmod,Complex.ofReal_neg,Complex.ofReal_one]
    have he : z^(i.val+k.val-L)*z^L = z^i.val*z^k.val := by
      rw [← pow_add,← pow_add,show i.val+k.val-L+L=i.val+k.val by omega]
    rw [hzL] at he
    unfold z at *
    linear_combination -he

private theorem criticalPhaseMatrix_root_entries {L : ℕ} (i j : Fin L) :
    (criticalPhaseMatrix L true i j : ℂ) =
      (L : ℂ)⁻¹ * ∑ a : Fin L, (criticalMomentumRoot true a)^i.val *
        criticalGridMultiplier true a * star ((criticalMomentumRoot true a)^j.val) := by
  have h := congrFun (congrFun (criticalPhaseMatrix_cast L true) i) j
  change (criticalPhaseMatrix L true i j : ℂ) =
    criticalMomentumOperator true (criticalGridMultiplier true) i j at h
  rw [h]
  unfold criticalMomentumOperator criticalMomentumInverse
  rw [Matrix.mul_smul]
  simp only [Matrix.smul_apply,smul_eq_mul]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,criticalMomentumMatrix,Matrix.conjTranspose_apply,Matrix.of_apply]

/-- Simultaneously rotating the sites conjugates the real phase matrix
by the two antiperiodic cut signs; both wrap signs are kept explicitly. -/
theorem criticalPhaseMatrix_cyclic_shift {L : ℕ} (k i j : Fin L) :
    criticalPhaseMatrix L true (criticalCutCyclicShift k i) (criticalCutCyclicShift k j) =
      criticalCutCyclicSign k i * criticalPhaseMatrix L true i j * criticalCutCyclicSign k j := by
  apply Complex.ofReal_injective
  push_cast
  rw [criticalPhaseMatrix_root_entries,criticalPhaseMatrix_root_entries]
  let a := (criticalCutCyclicSign k i : ℂ)
  let b := (criticalCutCyclicSign k j : ℂ)
  change _ = a * _ * b
  calc
    _ = (L : ℂ)⁻¹ * ∑ l : Fin L, a *
        ((criticalMomentumRoot true l)^i.val * criticalGridMultiplier true l *
          star ((criticalMomentumRoot true l)^j.val)) * b := by
      congr 1
      apply Finset.sum_congr rfl
      intro l _
      rw [criticalCutCyclicRoot k i l,criticalCutCyclicRoot k j l]
      simp only [StarMul.star_mul]
      have hB : star b=b := by unfold b; simp
      rw [hB]
      let z := criticalMomentumRoot true l
      have hz : z * star z = 1 := by
        rw [show star z = z⁻¹ by exact criticalMomentumRoot_conj true l]
        exact mul_inv_cancel₀ (criticalMomentumRoot_ne_zero true l)
      have hk : z^k.val * star (z^k.val) = 1 := by rw [star_pow,←mul_pow,hz,one_pow]
      change (a*z^i.val*z^k.val)*criticalGridMultiplier true l *
        (star (z^k.val)*(star (z^j.val)*b)) =
        a*(z^i.val*criticalGridMultiplier true l*star (z^j.val))*b
      calc
        _ = (a*(z^i.val*criticalGridMultiplier true l*star (z^j.val))*b)*
          (z^k.val*star (z^k.val)) := by ring
        _ = _ := by rw [hk,mul_one]
    _ = _ := by
      rw [← Finset.sum_mul,← Finset.mul_sum]
      ring

end CornerActualScan
end IsingInAField
