import IsingInAField.CriticalFoldingFrameIndex

open Matrix
open scoped BigOperators Matrix.L2OpNorm
namespace IsingInAField
namespace CornerActualScan

/-- Unit-modulus endpoint scalar leaves the physical quadratic form invariant. -/
theorem criticalFolding_quadratic_phase {I : Type*} [Fintype I]
    (T : Matrix I I ℂ) (φ : I→ℂ) (s : ℂ) (hs : star s*s=1) :
    dotProduct (star (s • φ)) (T.mulVec (s • φ)) =
      dotProduct (star φ) (T.mulVec φ) := by
  rw [Matrix.mulVec_smul]
  have h : star (s • φ) = star s • star φ := by
    funext i
    exact (StarMul.star_mul _ _).trans (mul_comm _ _)
  rw [h,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,hs,one_mul]

/-- Closing the open-product representation at its exterior phases
and applying the contraction to the two true half-chain Gram masses. -/
theorem criticalFolding_balanced_frames_fold {D m k : ℕ}
    [NeZero D] (hm : 0<m) (hD : 0<D)
    (left right : Fin m → Bool → Matrix (Fin D) (Fin D) ℂ)
    (middle : Fin k → Bool → Matrix (Fin D) (Fin D) ℂ)
    (U : ∀ i, i≤m+k+m→Matrix (Bits i) (Fin D) ℂ)
    (V : ∀ n, n≤m+k+m→Matrix (Fin D) (Bits n) ℂ)
    (φ : Bits (m+k+m)→ℂ) (s t : ℂ)
    (hs : star s*s=1) (ht : star t*t=1)
    (hU : ∀ i (hi : i≤m+k+m), U i hi=s •
      criticalFoldingPrefixAmplitudes (Fin.append (Fin.append left middle) right) i hi)
    (hV : ∀ n (hn : n≤m+k+m), V n hn=t •
      criticalFoldingSuffixAmplitudes (Fin.append (Fin.append left middle) right) n hn)
    (hLm : ∑ i,∑ j, Complex.normSq (((U m (by omega))ᴴ*U m (by omega)) i j)=1)
    (hRm : ∑ i,∑ j, Complex.normSq (((V m (by omega))*(V m (by omega))ᴴ) i j)=1)
    (hR0 : ∀ j a, V 0 (by omega) j a=if j=0 then t else 0)
    (hf : ∀ a b, φ a = (U (m+k+m) le_rfl * V 0 (by omega)) a b)
    (hM : ∀ i, ‖criticalFoldingB (Real.exp (-2*criticalSquareCoupling)) (middle i)‖ ≤
      criticalTrialFD D (Real.exp (-2*criticalSquareCoupling))) :
    (dotProduct (star φ) ((criticalComplexPhysicalTransfer (m+k+m)).mulVec φ)).re ≤
      criticalTrialFD D (Real.exp (-2*criticalSquareCoupling))^k *
        criticalPeriodicTopEigenvalue (m+m) criticalSquareCoupling criticalSquareCoupling_pos := by
  classical
  let A := Fin.append (Fin.append left middle) right
  have hphase : φ=(s*t) • criticalFoldingOpenAmplitude A := by
    funext a
    rw [hf a (fun i => Fin.elim0 i),Matrix.mul_apply]
    simp only [hR0,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    rw [hU]
    change (s * criticalFoldingOpenAmplitude A a) * t = (s*t) * criticalFoldingOpenAmplitude A a
    ring
  have hst : star (s*t)*(s*t)=1 := by
    rw [StarMul.star_mul]
    calc
      _ = (star s*s)*(star t*t) := by ring
      _ = 1 := by rw [hs,ht,mul_one]
  rw [hphase,criticalFolding_quadratic_phase _ _ _ hst]
  apply criticalFolding_openMPS_witness_bound hm hD left right middle _ _ hM
  · dsimp only
    rw [hU,criticalFolding_phase_leftGram _ _ hs] at hLm
    have he : criticalFoldingPrefixAmplitudes A m (by omega) =
        (Matrix.of fun (a : Bits m) (j : Fin D) =>
          scanMatrixProduct m (fun i => left i (a i)) 0 j) := by
      ext a j
      change scanMatrixProduct m (fun i => A (Fin.castLE _ i) (a i)) 0 j = _
      congr 1
      funext i
      have hi : (Fin.castLE (show m ≤ m+k+m by omega) i) =
          Fin.castAdd m (Fin.castAdd k i) := rfl
      rw [hi]
      simp [A]
    rw [← he]
    exact hLm
  · dsimp only
    rw [criticalFolding_suffix_reflectedGram (Fin.append left middle) right]
    rw [hV,criticalFolding_phase_rightGram _ _ ht] at hRm
    simp only [Matrix.transpose_apply]
    rw [Finset.sum_comm]
    exact hRm

end CornerActualScan
end IsingInAField
