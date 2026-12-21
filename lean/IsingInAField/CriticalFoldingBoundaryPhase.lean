import IsingInAField.CriticalFoldingPrefixRecursion

open Matrix
open scoped BigOperators
namespace IsingInAField
namespace CornerActualScan

/-- Scalar boundary phases do not change the homogeneous prefix recursion. -/
theorem criticalFolding_prefix_frames_scaled {D L : ℕ} [NeZero D]
    (A : Fin L → Bool → Matrix (Fin D) (Fin D) ℂ) (s : ℂ)
    (U : ∀ (i : ℕ), i≤L → Matrix (Bits i) (Fin D) ℂ)
    (h0 : ∀ a j, U 0 (by omega) a j=if j=0 then s else 0)
    (hstep : ∀ i (hi : i+1≤L) (a : Bits i) (b : Bool) (j : Fin D),
      U (i+1) hi (Fin.snoc a b) j=(U i (by omega)*A ⟨i, by omega⟩ b) a j) :
    ∀ i (hi : i≤L), U i hi=s • criticalFoldingPrefixAmplitudes A i hi := by
  intro i
  induction i with
  | zero =>
    intro hi
    ext a j
    rw [h0]
    simp [criticalFoldingPrefixAmplitudes,scanMatrixProduct,Matrix.one_apply,eq_comm]
  | succ i ih =>
    intro hi
    ext a j
    obtain ⟨⟨b,c⟩,rfl⟩ := (Fin.snocEquiv (fun _ : Fin (i+1) => Bool)).surjective a
    change U (i+1) hi (Fin.snoc c b) j =
      s * criticalFoldingPrefixAmplitudes A (i+1) hi (Fin.snoc c b) j
    rw [hstep,criticalFolding_prefix_snoc,ih (by omega),Matrix.smul_mul,Matrix.smul_apply]
    rfl

theorem criticalFolding_suffix_frames_scaled {D L : ℕ} [NeZero D]
    (A : Fin L → Bool → Matrix (Fin D) (Fin D) ℂ) (t : ℂ)
    (V : ∀ (n : ℕ), n≤L → Matrix (Fin D) (Bits n) ℂ)
    (h0 : ∀ j a, V 0 (by omega) j a=if j=0 then t else 0)
    (hstep : ∀ n (hn : n+1≤L) (a : Bits n) (b : Bool) (j : Fin D),
      V (n+1) hn j (Fin.cons b a)=(A ⟨L-(n+1),by omega⟩ b*V n (by omega)) j a) :
    ∀ n (hn : n≤L), V n hn=t • criticalFoldingSuffixAmplitudes A n hn := by
  intro n
  induction n with
  | zero =>
    intro hn
    ext j a
    rw [h0]
    simp [criticalFoldingSuffixAmplitudes,scanMatrixProduct,Matrix.one_apply]
  | succ n ih =>
    intro hn
    ext j a
    obtain ⟨⟨b,c⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).surjective a
    change V (n+1) hn j (Fin.cons b c) =
      t * criticalFoldingSuffixAmplitudes A (n+1) hn j (Fin.cons b c)
    rw [hstep,criticalFolding_suffix_cons,ih (by omega),Matrix.mul_smul,Matrix.smul_apply]
    rfl

/-- Boundary scalars of unit modulus do not affect either Gram matrix. -/
theorem criticalFolding_phase_leftGram {I J : Type*} [Fintype I]
    (U : Matrix I J ℂ) (s : ℂ) (hs : star s*s=1) :
    (s • U)ᴴ * (s • U)=Uᴴ*U := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,StarMul.star_mul]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = (star s*s)*(star (U k i)*U k j) := by ring
    _ = _ := by rw [hs,one_mul]

theorem criticalFolding_phase_rightGram {I J : Type*} [Fintype J]
    (U : Matrix I J ℂ) (s : ℂ) (hs : star s*s=1) :
    (s • U) * (s • U)ᴴ=U*Uᴴ := by
  ext i j
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.smul_apply,smul_eq_mul,StarMul.star_mul]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = (star s*s)*(U i k*star (U j k)) := by ring
    _ = _ := by rw [hs,one_mul]

end CornerActualScan
end IsingInAField
