import IsingInAField.CriticalFoldingEndGram
import IsingInAField.CriticalTrialPadNorm

open Matrix
open scoped BigOperators ComplexOrder
namespace IsingInAField
namespace CornerActualScan

private theorem criticalFolding_select_compress_diag {X : Type*} [Fintype X] [DecidableEq X]
    {p : X → Prop} [DecidablePred p] (d : X→ℂ) :
    let J := criticalPadIsometry (Function.Embedding.subtype p)
    Jᴴ*diagonal d*J=diagonal (fun i : Subtype p => d i.val) := by
  classical
  dsimp only
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.conjTranspose_apply,criticalPadIsometry,Matrix.of_apply]
  rw [Finset.sum_eq_single j.val]
  · by_cases h : i=j
    · subst j
      simp
    · have h' : j.val ≠ i.val := fun hh => h (Subtype.ext hh.symm)
      simp [h,h']
  · intro a _ ha
    simp [ha]
  · simp

/-- Projection to the support exactly fixes a matrix with zero rows
off the support. -/
private theorem criticalFolding_select_mul_eq {X Y : Type*} [Fintype X]
    [Fintype Y] [DecidableEq X] {p : X → Prop} [DecidablePred p]
    (N : Matrix X Y ℂ) (hN : ∀ i, ¬p i → ∀ j, N i j=0) :
    let J := criticalPadIsometry (Function.Embedding.subtype p)
    J*(Jᴴ*N)=N := by
  classical
  dsimp only
  ext i j
  by_cases hi : p i
  · let ii : Subtype p := ⟨i,hi⟩
    rw [Matrix.mul_apply,Finset.sum_eq_single ii]
    · have hrow : ( (criticalPadIsometry (Function.Embedding.subtype p))ᴴ*N) ii j=N i j := by
        rw [Matrix.mul_apply,Finset.sum_eq_single i]
        · simp [criticalPadIsometry,ii,Matrix.conjTranspose_apply]
        · intro a _ ha
          simp [criticalPadIsometry,ii,Matrix.conjTranspose_apply,ha]
        · simp
      simpa [criticalPadIsometry,ii] using hrow
    · intro a _ ha
      have ha' : i ≠ a.val := fun h => ha (Subtype.ext h.symm)
      simp [criticalPadIsometry,ha']
    · simp
  · rw [Matrix.mul_apply, hN i hi j]
    apply Finset.sum_eq_zero
    intro a _
    have ha : i ≠ a.val := fun h => hi (h ▸ a.property)
    simp [criticalPadIsometry,ha]

/-- One exact balanced Schmidt factorization, whose intermediate type
contains precisely the nonzero Schmidt coefficients. This version does
not choose a global ordering of degenerate eigenvalues. -/
theorem criticalFolding_schmidt_balanced_factor {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X]
    (M : Matrix X Y ℂ) :
    let H := (Matrix.posSemidef_self_mul_conjTranspose M).isHermitian
    let P := { i : X // H.eigenvalues i≠0 }
    ∃ (U : Matrix X P ℂ) (V : Matrix P Y ℂ) (s : P→ℝ),
      M=U*V ∧ (∀ i, 0<s i) ∧
      Uᴴ*U=diagonal (fun i => (s i : ℂ)) ∧
      V*Vᴴ=diagonal (fun i => (s i : ℂ)) := by
  classical
  dsimp only
  let hG := Matrix.posSemidef_self_mul_conjTranspose M
  let p := hG.isHermitian.eigenvalues
  let P := { i : X // p i≠0 }
  let W : Matrix X X ℂ := hG.isHermitian.eigenvectorUnitary
  let J : Matrix X P ℂ := criticalPadIsometry (Function.Embedding.subtype (fun i => p i≠0))
  let N := Wᴴ*M
  let a (i : P) := Real.sqrt (Real.sqrt (p i.val))
  let s (i : P) := Real.sqrt (p i.val)
  let D := diagonal (fun i : P => (a i : ℂ))
  let C' := diagonal (fun i : P => (a i : ℂ)⁻¹)
  let U := W*J*D
  let V := C'*Jᴴ*N
  have hp (i : P) : 0<p i.val := lt_of_le_of_ne (hG.eigenvalues_nonneg _) (Ne.symm i.property)
  have ha (i : P) : 0<a i := Real.sqrt_pos.2 (Real.sqrt_pos.2 (hp i))
  have hs (i : P) : 0<s i := Real.sqrt_pos.2 (hp i)
  have ha2 (i : P) : (a i)^2=s i := Real.sq_sqrt (hs i).le
  have hs2 (i : P) : (s i)^2=p i.val := Real.sq_sqrt (hp i).le
  have hW : Wᴴ*W=1 := by
    simpa only [W,Matrix.star_eq_conjTranspose] using unitary.coe_star_mul_self hG.isHermitian.eigenvectorUnitary
  have hW' : W*Wᴴ=1 := Matrix.mul_eq_one_comm.mp hW
  have hJ : Jᴴ*J=1 := criticalPadIsometry_star_mul _
  have hN : N*Nᴴ=diagonal (fun i => (p i : ℂ)) := by
    have hh : N*Nᴴ=Wᴴ*(M*Mᴴ)*W := by
      simp only [N,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
    rw [hh]
    exact hG.isHermitian.star_mul_self_mul_eq_diagonal
  have hz (i : X) (hi : ¬p i≠0) (j : Y) : N i j=0 := by
    have hpi : p i=0 := not_not.mp hi
    have hh := congrArg (fun A : Matrix X X ℂ => (A i i).re) hN
    have hm : (∑ k, Complex.normSq (N i k))=0 := by
      simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.diagonal_apply,hpi,
        Complex.re_sum,Complex.normSq_apply,Complex.mul_re,Complex.star_def] using hh
    exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => Complex.normSq_nonneg _)).mp hm j (Finset.mem_univ j))
  have hfix : J*(Jᴴ*N)=N := criticalFolding_select_mul_eq N hz
  have hCc : C'=diagonal (fun i : P => ((a i : ℂ)⁻¹)) := rfl
  have hDstar : Dᴴ=D := by
    rw [show D = diagonal (fun i : P => (a i : ℂ)) from rfl,Matrix.diagonal_conjTranspose]
    simp [Complex.star_def]
  have hCstar : C'ᴴ=C' := by
    rw [hCc,Matrix.diagonal_conjTranspose]
    simp [Complex.star_def]
  have hDC : D*C'=1 := by
    rw [hCc,show D = diagonal (fun i : P => (a i : ℂ)) from rfl,Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    apply congrArg diagonal
    funext i
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (ha i).ne')
  have hU : Uᴴ*U=diagonal (fun i => (s i : ℂ)) := by
    unfold U
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hDstar]
    calc
      _ = D*(Jᴴ*(Wᴴ*W)*J)*D := by simp only [Matrix.mul_assoc]
      _ = D*D := by rw [hW,Matrix.mul_one,hJ,Matrix.mul_one]
      _ = _ := by
        rw [show D=diagonal (fun i : P => (a i : ℂ)) from rfl,Matrix.diagonal_mul_diagonal]
        apply congrArg diagonal
        funext i
        rw [← pow_two,← Complex.ofReal_pow,ha2]
  have hV : V*Vᴴ=diagonal (fun i => (s i : ℂ)) := by
    unfold V
    rw [Matrix.conjTranspose_mul (C'*Jᴴ) N,Matrix.conjTranspose_mul C' Jᴴ,
      Matrix.conjTranspose_conjTranspose,hCstar]
    calc
      _ = C'*(Jᴴ*(N*Nᴴ)*J)*C' := by simp only [Matrix.mul_assoc]
      _ = C'*diagonal (fun i : P => (p i.val : ℂ))*C' := by
        rw [hN]
        exact congrArg (fun A => C'*A*C') (criticalFolding_select_compress_diag (fun i => (p i : ℂ)))
      _ = _ := by
        rw [hCc,Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
        apply congrArg diagonal
        funext i
        simp only [← Complex.ofReal_inv,← Complex.ofReal_mul]
        apply congrArg Complex.ofReal
        field_simp [(ha i).ne']
        rw [← pow_two (a i),ha2 i,← hs2 i]
        ring
  refine ⟨U,V,s,?_,hs,hU,hV⟩
  unfold U V
  symm
  calc
    _ = W*(J*(D*C')*(Jᴴ*N)) := by simp only [Matrix.mul_assoc]
    _ = W*N := by rw [hDC,Matrix.mul_one,hfix]
    _ = M := by rw [show N=Wᴴ*M from rfl,← Matrix.mul_assoc,hW',Matrix.one_mul]

end CornerActualScan
end IsingInAField
