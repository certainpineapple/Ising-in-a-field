import IsingInAField.CriticalGaussianMixedResolution
import Mathlib.Algebra.Polynomial.Roots

open Matrix Polynomial
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem critical_projection_column_nonzero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : Matrix ι ι ℂ) (hP : trace P = 1) :
    ∃ i, P.mulVec (Pi.single i 1) ≠ 0 := by
  classical
  by_contra hn
  push_neg at hn
  have he : P = 0 := Matrix.ext_of_mulVec_single (fun i => by simpa using hn i)
  rw [he,Matrix.trace_zero] at hP
  exact zero_ne_one hP

private theorem critical_charpoly_conjugate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U D V : Matrix ι ι ℂ) (hUV : U*V = 1) : (U*D*V).charpoly = D.charpoly := by
  let C : Matrix ι ι ℂ →+* Matrix ι ι ℂ[X] := Polynomial.C.mapMatrix
  let X : Matrix ι ι ℂ[X] := Matrix.scalar ι Polynomial.X
  have hX : X = (Polynomial.X : ℂ[X]) • (1 : Matrix ι ι ℂ[X]) := by
    ext i j
    by_cases h : i=j <;> simp [X,Matrix.scalar_apply,Matrix.one_apply,Matrix.diagonal_apply,h]
  have hI : C U * C V = 1 := by rw [← map_mul,hUV,map_one]
  have hX' : C U * X * C V = X := by
    rw [hX,Matrix.mul_smul,mul_one,Matrix.smul_mul,hI]
  change (X - C (U*D*V)).det = (X - C D).det
  rw [map_mul,map_mul]
  have hM : X - C U * C D * C V = C U * (X - C D) * C V := by
    rw [Matrix.mul_sub,Matrix.sub_mul,hX']
  rw [hM,Matrix.det_mul,Matrix.det_mul,mul_right_comm,← Matrix.det_mul,hI,
    Matrix.det_one,one_mul]

private theorem critical_charpoly_diagonal_root_multiset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) : (diagonal d).charpoly.roots = (Finset.univ.val : Multiset ι).map d := by
  have hD : (diagonal d).charmatrix = diagonal (fun i => (Polynomial.X : ℂ[X]) - Polynomial.C (d i)) := by
    ext i j
    by_cases h : i = j
    · subst j
      rw [Matrix.charmatrix_apply_eq,Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq]
    · rw [Matrix.charmatrix_apply_ne _ _ _ h,Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ h,map_zero,neg_zero]
  rw [Matrix.charpoly,hD,Matrix.det_diagonal]
  have h := Polynomial.roots_multiset_prod_X_sub_C ((Finset.univ.val : Multiset ι).map d)
  rw [Multiset.map_map] at h
  exact h

private theorem critical_mulVec_sum {ι κ : Type*} [Fintype κ]
    (A : Matrix κ κ ℂ) (J : Finset ι) (v : ι → κ → ℂ) :
    A.mulVec (∑ i ∈ J, v i) = ∑ i ∈ J, A.mulVec (v i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | insert j J hj ih => rw [Finset.sum_insert hj,Matrix.mulVec_add,ih,Finset.sum_insert hj]

/-- Orthogonal trace-one eigenspace projectors resolve the full
eigenvalue multiset, including repeated eigenvalues. -/
theorem critical_eigenvalue_multiset_of_projectors {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (hA : A.IsHermitian) (d : ι → ℝ) (P : ι → Matrix ι ι ℂ)
    (htr : ∀ i, trace (P i) = 1)
    (hID : ∀ i, P i * P i = P i)
    (horth : ∀ i j, i ≠ j → P i * P j = 0)
    (hE : ∀ i, A * P i = (d i : ℂ) • P i) :
    (Finset.univ.val : Multiset ι).map hA.eigenvalues = (Finset.univ.val : Multiset ι).map d := by
  classical
  choose j hj using (fun i => critical_projection_column_nonzero (P i) (htr i))
  let v (i : ι) := (P i).mulVec (Pi.single (j i) 1)
  have hp (i : ι) : (P i).mulVec (v i) = v i := by
    simp only [v,Matrix.mulVec_mulVec,hID]
  have hz (i k : ι) (h : i ≠ k) : (P i).mulVec (v k) = 0 := by
    simp only [v,Matrix.mulVec_mulVec,horth _ _ h,Matrix.zero_mulVec]
  let E : Matrix ι ι ℂ := Matrix.of fun i k => v k i
  have hmul (x : ι → ℂ) : E.mulVec x = ∑ i, x i • v i := by
    ext i
    simp [E,Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  have hinj : Function.Injective E.mulVec := by
    intro x y h
    funext i
    have he (z : ι → ℂ) : (P i).mulVec (E.mulVec z) = z i • v i := by
      rw [hmul,critical_mulVec_sum]
      simp only [Matrix.mulVec_smul]
      rw [Finset.sum_eq_single i,hp]
      · intro k _ hk
        rw [hz _ _ hk.symm,smul_zero]
      · simp
    have h' := congrArg ((P i).mulVec) h
    rw [he,he,← sub_eq_zero,← sub_smul] at h'
    exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_right (hj i))
  obtain ⟨u,hu⟩ := Matrix.mulVec_injective_iff_isUnit.mp hinj
  let F : Matrix ι ι ℂ := ↑u⁻¹
  have hEF : E*F = 1 := by rw [← hu]; exact u.mul_inv
  have hFE := Matrix.mul_eq_one_comm.mp hEF
  have hev (i : ι) : A.mulVec (v i) = (d i : ℂ) • v i := by
    simp only [v,Matrix.mulVec_mulVec,hE,Matrix.smul_mulVec_assoc]
  have hAE : A*E = E*diagonal (fun i => (d i : ℂ)) := by
    ext i j
    rw [Matrix.mul_diagonal]
    simpa [Matrix.mul_apply,E,Matrix.mulVec,dotProduct,
      Pi.smul_apply,smul_eq_mul,mul_comm] using congrFun (hev j) i
  have hD : A = E*diagonal (fun i => (d i : ℂ))*F := by
    rw [← hAE,Matrix.mul_assoc,hEF,mul_one]
  have hp₁ := critical_charpoly_conjugate E (diagonal (fun i => (d i : ℂ))) F hEF
  rw [← hD] at hp₁
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary
  have hU : U * star U = 1 := (Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property)
  have hdiag : A = U * diagonal (fun i => (hA.eigenvalues i : ℂ)) * star U := by
    simpa [U] using hA.spectral_theorem
  have hp₂ := critical_charpoly_conjugate U
    (diagonal (fun i => (hA.eigenvalues i : ℂ))) (star U) hU
  rw [← hdiag] at hp₂
  have hroots := congrArg Polynomial.roots (hp₂.symm.trans hp₁)
  rw [critical_charpoly_diagonal_root_multiset,critical_charpoly_diagonal_root_multiset] at hroots
  apply Multiset.map_injective Complex.ofReal_injective
  simpa only [Multiset.map_map,Function.comp_def] using hroots

end CornerActualScan
end IsingInAField
