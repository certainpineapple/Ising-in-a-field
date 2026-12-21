import IsingInAField.CriticalGaussianSigns
import Mathlib.Algebra.Polynomial.Roots

open Matrix Polynomial
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem critical_charpoly_inverse_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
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

private theorem critical_charpoly_diagonal_roots {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) : (diagonal d).charpoly.roots = (Finset.univ.val : Multiset ι).map d := by
  have hD : (diagonal d).charmatrix = diagonal (fun i => (Polynomial.X : ℂ[X]) - Polynomial.C (d i)) := by
    ext i j
    by_cases h : i = j
    · subst j
      rw [Matrix.charmatrix_apply_eq,Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq]
    · rw [Matrix.charmatrix_apply_ne _ _ _ h,Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ h,map_zero,neg_zero]
  have hP : (diagonal d).charpoly = ∏ i, ((Polynomial.X : ℂ[X]) - Polynomial.C (d i)) := by
    rw [Matrix.charpoly,hD,Matrix.det_diagonal]
  rw [hP]
  have h := Polynomial.roots_multiset_prod_X_sub_C ((Finset.univ.val : Multiset ι).map d)
  rw [Multiset.map_map] at h
  exact h

/-- The real spectral weights of G contain exactly the finite periodic or
antiperiodic dispersion values, with multiplicities. -/
theorem criticalSignedModeWeights_multiset (L : ℕ) (hL : 0 < L) (anti : Bool) :
    (Finset.univ.val : Multiset (Fin L)).map (criticalSignedModeWeights L anti) =
      (Finset.univ.val : Multiset (Fin L)).map
        (fun j => criticalModeDispersion (criticalMomentumAngle anti j)) := by
  let G := (criticalDispersionMatrix L anti).map Complex.ofRealHom
  let U := criticalMomentumMatrix L anti
  let V := criticalMomentumInverse L anti
  let d := fun j : Fin L => (criticalModeDispersion (criticalMomentumAngle anti j) : ℂ)
  have hVU : V * U = 1 := by
    unfold V U criticalMomentumInverse
    rw [Matrix.smul_mul,criticalMomentumMatrix_conjTranspose_mul,smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hL.ne'),one_smul]
  have hG₁ : G = U*diagonal d*V := criticalDispersionMatrix_cast L anti
  have hP₁ : G.charpoly = (diagonal d).charpoly := by
    rw [hG₁,critical_charpoly_inverse_conj _ _ _ (Matrix.mul_eq_one_comm.mp hVU)]
  let R := criticalSignedModeBasis L anti
  let A := Complex.ofRealHom.mapMatrix R.transpose
  let B := Complex.ofRealHom.mapMatrix R
  let w := fun j : Fin L => (criticalSignedModeWeights L anti j : ℂ)
  have hAB : A*B = 1 := by
    unfold A B
    rw [← map_mul,Matrix.mul_eq_one_comm.mp (criticalSignedModeBasis_orthogonal L anti),map_one]
  have hG₂ : G = A*diagonal w*B := by
    change Complex.ofRealHom.mapMatrix (criticalDispersionMatrix L anti) = _
    rw [criticalSignedModeBasis_factor,map_mul,map_mul]
    have hDiag : Complex.ofRealHom.mapMatrix
        (diagonal (criticalSignedModeWeights L anti)) = diagonal w := by
      ext i j
      by_cases hij : i = j <;> simp [RingHom.mapMatrix_apply,Matrix.diagonal_apply,w,hij]
    rw [hDiag]
  have hP₂ : G.charpoly = (diagonal w).charpoly := by
    rw [hG₂,critical_charpoly_inverse_conj _ _ _ hAB]
  have h := congrArg Polynomial.roots (hP₂.symm.trans hP₁)
  rw [critical_charpoly_diagonal_roots,critical_charpoly_diagonal_roots] at h
  apply Multiset.map_injective Complex.ofReal_injective
  simpa only [Multiset.map_map,Function.comp_apply,w,d] using h

end CornerActualScan
end IsingInAField
