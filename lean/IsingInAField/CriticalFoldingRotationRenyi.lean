import IsingInAField.CriticalFoldingRotationRank
import IsingInAField.CriticalPhysicalCutRenyi

open Matrix Polynomial
open scoped BigOperators ComplexOrder
namespace IsingInAField
namespace CornerActualScan

private theorem criticalFolding_charpoly_conjugate {I : Type*} [Fintype I] [DecidableEq I]
    (U V A : Matrix I I ℂ) (hUV : U*V=1) : (U*A*V).charpoly=A.charpoly := by
  let C : Matrix I I ℂ →+* Matrix I I ℂ[X] := Polynomial.C.mapMatrix
  let X : Matrix I I ℂ[X] := Matrix.scalar I Polynomial.X
  have hX : X = (Polynomial.X : ℂ[X]) • (1 : Matrix I I ℂ[X]) := by
    ext i j
    by_cases h : i=j <;> simp [X,Matrix.scalar_apply,Matrix.one_apply,Matrix.diagonal_apply,h]
  have hI : C U*C V=1 := by rw [← map_mul,hUV,map_one]
  have hX' : C U*X*C V=X := by rw [hX,Matrix.mul_smul,mul_one,Matrix.smul_mul,hI]
  change (X-C (U*A*V)).det=(X-C A).det
  rw [map_mul,map_mul]
  have he : X-C U*C A*C V=C U*(X-C A)*C V := by
    rw [Matrix.mul_sub,Matrix.sub_mul,hX']
  rw [he,Matrix.det_mul,Matrix.det_mul,mul_right_comm,← Matrix.det_mul,hI,
    Matrix.det_one,one_mul]

private theorem criticalFolding_hermitian_roots {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℂ) (hA : A.IsHermitian) :
    A.charpoly.roots=(Finset.univ.val : Multiset I).map (fun i => (hA.eigenvalues i : ℂ)) := by
  let U : Matrix I I ℂ := hA.eigenvectorUnitary
  let d (i : I) : ℂ := hA.eigenvalues i
  have hU : U*star U=1 := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.property
  have hD : A=U*diagonal d*star U := hA.spectral_theorem
  have hpoly := criticalFolding_charpoly_conjugate U (star U) (diagonal d) hU
  rw [← hD] at hpoly
  rw [hpoly]
  have hM : (diagonal d).charmatrix=diagonal (fun i => (Polynomial.X : ℂ[X])-Polynomial.C (d i)) := by
    ext i j
    by_cases h : i=j
    · subst j
      rw [Matrix.charmatrix_apply_eq,Matrix.diagonal_apply_eq,Matrix.diagonal_apply_eq]
    · rw [Matrix.charmatrix_apply_ne _ _ _ h,Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ h,map_zero,neg_zero]
  rw [Matrix.charpoly,hM,Matrix.det_diagonal]
  have hr := Polynomial.roots_multiset_prod_X_sub_C ((Finset.univ.val : Multiset I).map d)
  rw [Multiset.map_map] at hr
  exact hr

set_option maxHeartbeats 1400000 in
/-- Exact invariance of the complete prefix reduced-density spectrum
under the physical local basis rotation, including zero multiplicities. -/
theorem criticalFolding_rotation_renyi (m n : ℕ) (v : Bits (m+n)→ℂ) (α : ℝ) :
    criticalPhysicalCutRenyi (m:=m) (n:=n) (Equiv.refl _)
      ((physicalRotationComplex (m+n)).mulVec v) α =
    criticalPhysicalCutRenyi (m:=m) (n:=n) (Equiv.refl _) v α := by
  classical
  let A := criticalReducedDensity (m:=m) (n:=n) (Equiv.refl _) v
  let B := criticalReducedDensity (m:=m) (n:=n) (Equiv.refl _)
    ((physicalRotationComplex (m+n)).mulVec v)
  let U := physicalRotationComplex m
  let V := physicalRotationComplex n
  have hU : U*Uᴴ=1 := Matrix.mul_eq_one_comm.mp (physicalRotation_isUnitary m)
  have hV : Vᵀ*(Vᵀ)ᴴ=1 := by
    have ht := congrArg Matrix.transpose (physicalRotation_isUnitary n)
    simpa only [V,Matrix.transpose_mul,Matrix.transpose_one]
      using ht
  have hAB : B=U*A*Uᴴ := by
    simp only [A,B,criticalReducedDensity,criticalFermionicReorder_refl,Matrix.one_mulVec,
      criticalFolding_rotate_cut,Matrix.conjTranspose_mul]
    change U*criticalCutCoefficients m n v*Vᵀ*((Vᵀ)ᴴ*((criticalCutCoefficients m n v)ᴴ*Uᴴ)) = _
    calc
      _ = (U*criticalCutCoefficients m n v)*((Vᵀ*(Vᵀ)ᴴ)*
          ((criticalCutCoefficients m n v)ᴴ*Uᴴ)) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hV,Matrix.one_mul]; simp only [Matrix.mul_assoc]
  have hpoly : B.charpoly=A.charpoly := by
    rw [hAB]
    exact criticalFolding_charpoly_conjugate U Uᴴ A hU
  let hB := (criticalReducedDensity_posSemidef (m:=m) (n:=n) (Equiv.refl _)
    ((physicalRotationComplex (m+n)).mulVec v)).isHermitian
  let hA := (criticalReducedDensity_posSemidef (m:=m) (n:=n) (Equiv.refl _) v).isHermitian
  have hroot := congrArg Polynomial.roots hpoly
  rw [criticalFolding_hermitian_roots B hB,criticalFolding_hermitian_roots A hA] at hroot
  have he : (Finset.univ.val : Multiset (Bits m)).map hB.eigenvalues =
      (Finset.univ.val : Multiset (Bits m)).map hA.eigenvalues := by
    apply Multiset.map_injective Complex.ofReal_injective
    simpa only [Multiset.map_map,Function.comp_def] using hroot
  have hh := congrArg (fun x : Multiset ℝ => (x.map (fun y => y^α)).sum) he
  simp only [Multiset.map_map,Function.comp_def] at hh
  change (1-α)⁻¹*Real.log (∑ i, hB.eigenvalues i ^ α) =
    (1-α)⁻¹*Real.log (∑ i, hA.eigenvalues i ^ α)
  have hh' : (∑ i, hB.eigenvalues i ^ α)=(∑ i, hA.eigenvalues i ^ α) := hh
  rw [hh']

end CornerActualScan
end IsingInAField
