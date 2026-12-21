import IsingInAField.CriticalFoldingEndKernel
import IsingInAField.CriticalPhysicalTopIndex

open Matrix
open scoped BigOperators ComplexOrder
namespace IsingInAField
namespace CornerActualScan

private theorem criticalFolding_complex_top_bound (L : ℕ) (i : Bits L) :
    (criticalComplexPhysicalTransfer_posSemidef L).isHermitian.eigenvalues i ≤
      criticalPeriodicTopEigenvalue L criticalSquareCoupling criticalSquareCoupling_pos := by
  let H := (criticalComplexPhysicalTransfer_posSemidef L).isHermitian
  let C := criticalPeriodicTransfer L (Real.exp (-2*criticalSquareCoupling))
  have hq : Real.exp (-2*criticalSquareCoupling)<1 :=
    Real.exp_lt_one_iff.mpr (by linarith [criticalSquareCoupling_pos])
  let HR := (criticalPeriodicTransfer_posDef L (Real.exp (-2*criticalSquareCoupling))
    (Real.exp_pos _) hq).isHermitian
  let v : Bits L → ℂ := ⇑(H.eigenvectorBasis i)
  have hv : v≠0 := by
    intro hz
    have h : dotProduct (star v) v=1 := by simpa only [if_true] using criticalUnitary_basis_dot H i i
    rw [hz,dotProduct_zero] at h
    exact zero_ne_one h
  have hEig : (Complex.ofRealHom.mapMatrix C).mulVec v = (H.eigenvalues i : ℂ) • v := by
    exact H.mulVec_eigenvectorBasis i
  obtain ⟨j,hj⟩ := (critical_real_matrix_complex_eigenvalue_iff C HR (H.eigenvalues i : ℂ)).mp
    ⟨v,hv,hEig⟩
  change H.eigenvalues i ≤ finiteRealMaximum HR.eigenvalues
  rw [← Complex.ofReal_injective hj]
  exact le_finiteRealMaximum HR.eigenvalues j

private theorem criticalFolding_gram_frob_eq {I J : Type*} [Fintype I] [Fintype J]
    (U : Matrix I J ℂ) :
    (∑ i, ∑ j, Complex.normSq ((U*Uᴴ) i j)) =
      ∑ i, ∑ j, Complex.normSq ((Uᴴ*U) i j) := by
  rw [criticalFolding_frobeniusSq_trace,criticalFolding_frobeniusSq_trace]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  congr 1
  rw [Matrix.mul_assoc,Matrix.trace_mul_comm U]
  simp only [Matrix.mul_assoc]

private def criticalFolding_reverseWord (m : ℕ) : Equiv.Perm (Bits m) where
  toFun a i := a i.rev
  invFun a i := a i.rev
  left_inv a := by funext i; simp
  right_inv a := by funext i; simp

/-- One end of the folded row has Frobenius squared bounded by the top
eigenvalue of the actual doubled periodic row, without any surface term. -/
theorem criticalFolding_end_rayleigh {m J : ℕ} (hm : 0<m)
    (U : Matrix (Bits m) (Fin J) ℂ) (hU : (∑ i, ∑ j, Complex.normSq ((Uᴴ*U) i j)) = 1) :
    let F := criticalFoldingEndFeature (m:=m) (Real.exp (-2*criticalSquareCoupling))
    let P := criticalFoldingEndPair U
    (∑ h, ∑ j, Complex.normSq ((F*P) h j)) ≤
      criticalPeriodicTopEigenvalue (m+m) criticalSquareCoupling criticalSquareCoupling_pos := by
  classical
  let q := Real.exp (-2*criticalSquareCoupling)
  let F := criticalFoldingEndFeature (m:=m) q
  let K := criticalFoldingEndKernel F
  let G := U*Uᴴ
  let Z (x : Bits m×Bits m) := G x.1 x.2
  let e : Bits m×Bits m ≃ Bits (m+m) :=
    (Equiv.prodCongr (Equiv.refl _) (criticalFolding_reverseWord m)).trans (Fin.appendEquiv m m)
  let z (x : Bits (m+m)) := Z (e.symm x)
  let T := criticalComplexPhysicalTransfer (m+m)
  let lam := criticalPeriodicTopEigenvalue (m+m) criticalSquareCoupling criticalSquareCoupling_pos
  have hq0 : 0<q := Real.exp_pos _
  have hq1 : q<1 := Real.exp_lt_one_iff.mpr (by linarith [criticalSquareCoupling_pos])
  have hq2 : q^2≤1 := by nlinarith [mul_pos hq0 (sub_pos.mpr hq1)]
  have hK (x y : Bits m×Bits m) : K x y = T (e x) (e y) :=
    criticalFolding_end_kernel_physical hm q hq2 x.1 y.1 x.2 y.2
  have hz (x) : z (e x)=Z x := by simp [z]
  have hnorm : (∑ i, Complex.normSq (z i)) = 1 := by
    rw [← e.sum_comp (fun i => Complex.normSq (z i))]
    simp only [hz,Z]
    rw [Fintype.sum_prod_type (fun x : Bits m×Bits m => Complex.normSq (G x.1 x.2))]
    exact (criticalFolding_gram_frob_eq U).trans hU
  have hdot : dotProduct (star Z) (K.mulVec Z) = dotProduct (star z) (T.mulVec z) := by
    change (∑ i, star (Z i) * (∑ j, K i j * Z j)) =
      ∑ i, star (z i) * (∑ j, T i j * z j)
    rw [← e.sum_comp (fun i => star (z i)*(∑ j, T i j * z j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [← e.sum_comp (fun j => T (e i) j * z j)]
    simp only [hz,hK,Pi.star_apply]
  change (∑ h, ∑ j, Complex.normSq ((F*criticalFoldingEndPair U) h j)) ≤ lam
  rw [criticalFolding_end_mass_eq_pairing,hdot]
  have hh := criticalFolding_rayleigh_upper
    (criticalComplexPhysicalTransfer_posSemidef (m+m)).isHermitian z lam
    (criticalFolding_complex_top_bound (m+m))
  simpa only [hnorm,mul_one] using hh

end CornerActualScan
end IsingInAField
