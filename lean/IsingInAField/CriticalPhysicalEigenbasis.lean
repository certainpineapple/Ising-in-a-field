import IsingInAField.CriticalPhysicalEigenvalue

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- Eigenvalue predicate for the actual periodic Ising matrix. -/
def criticalPeriodicHasEigenvalue (L : ℕ) (z : ℂ) : Prop :=
  ∃ v : Bits L → ℂ, v ≠ 0 ∧
    (Complex.ofRealHom.mapMatrix
      (criticalPeriodicTransfer L (Real.exp (-2*criticalSquareCoupling)))).mulVec v = z • v

private theorem critical_complex_eigenpair_orthogonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U V A : Matrix ι ι ℂ) (hVU : V*U = 1) (z : ℂ) :
    (∃ v : ι → ℂ, v ≠ 0 ∧ A.mulVec v = z • v) ↔
    (∃ v : ι → ℂ, v ≠ 0 ∧ (V*A*U).mulVec v = z • v) := by
  have hUV := Matrix.mul_eq_one_comm.mp hVU
  constructor
  · rintro ⟨v,hv,hAv⟩
    refine ⟨V.mulVec v, ?_, ?_⟩
    · intro hz
      apply hv
      have h := congrArg U.mulVec hz
      simpa [Matrix.mulVec_mulVec,hUV] using h
    · rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.mulVec_mulVec v U V,
        hUV,one_mulVec,hAv,Matrix.mulVec_smul]
  · rintro ⟨v,hv,hAv⟩
    refine ⟨U.mulVec v, ?_, ?_⟩
    · intro hz
      apply hv
      have h := congrArg V.mulVec hz
      simpa [Matrix.mulVec_mulVec,hVU] using h
    · have h := congrArg U.mulVec hAv
      rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc,← Matrix.mul_assoc,hUV,one_mul,← Matrix.mulVec_mulVec] at h
      exact h

theorem criticalPeriodicHasEigenvalue_iff (n : ℕ) (z : ℂ) :
    criticalPeriodicHasEigenvalue (n+2) z ↔
      ∃ p : CriticalPhysicalSign (n+2),
        (criticalPhysicalSignedValue (n+2) p.val.1 p.val.2 : ℂ) = z := by
  unfold criticalPeriodicHasEigenvalue
  rw [← criticalPhysical_eigenvalue_iff n z]
  let U := cornerBitTensor (fun _ : Fin (n+2) =>
    criticalBitRotation (Real.exp (-2*criticalSquareCoupling)))
  have hU : U.transpose * U = 1 := (criticalPeriodicTransfer_eq_pauli (n+2)).1
  have hUc : Complex.ofRealHom.mapMatrix U.transpose * Complex.ofRealHom.mapMatrix U = 1 := by
    rw [← map_mul,hU,map_one]
  unfold criticalPeriodicRotatedTransfer
  simp only [map_mul]
  exact critical_complex_eigenpair_orthogonal _ _ _ hUc z


private theorem critical_diagonal_hasEigenvalue_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ι → ℂ) (z : ℂ) :
    (∃ v : ι → ℂ, v ≠ 0 ∧ (diagonal d).mulVec v = z • v) ↔ ∃ i, d i = z := by
  classical
  constructor
  · rintro ⟨v,hv,h⟩
    have h' : ∃ i, v i ≠ 0 := by
      by_contra! hn
      exact hv (funext hn)
    obtain ⟨i,hi⟩ := h'
    refine ⟨i,mul_right_cancel₀ hi ?_⟩
    simpa [Matrix.mulVec_diagonal,Pi.smul_apply,smul_eq_mul] using congrFun h i
  · rintro ⟨i,rfl⟩
    refine ⟨Pi.single i 1,?_,?_⟩
    · intro h
      simpa using congrFun h i
    · rw [Matrix.diagonal_mulVec_single]
      ext j
      by_cases hj : j = i
      · subst j
        simp
      · simp [Pi.single_eq_of_ne hj,hj]

theorem critical_real_matrix_complex_eigenvalue_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsHermitian) (z : ℂ) :
    (∃ v : ι → ℂ, v ≠ 0 ∧ (Complex.ofRealHom.mapMatrix A).mulVec v = z • v) ↔
      ∃ i, (hA.eigenvalues i : ℂ) = z := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  let d := hA.eigenvalues
  have hU : U.transpose * U = 1 := by
    simpa only [U,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
      unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hAdiag : U.transpose * A * U = diagonal d := by
    simpa only [U,d,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id,Function.id_comp] using hA.star_mul_self_mul_eq_diagonal
  have hu : Complex.ofRealHom.mapMatrix U.transpose * Complex.ofRealHom.mapMatrix U = 1 := by
    rw [← map_mul,hU,map_one]
  have hd : Complex.ofRealHom.mapMatrix (diagonal d) =
      diagonal (fun i => (d i : ℂ)) := by
    ext i j
    by_cases h : i=j
    · subst j; simp
    · simp [Matrix.diagonal_apply_ne _ h]
  rw [critical_complex_eigenpair_orthogonal _ _ _ hu z,← map_mul,← map_mul,hAdiag,hd]
  exact critical_diagonal_hasEigenvalue_iff _ z
end CornerActualScan
end IsingInAField
