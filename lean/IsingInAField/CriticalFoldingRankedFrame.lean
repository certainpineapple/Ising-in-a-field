import IsingInAField.CriticalFoldingSchmidtSupportData

open Matrix
open scoped ComplexOrder BigOperators
namespace IsingInAField
namespace CornerActualScan

/-- Retain exactly the rank-many positive Schmidt directions, and index
them by a finite bond of the manuscript's specified dimension. -/
theorem criticalFolding_ranked_balanced_frames {X Y : Type*}
    [Fintype X] [Fintype Y] [DecidableEq X] (M : Matrix X Y ℂ) :
    ∃ (U : Matrix X (Fin M.rank) ℂ) (V : Matrix (Fin M.rank) Y ℂ)
      (s : Fin M.rank → ℝ), M=U*V ∧ (∀ i, 0<s i) ∧
      Uᴴ*U=diagonal (fun i => (s i : ℂ)) ∧ V*Vᴴ=diagonal (fun i => (s i : ℂ)) := by
  classical
  let H := (Matrix.posSemidef_self_mul_conjTranspose M).isHermitian
  let P := { i : X // H.eigenvalues i≠0 }
  obtain ⟨U,V,s,hM,hs,hU,hV⟩ := criticalFolding_schmidt_balanced_factor M
  let e : Fin M.rank ≃ P := (Fintype.equivFinOfCardEq (criticalFolding_schmidt_support_card M)).symm
  refine ⟨U.submatrix id e,V.submatrix e id,fun i => s (e i),?_,fun i => hs (e i),?_,?_⟩
  · rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]
    exact hM
  · rw [Matrix.conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hU]
    exact Matrix.submatrix_diagonal_equiv _ e
  · rw [Matrix.conjTranspose_submatrix,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, hV]
    exact Matrix.submatrix_diagonal_equiv _ e

/-- Both balanced Gram matrices carry the same Frobenius mass, equal
to the original physical wavefunction mass. -/
theorem criticalFolding_balanced_mass {X Y P : Type*}
    [Fintype X] [Fintype Y] [Fintype P] [DecidableEq P]
    (M : Matrix X Y ℂ) (U : Matrix X P ℂ) (V : Matrix P Y ℂ) (s : P→ℝ)
    (hM : M=U*V)
    (hU : Uᴴ*U=diagonal (fun i => (s i : ℂ)))
    (hV : V*Vᴴ=diagonal (fun i => (s i : ℂ))) :
    (∑ i, ∑ j, Complex.normSq (M i j)) =
      ∑ i, ∑ j, Complex.normSq ((Uᴴ*U) i j) := by
  rw [criticalFolding_frobeniusSq_trace,criticalFolding_frobeniusSq_trace]
  congr 1
  rw [hM,Matrix.conjTranspose_mul]
  calc
    _ = Matrix.trace (U*(V*Vᴴ)*Uᴴ) := by simp only [Matrix.mul_assoc]
    _ = Matrix.trace ((V*Vᴴ)*(Uᴴ*U)) := by
      rw [Matrix.mul_assoc,Matrix.trace_mul_comm U,Matrix.mul_assoc]
    _ = _ := by rw [hV,← hU]
                simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]

end CornerActualScan
end IsingInAField
