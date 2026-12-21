import IsingInAField.CriticalSingularBlockCount
import IsingInAField.CriticalHilbertSpectralMoments

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- A positive semidefinite square block has the same singular count
as its own Hermitian spectrum. -/
theorem criticalSingularHigh_posSemidef_count {κ : Type*} [Fintype κ] [DecidableEq κ]
    {A : Matrix κ κ ℝ} (hA : A.PosSemidef) {t : ℝ} (ht : 0 ≤ t) :
    (criticalSingularHigh A t).card =
      (Finset.univ.filter (fun i => t < hA.isHermitian.eigenvalues i)).card := by
  classical
  let U := (hA.isHermitian.eigenvectorUnitary : Matrix κ κ ℝ)
  have hU : U * star U = 1 := unitary.coe_mul_star_self _
  have hU' : star U * U = 1 := unitary.coe_star_mul_self _
  have hdiag : star U*A*U = diagonal hA.isHermitian.eigenvalues := by
    simpa [U] using hA.isHermitian.star_mul_self_mul_eq_diagonal
  have hG : star U*(criticalRightGram A)*U =
      diagonal (fun i => (hA.isHermitian.eigenvalues i)^2) := by
    unfold criticalRightGram
    rw [hA.isHermitian.eq]
    calc
      _ = (star U*A*U)*(star U*A*U) := by
        simp only [mul_assoc, ← mul_assoc U (star U),hU,one_mul]
      _ = _ := by simp [hdiag,Matrix.diagonal_mul_diagonal,pow_two]
  rw [criticalSingularHigh_card_eq_gram_roots _ ht,criticalOrthogonal_charpoly_roots hU hU' hG,
    Multiset.filter_map,Multiset.card_map]
  simp only [Function.comp_def,sq_lt_sq₀ ht (hA.eigenvalues_nonneg _)]
  rfl

theorem criticalHilbertCorner_singular_count (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (criticalSingularHigh (criticalHilbertCorner n) t).card =
      (Finset.univ.filter (fun i => t < criticalHilbertEigenvalue n i)).card :=
  criticalSingularHigh_posSemidef_count (criticalHilbertCorner_posSemidef n) ht

end CornerActualScan
end IsingInAField
