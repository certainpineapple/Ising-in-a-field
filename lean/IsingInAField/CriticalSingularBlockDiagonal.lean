import IsingInAField.CriticalSingularBlockCount
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Block

open Matrix Polynomial

namespace IsingInAField
namespace CornerActualScan

/-- Singular count of a finite indexed block diagonal, with every
block contributing its singular values with multiplicity. -/
theorem criticalSingularHigh_blockDiagonal {ι κ β : Type*}
    [Fintype ι] [Fintype κ] [Fintype β] [DecidableEq κ] [DecidableEq β]
    (A : β → Matrix ι κ ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (criticalSingularHigh (Matrix.blockDiagonal A) t).card =
      ∑ b, (criticalSingularHigh (A b) t).card := by
  classical
  let G (b : β) := criticalRightGram (A b)
  let hG (b : β) := (criticalRightGram_posSemidef (A b)).isHermitian
  let U (b : β) : Matrix κ κ ℝ := (hG b).eigenvectorUnitary
  let W := Matrix.blockDiagonal U
  let e (i : κ × β) := (hG i.2).eigenvalues i.1
  have hGram : criticalRightGram (Matrix.blockDiagonal A) = Matrix.blockDiagonal G := by
    simp only [criticalRightGram,G,Matrix.blockDiagonal_conjTranspose,Matrix.blockDiagonal_mul]
  have hW₀ : W*star W=1 := by
    unfold W
    rw [Matrix.star_eq_conjTranspose,Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul]
    have h (b : β) : U b*(U b).conjTranspose = 1 := unitary.coe_mul_star_self _
    simp only [h]
    exact Matrix.blockDiagonal_one
  have hW₁ : star W*W=1 := Matrix.mul_eq_one_comm.mp hW₀
  have hdiag : star W*criticalRightGram (Matrix.blockDiagonal A)*W = diagonal e := by
    rw [hGram]
    unfold W
    rw [Matrix.star_eq_conjTranspose,Matrix.blockDiagonal_conjTranspose,← Matrix.blockDiagonal_mul,
      ← Matrix.blockDiagonal_mul]
    have hh (b : β) : (U b).conjTranspose*G b*U b = diagonal (hG b).eigenvalues := by
      simpa only [← Matrix.star_eq_conjTranspose,RCLike.ofReal_real_eq_id,Function.id_comp,U,G] using
        (hG b).star_mul_self_mul_eq_diagonal
    simp only [hh]
    ext ⟨i,a⟩ ⟨j,b⟩
    by_cases hab : a=b
    · subst b
      by_cases hij : i=j <;> simp [Matrix.blockDiagonal_apply,Matrix.diagonal_apply,hij,e]
    · simp [Matrix.blockDiagonal_apply,Matrix.diagonal_apply,hab,e]
  rw [criticalSingularHigh_card_eq_gram_roots _ ht,criticalOrthogonal_charpoly_roots hW₀ hW₁ hdiag]
  simp_rw [criticalSingularHigh_card_eq_gram_roots _ ht,criticalHermitian_charpoly_roots (hG _)]
  simp only [Multiset.filter_map,Multiset.card_map,Function.comp_def,e]
  change (Finset.univ.filter (fun i : κ × β => t^2 < (hG i.2).eigenvalues i.1)).card = _
  classical
  convert Fintype.sum_prod_type_right (f := fun i : κ × β =>
    if t^2 < (hG i.2).eigenvalues i.1 then (1 : ℕ) else 0) using 1 <;>
    simp [Finset.sum_boole]
  rfl

end CornerActualScan
end IsingInAField
