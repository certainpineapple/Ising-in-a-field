import IsingInAField.CriticalHermitianTrialMoments

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- Coordinate weights really are overlaps with normalized physical
Hermitian eigenvectors, with the correct complex conjugation. -/
theorem criticalHermitianWeights_eq_overlap {B : Type*} [Fintype B] [DecidableEq B]
    {M : Matrix B B ℂ} (hM : M.IsHermitian) (ψ : B → ℂ) (i : B) :
    criticalHermitianWeights hM ψ i =
      Complex.normSq (∑ j, star ((hM.eigenvectorBasis i) j)*ψ j) := by
  unfold criticalHermitianWeights
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,Matrix.IsHermitian.eigenvectorUnitary_apply]
  rfl

/-- Changing the phase of a unit leading vector leaves the squared
overlap unchanged.  The outer-projector condition is phase-free and
is the representation available in the E23 physical spectrum. -/
theorem criticalSquaredOverlap_eq_of_outer {B : Type*} [Fintype B]
    (v w ψ : B → ℂ)
    (h : vecMulVec v (fun i => star (v i)) = vecMulVec w (fun i => star (w i))) :
    Complex.normSq (∑ i, star (v i)*ψ i) =
      Complex.normSq (∑ i, star (w i)*ψ i) := by
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_conj_mul_self,← Complex.star_def]
  simp only [star_sum,StarMul.star_mul,star_star,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have hij := congrFun (congrFun h j) i
  change v j * star (v i) = w j * star (w i) at hij
  calc
    _ = star (ψ j)*(v j*star (v i))*ψ i := by ring
    _ = _ := by rw [hij]; ring

end CornerActualScan
end IsingInAField
