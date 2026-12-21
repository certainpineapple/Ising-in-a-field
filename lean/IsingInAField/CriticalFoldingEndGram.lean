import IsingInAField.CriticalSchmidtMatrixOverlap

open Matrix
open scoped BigOperators ComplexOrder
namespace IsingInAField
namespace CornerActualScan

/-- Double copy of one open-chain end, before contracting the horizontal
indices. -/
noncomputable def criticalFoldingEndPair {X J : Type*}
    (U : Matrix X J ℂ) : Matrix (X×X) (J×J) ℂ :=
  Matrix.of fun x j => U x.1 j.1 * star (U x.2 j.2)

/-- Finite Gram identity for the two open virtual coordinates. -/
theorem criticalFoldingEndPair_gram {X J : Type*} [Fintype J]
    (U : Matrix X J ℂ) (a b c d : X) :
    (criticalFoldingEndPair U * (criticalFoldingEndPair U)ᴴ) (a,b) (c,d) =
      (U*Uᴴ) a c * star ((U*Uᴴ) b d) := by
  simp only [criticalFoldingEndPair,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.of_apply,star_sum,StarMul.star_mul,star_star,Finset.sum_mul,Finset.mul_sum]
  let f (i j : J) := U a i * star (U b j) * (U d j * star (U c i))
  change (∑ p : J×J, f p.1 p.2) = _
  rw [Fintype.sum_prod_type']
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Frobenius squared represented as a Gram trace, for any
rectangular end contraction. -/
theorem criticalFolding_frobeniusSq_trace {I J : Type*} [Fintype I] [Fintype J]
    (Y : Matrix I J ℂ) :
    (∑ i, ∑ j, Complex.normSq (Y i j)) = (Matrix.trace (Y*Yᴴ)).re := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [Complex.normSq_apply,Complex.star_def,Complex.mul_re]

/-- Contracting U with both copies of the horizontal tensor gives a
Frobenius mass equal to a trace of the two Gram matrices, with no seam
dimension factor. -/
theorem criticalFolding_end_trace_identity {H X J : Type*} [Fintype H] [Fintype X] [Fintype J]
    (F : Matrix H (X×X) ℂ) (U : Matrix X J ℂ) :
    let P := criticalFoldingEndPair U
    (∑ h, ∑ j, Complex.normSq ((F*P) h j)) =
      (Matrix.trace ((Fᴴ*F)*(P*Pᴴ))).re := by
  dsimp only
  rw [criticalFolding_frobeniusSq_trace,Matrix.conjTranspose_mul]
  congr 1
  let P := criticalFoldingEndPair U
  change Matrix.trace (F*P*(Pᴴ*Fᴴ)) = Matrix.trace ((Fᴴ*F)*(P*Pᴴ))
  calc
    _ = Matrix.trace (F*(P*Pᴴ)*Fᴴ) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.trace_mul_comm _ Fᴴ,← Matrix.mul_assoc]

end CornerActualScan
end IsingInAField
