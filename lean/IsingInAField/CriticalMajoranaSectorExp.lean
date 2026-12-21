import IsingInAField.CriticalMajoranaConjugation

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem criticalSpinParity_commutes_bilinear {L : ℕ} (p q : Fin L × Bool) :
    Commute (criticalSpinParity L) (criticalMajorana p * criticalMajorana q) := by
  change criticalSpinParity L * (criticalMajorana p * criticalMajorana q) =
    (criticalMajorana p * criticalMajorana q) * criticalSpinParity L
  rw [← Matrix.mul_assoc,criticalSpinParity_majorana_anticommutes p,Matrix.neg_mul,
    Matrix.mul_assoc,criticalSpinParity_majorana_anticommutes q,Matrix.mul_neg,neg_neg,
    ← Matrix.mul_assoc]

theorem criticalSpinParity_commutes_Hamiltonian {L : ℕ} (M : Matrix (Fin L) (Fin L) ℂ) :
    Commute (criticalSpinParity L) (criticalMajoranaHamiltonian M) := by
  unfold criticalMajoranaHamiltonian
  apply Commute.smul_right
  apply Commute.sum_right
  intro j _
  apply Commute.sum_right
  intro k _
  exact (criticalSpinParity_commutes_bilinear (j,false) (k,true)).smul_right (M j k)

private theorem matrix_mul_left_sector {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P E B : Matrix ι ι ℂ} {η : ℂ} (hE : E * P = η • E) (hB : Commute P B) :
    E * B * P = η • (E * B) := by
  rw [Matrix.mul_assoc,← hB.eq,← Matrix.mul_assoc,hE,Matrix.smul_mul]

private theorem matrix_exp_eq_on_sector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P A B : Matrix ι ι ℂ) (η : ℂ) (hB : Commute P B)
    (hAB : ∀ E, E * P = η • E → E * A = E * B)
    (E : Matrix ι ι ℂ) (hE : E * P = η • E) :
    E * NormedSpace.exp ℂ A = E * NormedSpace.exp ℂ B := by
  have hPow (k : ℕ) (F : Matrix ι ι ℂ) (hF : F * P = η • F) :
      F * A^k = F * B^k := by
    induction k generalizing F with
    | zero => simp
    | succ k ih =>
      rw [pow_succ' A,pow_succ' B,← Matrix.mul_assoc,← Matrix.mul_assoc,hAB F hF]
      exact ih (F*B) (matrix_mul_left_sector hF hB)
  letI : SeminormedRing (Matrix ι ι ℂ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  simp only [NormedSpace.exp_eq_tsum]
  rw [← (NormedSpace.expSeries_summable' (𝕂 := ℂ) A).tsum_mul_left E,
    ← (NormedSpace.expSeries_summable' (𝕂 := ℂ) B).tsum_mul_left E]
  apply tsum_congr
  intro k
  rw [Matrix.mul_smul,Matrix.mul_smul,hPow k E hE]

/-- After restriction to parity η, the exact complex Pauli transfer
product agrees with the three quadratic Majorana exponentials. -/
theorem criticalPauliProduct_eq_Majorana_on_sector (n : ℕ) (η t w : ℂ)
    (E : Matrix (Bits (n+2)) (Bits (n+2)) ℂ) (hE : E * criticalSpinParity (n+2) = η • E) :
    let A := ∑ j : Fin (n+2), (criticalZSite j).map Complex.ofRealHom
    let B := ∑ j : Fin (n+2),
      (criticalXSite j).map Complex.ofRealHom *
        (criticalXSite (criticalPeriodicSuccessor j)).map Complex.ofRealHom
    let H₁ := criticalMajoranaHamiltonian (1 : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    let H₂ := criticalMajoranaHamiltonian (-criticalMajoranaShift n η)
    E * (NormedSpace.exp ℂ (t • A) * NormedSpace.exp ℂ (w • B) *
      NormedSpace.exp ℂ (t • A)) =
    E * (NormedSpace.exp ℂ (t • H₁) * NormedSpace.exp ℂ (w • H₂) *
      NormedSpace.exp ℂ (t • H₁)) := by
  dsimp only
  rw [← criticalMajoranaHamiltonian_one]
  let H₁ := criticalMajoranaHamiltonian (1 : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
  let H₂ := criticalMajoranaHamiltonian (-criticalMajoranaShift n η)
  let B := ∑ j : Fin (n+2), (criticalXSite j).map Complex.ofRealHom *
    (criticalXSite (criticalPeriodicSuccessor j)).map Complex.ofRealHom
  let V := NormedSpace.exp ℂ (t • H₁)
  have hV : Commute (criticalSpinParity (n+2)) V :=
    ((criticalSpinParity_commutes_Hamiltonian _).smul_right t).exp_right ℂ
  have hH : Commute (criticalSpinParity (n+2)) (w • H₂) :=
    (criticalSpinParity_commutes_Hamiltonian _).smul_right w
  have hAB (F : Matrix (Bits (n+2)) (Bits (n+2)) ℂ)
      (hF : F * criticalSpinParity (n+2) = η • F) :
      F * (w • B) = F * (w • H₂) := by
    simp only [Matrix.mul_smul]
    exact congrArg (w • ·) (criticalMajoranaHamiltonian_shift_on_sector n η F hF).symm
  have h := matrix_exp_eq_on_sector _ _ _ η hH hAB (E * V) (matrix_mul_left_sector hE hV)
  change E * (V * NormedSpace.exp ℂ (w • B) * V) =
    E * (V * NormedSpace.exp ℂ (w • H₂) * V)
  rw [← Matrix.mul_assoc E,← Matrix.mul_assoc E,← Matrix.mul_assoc E,← Matrix.mul_assoc E,h]

end CornerActualScan
end IsingInAField
