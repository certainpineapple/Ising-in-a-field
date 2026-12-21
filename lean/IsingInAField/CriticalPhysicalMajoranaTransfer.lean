import IsingInAField.CriticalMajoranaSectorExp

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem critical_mapMatrix_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℝ) (A : Matrix ι ι ℝ) :
    Complex.ofRealHom.mapMatrix (t • A) = (t : ℂ) • Complex.ofRealHom.mapMatrix A := by
  ext i j
  simp only [RingHom.mapMatrix_apply,Matrix.map_apply,Matrix.smul_apply,smul_eq_mul,map_mul]
  rfl

private theorem critical_mapMatrix_exp {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    Complex.ofRealHom.mapMatrix (NormedSpace.exp ℝ A) =
      NormedSpace.exp ℂ (Complex.ofRealHom.mapMatrix A) := by
  letI : SeminormedRing (Matrix ι ι ℝ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix ι ι ℝ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix ι ι ℝ) := Matrix.linftyOpNormedAlgebra
  letI : SeminormedRing (Matrix ι ι ℂ) := Matrix.linftyOpSemiNormedRing
  letI : NormedRing (Matrix ι ι ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℝ (Matrix ι ι ℂ) := Matrix.linftyOpNormedAlgebra
  have h : Continuous (Complex.ofRealHom.mapMatrix : Matrix ι ι ℝ →+* Matrix ι ι ℂ) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))
  simpa only [NormedSpace.exp_eq_exp ℝ ℂ (Matrix ι ι ℂ)] using
    (NormedSpace.map_exp ℝ _ h A)

/-- The physical critical transfer in the local orthonormal basis used
for the Majorana formulas. -/
noncomputable def criticalPeriodicRotatedTransfer (L : ℕ) : Matrix (Bits L) (Bits L) ℝ :=
  let q := Real.exp (-2*criticalSquareCoupling)
  let U := cornerBitTensor (fun _ : Fin L => criticalBitRotation q)
  U.transpose * criticalPeriodicTransfer L q * U

private theorem criticalPeriodicRotatedTransfer_pauli (L : ℕ) :
    let K := criticalSquareCoupling
    let A : Matrix (Bits L) (Bits L) ℝ := NormedSpace.exp ℝ ((K/2) • ∑ j : Fin L, criticalZSite j)
    let B : Matrix (Bits L) (Bits L) ℝ := NormedSpace.exp ℝ
      (K • ∑ j : Fin L, criticalXSite j * criticalXSite (criticalPeriodicSuccessor j))
    criticalPeriodicRotatedTransfer L = (Real.exp (-K) / Real.cosh K)^L • (A * B * A) := by
  dsimp only
  obtain ⟨hU,hT⟩ := criticalPeriodicTransfer_eq_pauli L
  unfold criticalPeriodicRotatedTransfer
  dsimp only at hU hT ⊢
  rw [hT]
  set U : Matrix (Bits L) (Bits L) ℝ := cornerBitTensor (fun _ : Fin L =>
    criticalBitRotation (Real.exp (-2*criticalSquareCoupling)))
  let K := criticalSquareCoupling
  let A : Matrix (Bits L) (Bits L) ℝ :=
    NormedSpace.exp ℝ ((K/2) • ∑ j : Fin L, criticalZSite j)
  let B : Matrix (Bits L) (Bits L) ℝ := NormedSpace.exp ℝ
    (K • ∑ j : Fin L, criticalXSite j * criticalXSite (criticalPeriodicSuccessor j))
  let M := (Real.exp (-K) / Real.cosh K)^L • (A * B * A)
  change U.transpose * (U * M * U.transpose) * U = M
  calc
    _ = (U.transpose * U) * M * (U.transpose * U) := by simp only [Matrix.mul_assoc]
    _ = M := by rw [hU,one_mul,mul_one]

/-- The actual physical periodic transfer in a parity sector is the
three-exponential Majorana transfer times the exact scalar. -/
theorem criticalPeriodicRotatedTransfer_eq_Majorana_on_sector (n : ℕ) (η : ℂ)
    (E : Matrix (Bits (n+2)) (Bits (n+2)) ℂ) (hE : E * criticalSpinParity (n+2) = η • E) :
    let K := criticalSquareCoupling
    let H₁ := criticalMajoranaHamiltonian (1 : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    let H₂ := criticalMajoranaHamiltonian (-criticalMajoranaShift n η)
    let A := NormedSpace.exp ℂ (((K/2 : ℝ) : ℂ) • H₁)
    let B := NormedSpace.exp ℂ ((K : ℂ) • H₂)
    E * Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer (n+2)) =
      (((Real.exp (-K) / Real.cosh K)^ (n+2) : ℝ) : ℂ) • (E * (A * B * A)) := by
  dsimp only
  rw [criticalPeriodicRotatedTransfer_pauli]
  simp only [critical_mapMatrix_smul,map_mul,critical_mapMatrix_exp,map_sum]
  rw [Matrix.mul_smul]
  apply congrArg (_ • ·)
  exact criticalPauliProduct_eq_Majorana_on_sector n η _ _ E hE

end CornerActualScan
end IsingInAField
