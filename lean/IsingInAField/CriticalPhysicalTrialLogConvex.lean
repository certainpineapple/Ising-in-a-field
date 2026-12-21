import IsingInAField.CriticalHermitianTrialMoments
import IsingInAField.CriticalAlternatingColumn

open Matrix
open scoped ComplexOrder

namespace IsingInAField
namespace CornerActualScan

/-- Complexification of the manuscript's real positive transfer,
with its original V diagonal Vᵀ factorization retained. -/
theorem criticalPeriodicTransfer_complex_posSemidef (L : ℕ) (q : ℝ) (hq : 0 ≤ q) :
    ((criticalPeriodicTransfer L q).map Complex.ofRealHom).PosSemidef := by
  let W := cornerBasisMatrix L q (Real.sqrt (1-q^2))
  let J := W.map Complex.ofRealHom
  let d (a : Bits L) : ℂ := criticalPeriodicRowWeight L q a
  have hd (a : Bits L) : 0 ≤ d a := by
    change (0 : ℂ) ≤ (criticalPeriodicRowWeight L q a : ℂ)
    rw [Complex.zero_le_real]
    unfold criticalPeriodicRowWeight
    apply Finset.prod_nonneg
    intro i _
    unfold cornerSpinBond
    split_ifs <;> positivity
  have hJ : W.transpose.map Complex.ofRealHom = Jᴴ := by
    ext a b
    simp [J,Matrix.transpose_apply,Matrix.conjTranspose_apply,Complex.star_def]
  have hd' : (diagonal (criticalPeriodicRowWeight L q)).map Complex.ofRealHom = diagonal d := by
    rw [Matrix.diagonal_map]
    · rfl
    · simp
  have hD := Matrix.posSemidef_diagonal_iff.mpr hd
  have hM : (criticalPeriodicTransfer L q).map Complex.ofRealHom = J*diagonal d*Jᴴ := by
    unfold criticalPeriodicTransfer
    change (W * diagonal (criticalPeriodicRowWeight L q) * W.transpose).map Complex.ofRealHom = _
    rw [Matrix.map_mul,Matrix.map_mul,hd',hJ]
  rw [hM]
  exact hD.mul_mul_conjTranspose_same J

/-- Log-convexity of the actual positive-width, even-row trial moments
for the zero-field periodic transfer. -/
theorem criticalAlternatingTrialMoment_logConvex {D : ℕ} (q : ℝ) (hq : 0 ≤ q)
    (A : Bool → Matrix (Fin D) (Fin D) ℂ) (k j : ℕ) :
    let T := (criticalPeriodicTransfer (2*(k+1)) q).map Complex.ofRealHom
    let ψ := criticalAlternatingTrial A (k+1)
    let m (j : ℕ) := (∑ i, star (ψ i)*(T^j).mulVec ψ i).re
    (m (j+1))^2 ≤ m j*m (j+2) :=
  criticalPositiveHermitianMoment_logConvex
    (criticalPeriodicTransfer_complex_posSemidef (2*(k+1)) q hq) _ j

end CornerActualScan
end IsingInAField
