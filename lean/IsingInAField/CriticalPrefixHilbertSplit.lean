import IsingInAField.CriticalReorderedPhaseSVD
import IsingInAField.CriticalPhasePolynomialRemainder
import IsingInAField.CriticalPhaseRemainderSummable

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- The rectangular Hilbert interaction between distances from a
physical interface. Both distances are zero based. -/
noncomputable def criticalInterfaceHilbert (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j => 1/(Real.pi*((i.val : ℝ)+j.val+1))

noncomputable def criticalPrefixCosecantRemainder (m n : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j =>
    (1/(m+n : ℝ))*criticalCosecantRegularPart (((m : ℝ)+j.val-i.val)/(m+n : ℝ))

/-- For the actual prefix cross block, the two poles are rectangular
Hilbert interactions measured from the two seam endpoints. -/
theorem criticalPrefix_cross_hilbert_split {m n : ℕ} (i : Fin m) (j : Fin n) :
    (criticalReorderedPhaseCross (Equiv.refl (Fin (m+n))) i j : ℂ) =
      ((criticalInterfaceHilbert m n i.rev j + criticalInterfaceHilbert m n i j.rev +
        criticalPrefixCosecantRemainder m n i j : ℝ) : ℂ) +
        ((m+n : ℕ) : ℂ)⁻¹ * ∑ a : Fin (m+n), criticalPhaseGridRemainder a *
          fourier ((i.val : ℤ)-(m+j.val : ℕ))
            (criticalMomentumAngle true a : AddCircle (2*Real.pi)) := by
  let I := Fin.castAdd n i
  let J := Fin.natAdd m j
  have hne : I ≠ J := by
    intro h
    have hh := congrArg (Fin.val : Fin (m+n) → ℕ) h
    change i.val = m+j.val at hh
    have := i.isLt
    omega
  have hL : (0 : ℝ) < ((m+n : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < m+n by have := i.isLt; omega)
  have hM : criticalReorderedPhaseCross (Equiv.refl (Fin (m+n))) i j =
      criticalPhaseMatrix (m+n) true I J := by
    rfl
  rw [hM,criticalPhaseMatrix_entry_split I J hne]
  have hi₀ : (i.rev.val : ℝ)+j.val+1 = (m : ℝ)+j.val-i.val := by
    have hh : i.rev.val+i.val+1 = m := by rw [Fin.val_rev]; have := i.isLt; omega
    exact_mod_cast show (i.rev.val : ℝ)+j.val+1 = (m : ℝ)+j.val-i.val by
      exact by linarith [show (i.rev.val : ℝ)+i.val+1 = m by exact_mod_cast hh]
  have hj₀ : (i.val : ℝ)+j.rev.val+1 = (m+n : ℝ)-((m : ℝ)+j.val-i.val) := by
    have hh : j.rev.val+j.val+1 = n := by rw [Fin.val_rev]; have := j.isLt; omega
    linarith [show (j.rev.val : ℝ)+j.val+1 = n by exact_mod_cast hh]
  have hsin : Real.sin (((I.val : ℝ)-J.val)*Real.pi/((m+n : ℕ) : ℝ)) =
      -Real.sin (Real.pi*((m : ℝ)+j.val-i.val)/(m+n : ℝ)) := by
    rw [← Real.sin_neg]
    congr 1
    dsimp [I,J]
    push_cast
    ring
  simp only [hsin,Complex.ofReal_neg,mul_neg,inv_neg,neg_neg,criticalInterfaceHilbert,
    criticalPrefixCosecantRemainder,Matrix.of_apply,hi₀,hj₀]
  congr 1
  · have hs := criticalCosecant_distance_split (d := (m : ℝ)+j.val-i.val) hL
    push_cast at hs
    rw [← hs]
    push_cast
    simp [one_div]

end CornerActualScan
end IsingInAField
