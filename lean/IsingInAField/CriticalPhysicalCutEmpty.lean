import IsingInAField.CriticalPhysicalCutRenyi

open Matrix
open scoped BigOperators ComplexOrder

namespace IsingInAField
namespace CornerActualScan

private instance criticalBitsZeroUnique : Unique (Bits 0) where
  default := fun i => Fin.elim0 i
  uniq _ := funext fun i => Fin.elim0 i

private theorem criticalReordered_norm_sq {L : ℕ} (σ : Equiv.Perm (Fin L)) (w : Bits L → ℂ) :
    (∑ j, star (((criticalFermionicReorder σ).mulVec w) j) *
        ((criticalFermionicReorder σ).mulVec w) j) = ∑ j, star (w j)*w j := by
  let U := criticalFermionicReorder σ
  change dotProduct (star (U.mulVec w)) (U.mulVec w) = dotProduct (star w) w
  rw [star_mulVec,dotProduct_mulVec,vecMul_vecMul,criticalFermionicReorder_unitary σ,vecMul_one]

/-- The empty side of a cut has the scalar-one reduced density,
for any normalized vector and any actual fermion reordering. -/
theorem criticalReducedDensity_empty (n : ℕ) (σ : Equiv.Perm (Fin (0+n)))
    (w : Bits (0+n) → ℂ) (hw : ∑ j, star (w j)*w j = 1) :
    criticalReducedDensity (m := 0) (n := n) σ w = 1 := by
  classical
  let x := (criticalFermionicReorder σ).mulVec w
  have hsum : ∑ p : Bits 0 × Bits n, x (Fin.append p.1 p.2) * star (x (Fin.append p.1 p.2)) = 1 := by
    calc
      _ = ∑ j : Bits (0+n), star (x j)*x j := by
        apply Fintype.sum_equiv (Fin.appendEquiv 0 n)
        intro i
        exact mul_comm _ _
      _ = 1 := (criticalReordered_norm_sq σ w).trans hw
  rw [Fintype.sum_prod_type] at hsum
  have hsum' (a : Bits 0) : ∑ b : Bits n, x (Fin.append a b) * star (x (Fin.append a b)) = 1 := by
    simpa only [Fintype.sum_unique] using hsum
  ext a b
  have ha : b=a := Subsingleton.elim _ _
  subst b
  simp only [criticalReducedDensity,Matrix.mul_apply,Matrix.conjTranspose_apply,
    criticalCutCoefficients,Matrix.of_apply,Matrix.one_apply,if_pos rfl]
  exact hsum' a

/-- The empty cut has zero Rényi entropy for a normalized actual row. -/
theorem criticalPhysicalCutRenyi_empty (n : ℕ) (σ : Equiv.Perm (Fin (0+n)))
    (w : Bits (0+n) → ℂ) (hw : ∑ j, star (w j)*w j = 1) (α : ℝ) :
    criticalPhysicalCutRenyi (m := 0) (n := n) σ w α = 0 := by
  let H := (criticalReducedDensity_posSemidef (m := 0) (n := n) σ w).isHermitian
  have hprod := H.det_eq_prod_eigenvalues
  have hd : (criticalReducedDensity (m := 0) (n := n) σ w).det = 1 := by
    rw [criticalReducedDensity_empty n σ w hw,Matrix.det_one]
  rw [hd] at hprod
  have he (i : Bits 0) : H.eigenvalues i = 1 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_one]
    rw [Finset.prod_eq_single i] at hprod
    · exact hprod.symm
    · intro j _ hj
      exact False.elim (hj (Subsingleton.elim _ _))
    · intro hi
      exact False.elim (hi (Finset.mem_univ i))
  change (1-α)⁻¹ * Real.log (∑ j, H.eigenvalues j ^ α) = 0
  simp [he]

end CornerActualScan
end IsingInAField
