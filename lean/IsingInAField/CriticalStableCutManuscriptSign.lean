import IsingInAField.CriticalStableCutCrossInversions

open Matrix
open scoped BigOperators
namespace IsingInAField
namespace CornerActualScan

/-- Binary incidence matrix of a stable bipartition in the original
linear site order. Rows index the chosen sites and columns the complement. -/
def criticalStableCutBinaryMatrix {p q : ℕ} (σ : Equiv.Perm (Fin (p+q))) :
    Matrix (Fin p) (Fin q) (ZMod 2) :=
  Matrix.of fun i j =>
    if σ.symm (Fin.natAdd p j) < σ.symm (Fin.castAdd q i) then 1 else 0

/-- E23 L121: the nonzero entry of the actual Fock-basis reordering is
the sign character with exponent x^T B y over F₂, with B_{ij}=1_{j<i}
in old physical coordinates. -/
theorem criticalStableCut_manuscript_sign {p q : ℕ}
    (σ : Equiv.Perm (Fin (p+q))) (h : criticalStableCut σ) (a : Bits p) (b : Bits q) :
    let x : Fin p → ZMod 2 := fun i => if a i then 1 else 0
    let y : Fin q → ZMod 2 := fun j => if b j then 1 else 0
    let B := criticalStableCutBinaryMatrix σ
    criticalFermionicReorder σ (Fin.append a b)
      ((criticalReorderedBits σ).symm (Fin.append a b)) =
      (-1 : ℂ)^(dotProduct x (B.mulVec y)).val := by
  dsimp only
  rw [show criticalFermionicReorder σ (Fin.append a b)
      ((criticalReorderedBits σ).symm (Fin.append a b)) =
      (-1 : ℂ)^criticalOccupiedInversions σ
        ((criticalReorderedBits σ).symm (Fin.append a b)) by
      simp [criticalFermionicReorder]]
  rw [criticalOccupationSign_pow_modTwo,criticalStableCut_cross_inversionParity σ h]
  congr 2
  simp only [dotProduct,Matrix.mulVec,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hji : σ.symm (Fin.natAdd p j) < σ.symm (Fin.castAdd q i) <;>
    simp [criticalStableCutBinaryMatrix,hji]

end CornerActualScan
end IsingInAField
