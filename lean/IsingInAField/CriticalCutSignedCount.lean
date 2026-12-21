import IsingInAField.CriticalCutCyclicPhase
import IsingInAField.CriticalPhysicalCanonicalModes

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- Independent row and column gauge signs preserve the crossing
singular-value threshold counts, including multiplicities. -/
theorem criticalSignedCross_count {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ ℝ)
    (d : ι → ℝ) (e : κ → ℝ) (hd : ∀ i, (d i)^2=1) (he : ∀ j, (e j)^2=1)
    {t : ℝ} (ht : 0 ≤ t) :
    (criticalSingularHigh (diagonal d * A * diagonal e) t).card =
      (criticalSingularHigh A t).card := by
  let D := diagonal d
  let E := diagonal e
  let G := criticalRightGram A
  let U := (criticalRightGram_posSemidef A).isHermitian.eigenvectorUnitary.val
  let eigs := (criticalRightGram_posSemidef A).isHermitian.eigenvalues
  have hD : D*D=1 := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    have hf : (fun i => d i*d i) = (fun _ => (1 : ℝ)) :=
      funext (fun i => by simpa [pow_two] using hd i)
    rw [hf,Matrix.diagonal_one]
  have hE : E*E=1 := by
    unfold E
    rw [Matrix.diagonal_mul_diagonal]
    have hf : (fun j => e j*e j) = (fun _ => (1 : ℝ)) :=
      funext (fun j => by simpa [pow_two] using he j)
    rw [hf,Matrix.diagonal_one]
  have hstarD : Dᴴ=D := by simp [D]
  have hstarE : star E=E := by simp [E,Matrix.star_eq_conjTranspose]
  have hUE : star U*U=1 := unitary.star_mul_self_of_mem (Subtype.property
    (criticalRightGram_posSemidef A).isHermitian.eigenvectorUnitary)
  have hEU : U*star U=1 := unitary.mul_star_self_of_mem (Subtype.property
    (criticalRightGram_posSemidef A).isHermitian.eigenvectorUnitary)
  have hdiag : star U*G*U=diagonal eigs :=
    (criticalRightGram_posSemidef A).isHermitian.star_mul_self_mul_eq_diagonal
  have hGram : criticalRightGram (D*A*E)=E*G*E := by
    unfold criticalRightGram
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hstarD,← Matrix.star_eq_conjTranspose,hstarE]
    simp only [G,criticalRightGram]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D D (A*E),hD,Matrix.one_mul]
  let V := E*U
  have hVU : V*star V=1 := by
    unfold V
    rw [Matrix.star_mul,hstarE]
    calc
      _ = E*(U*star U)*E := by noncomm_ring
      _ = _ := by rw [hEU,mul_one,hE]
  have hUV : star V*V=1 := Matrix.mul_eq_one_comm.mp hVU
  have hdiag' : star V*criticalRightGram (D*A*E)*V=diagonal eigs := by
    rw [hGram,show star V=star U*E by unfold V; rw [Matrix.star_mul,hstarE]]
    calc
      _ = star U*(E*E)*G*(E*E)*U := by unfold V; noncomm_ring
      _ = _ := by rw [hE,mul_one,mul_one,hdiag]
  change (criticalSingularHigh (D*A*E) t).card = _
  rw [criticalSingularHigh_card_eq_gram_roots _ ht,criticalSingularHigh_card_eq_gram_roots _ ht,
    criticalOrthogonal_charpoly_roots hVU hUV hdiag',criticalOrthogonal_charpoly_roots hEU hUE hdiag]

/-- Translating a cut by arbitrary k commutes with its spectrum,
because the translated crossing block differs by row and column signs. -/
theorem criticalCutCyclic_count {p q : ℕ} (σ : Equiv.Perm (Fin (p+q))) (k : Fin (p+q))
    {t : ℝ} (ht : 0 ≤ t) :
    (criticalSingularHigh
        (criticalReorderedPhaseCross ((criticalCutCyclicShift k).symm.trans σ)) t).card =
      (criticalSingularHigh (criticalReorderedPhaseCross σ) t).card := by
  let d (i : Fin p) := criticalCutCyclicSign k (σ.symm (Fin.castAdd q i))
  let e (j : Fin q) := criticalCutCyclicSign k (σ.symm (Fin.natAdd p j))
  let A := criticalReorderedPhaseCross σ
  have he : criticalReorderedPhaseCross ((criticalCutCyclicShift k).symm.trans σ) =
      diagonal d*A*diagonal e := by
    ext i j
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
    exact criticalPhaseMatrix_cyclic_shift k (σ.symm (Fin.castAdd q i)) (σ.symm (Fin.natAdd p j))
  rw [he]
  exact criticalSignedCross_count A d e
    (fun i => criticalCutCyclicSign_sq _ _) (fun j => criticalCutCyclicSign_sq _ _) ht

end CornerActualScan
end IsingInAField
