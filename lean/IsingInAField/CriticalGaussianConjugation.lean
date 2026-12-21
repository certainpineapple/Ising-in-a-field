import IsingInAField.CriticalMajoranaModeProduct

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- The two outer quadratic generators of the critical transfer. -/
noncomputable def criticalFieldGenerator (n : ℕ) : Matrix (Bits (n+2)) (Bits (n+2)) ℂ :=
  (((criticalSquareCoupling/2 : ℝ) : ℂ) • criticalMajoranaHamiltonian
    (1 : Matrix (Fin (n+2)) (Fin (n+2)) ℂ))

/-- The middle quadratic generator with the physical parity twist. -/
noncomputable def criticalCouplingGenerator (n : ℕ) (anti : Bool) :
    Matrix (Bits (n+2)) (Bits (n+2)) ℂ :=
  (criticalSquareCoupling : ℂ) •
    criticalMajoranaHamiltonian (-criticalMajoranaShift n (criticalMomentumParity anti))

/-- The single quadratic generator H(GO)/2 of the critical Gaussian transfer. -/
noncomputable def criticalDispersionGenerator (n : ℕ) (anti : Bool) :
    Matrix (Bits (n+2)) (Bits (n+2)) ℂ :=
  (1/2 : ℂ) • criticalMajoranaHamiltonian
    ((criticalDispersionMatrix (n+2) anti * criticalPhaseMatrix (n+2) anti).map Complex.ofRealHom)

private theorem criticalConjugations_eq_reflected_mode (n : ℕ) (anti : Bool) (j : Fin (n+2)) :
    let A := criticalFieldGenerator n
    let B := criticalCouplingGenerator n anti
    let C := criticalDispersionGenerator n anti
    let L := NormedSpace.exp ℂ A * NormedSpace.exp ℂ B * NormedSpace.exp ℂ A
    let Linv := NormedSpace.exp ℂ (-A) * NormedSpace.exp ℂ (-B) * NormedSpace.exp ℂ (-A)
    let v := fun i : Fin (n+2) => criticalMomentumRoot anti (criticalMomentumReflection anti j)^i.val
    criticalSandwich L Linv ∘ criticalMajoranaModePair v =
      criticalSandwich (NormedSpace.exp ℂ C) (NormedSpace.exp ℂ (-C)) ∘ criticalMajoranaModePair v := by
  dsimp only
  let k := criticalMomentumReflection anti j
  let z := criticalMomentumRoot anti j
  let v : Fin (n+2) → ℂ := fun i => criticalMomentumRoot anti k ^i.val
  let K := criticalSquareCoupling
  let γ := (criticalModeDispersion (criticalMomentumAngle anti j) : ℂ)
  let u := criticalGridMultiplier anti j
  let S := -criticalMajoranaShift n (criticalMomentumParity anti)
  let M := Complex.ofRealHom.mapMatrix (criticalDispersionMatrix (n+2) anti * criticalPhaseMatrix (n+2) anti)
  have hroot : criticalMomentumRoot anti k = z⁻¹ :=
    (criticalMomentumRoot_reflection anti j).trans (criticalMomentumRoot_conj anti j)
  have hs : star (-z⁻¹) = -z := by
    rw [star_neg,star_inv₀,show star z = z⁻¹ from criticalMomentumRoot_conj anti j,inv_inv]
  have hphase : (-z⁻¹) * star (-z⁻¹) = 1 := by
    rw [hs,neg_mul_neg,inv_mul_cancel₀ (criticalMomentumRoot_ne_zero anti j)]
  have hu : u * star u = 1 := by
    rw [Complex.star_def,Complex.mul_conj,show Complex.normSq u = 1 from
      criticalGridMultiplier_normSq anti j,Complex.ofReal_one]
  have hI (A : Matrix (Fin (n+2)) (Fin (n+2)) ℂ) (he : A = 1) :
      A.mulVec v = (1 * star 1 : ℂ) • v := by rw [he,Matrix.one_mulVec,star_one,mul_one,one_smul]
  have ha := criticalMajoranaModePair_action (1 : Matrix (Fin (n+2)) (Fin (n+2)) ℂ)
    v ((K/2 : ℝ) : ℂ) 1 1 (by simp) (by simp) (hI _ rfl)
  have hShift := criticalNegativeShift_mulVec n anti k
  change S.mulVec v = (-(criticalMomentumRoot anti k)⁻¹) • v ∧
    S.transpose.mulVec v = (-criticalMomentumRoot anti k) • v at hShift
  rw [hroot,inv_inv] at hShift
  have hb := criticalMajoranaModePair_action S v (K : ℂ) 1 (-z⁻¹) hphase
    (by simpa only [one_mul] using hShift.2) (by simpa only [one_mul,hs] using hShift.1)
  have hGO := criticalDispersionPhase_mulVec (L := n+2) (by omega) anti k
  dsimp only at hGO
  simp only [k,criticalGridDispersion_reflection,criticalGridMultiplier_reflection,star_star] at hGO
  have hc := criticalMajoranaModePair_action M v (1/2) γ u hu hGO.2 hGO.1
  have h := criticalSandwich_mode_triple _ _ _ _ _ _ _ ha hb
  rw [criticalModeConjugationMatrix_product anti j] at h
  exact h.trans hc.symm

private theorem criticalMajoranaMode_recovers_generator (L : ℕ) (hL : 0 < L) (anti : Bool)
    (i : Fin L) (b : Bool) :
    let F := criticalMomentumMatrix L anti
    let R := criticalMomentumInverse L anti
    (∑ j : Fin L, R j i • criticalMajoranaMode (fun k => F k j) b) = criticalMajorana (i,b) := by
  dsimp only
  let F := criticalMomentumMatrix L anti
  let R := criticalMomentumInverse L anti
  have hRF : R*F = 1 := by
    unfold R F criticalMomentumInverse
    rw [Matrix.smul_mul,criticalMomentumMatrix_conjTranspose_mul,smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hL.ne'),one_smul]
  have hFR : F*R = 1 := Matrix.mul_eq_one_comm.mp hRF
  have hsum (k : Fin L) : (∑ j, R j i * F k j) = (1 : Matrix (Fin L) (Fin L) ℂ) k i := by
    have he := congrFun (congrFun hFR k) i
    rw [Matrix.mul_apply] at he
    simpa only [mul_comm (R _ i)] using he
  change (∑ j : Fin L, R j i • criticalMajoranaMode (fun k => F k j) b) = _
  simp only [criticalMajoranaMode,Finset.smul_sum,smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul,hsum]
  simp [Matrix.one_apply,ite_smul]

/-- The composed and single exponential actions agree on every original
Majorana, by completeness of the finite momentum modes. -/
theorem criticalMajoranaTransfer_same_conjugation (n : ℕ) (anti : Bool)
    (p : Fin (n+2) × Bool) :
    let A := criticalFieldGenerator n
    let B := criticalCouplingGenerator n anti
    let C := criticalDispersionGenerator n anti
    let L := NormedSpace.exp ℂ A * NormedSpace.exp ℂ B * NormedSpace.exp ℂ A
    let Linv := NormedSpace.exp ℂ (-A) * NormedSpace.exp ℂ (-B) * NormedSpace.exp ℂ (-A)
    L * criticalMajorana p * Linv =
      NormedSpace.exp ℂ C * criticalMajorana p * NormedSpace.exp ℂ (-C) := by
  obtain ⟨i,b⟩ := p
  dsimp only
  let A := criticalFieldGenerator n
  let B := criticalCouplingGenerator n anti
  let C := criticalDispersionGenerator n anti
  let P := criticalSandwich (NormedSpace.exp ℂ A * NormedSpace.exp ℂ B * NormedSpace.exp ℂ A)
    (NormedSpace.exp ℂ (-A) * NormedSpace.exp ℂ (-B) * NormedSpace.exp ℂ (-A))
  let Q := criticalSandwich (NormedSpace.exp ℂ C) (NormedSpace.exp ℂ (-C))
  let F := criticalMomentumMatrix (n+2) anti
  have hmode (j : Fin (n+2)) :
      P (criticalMajoranaMode (fun k => F k j) b) =
        Q (criticalMajoranaMode (fun k => F k j) b) := by
    have h := criticalConjugations_eq_reflected_mode n anti (criticalMomentumReflection anti j)
    dsimp only at h
    rw [criticalMomentumReflection_involutive anti j] at h
    cases b
    · exact congrFun h (0 : Fin 2)
    · exact congrFun h (1 : Fin 2)
  change P (criticalMajorana (i,b)) = Q (criticalMajorana (i,b))
  rw [← criticalMajoranaMode_recovers_generator (n+2) (by omega) anti i b]
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl (fun j _ => congrArg (_ • ·) (hmode j))

end CornerActualScan
end IsingInAField
