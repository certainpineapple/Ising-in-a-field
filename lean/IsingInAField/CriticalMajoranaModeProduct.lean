import IsingInAField.CriticalMajoranaModeAction

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

theorem criticalModeConjugationMatrix_product {L : ℕ} (anti : Bool) (j : Fin L) :
    let K := criticalSquareCoupling
    let z := criticalMomentumRoot anti j
    let γ := (criticalModeDispersion (criticalMomentumAngle anti j) : ℂ)
    let u := criticalGridMultiplier anti j
    let A := criticalModeConjugationMatrix ((K/2 : ℝ) : ℂ) 1 1
    let B := criticalModeConjugationMatrix (K : ℂ) 1 (-z⁻¹)
    A * B * A = criticalModeConjugationMatrix (1/2) γ u := by
  dsimp only
  let K := criticalSquareCoupling
  let θ := criticalMomentumAngle anti j
  let z := criticalMomentumRoot anti j
  let γ := criticalModeDispersion θ
  let u := criticalGridMultiplier anti j
  have hK : (((K/2 : ℝ) : ℂ) * (2 * 1)) = K := by push_cast; ring
  have hK₂ : (K : ℂ) * (2 * 1) = ((2*K : ℝ) : ℂ) := by push_cast; ring
  have hγ : (1/2 : ℂ) * (2 * (γ : ℂ)) = γ := by ring
  have hz : star z = z⁻¹ := criticalMomentumRoot_conj anti j
  have hzu : star (-z⁻¹) = -z := by rw [star_neg,star_inv₀,hz,inv_inv]
  have hA : criticalModeConjugationMatrix (((K/2 : ℝ) : ℂ)) 1 1 =
      !![(Real.cosh K : ℂ), Complex.I*(Real.sinh K : ℂ);
        -Complex.I*(Real.sinh K : ℂ), (Real.cosh K : ℂ)] := by
    unfold criticalModeConjugationMatrix
    rw [hK]
    simp only [star_one,mul_one,Complex.ofReal_cosh,Complex.ofReal_sinh]
  have hB : criticalModeConjugationMatrix (K : ℂ) 1 (-z⁻¹) =
      !![(Real.sqrt 2 : ℂ), -Complex.I*z⁻¹;Complex.I*z,(Real.sqrt 2 : ℂ)] := by
    unfold criticalModeConjugationMatrix
    rw [hK₂,← Complex.ofReal_cosh,← Complex.ofReal_sinh,critical_cosh_two_coupling,
      critical_sinh_two_coupling,hzu]
    simp only [Complex.ofReal_one,mul_one,mul_neg,neg_mul,neg_neg]
  have hC : criticalModeConjugationMatrix (1/2) (γ : ℂ) u =
      !![(Real.cosh γ : ℂ), Complex.I*u*(Real.sinh γ : ℂ);
      -Complex.I*(star u)*(Real.sinh γ : ℂ), (Real.cosh γ : ℂ)] := by
    unfold criticalModeConjugationMatrix
    rw [hγ,← Complex.ofReal_cosh,← Complex.ofReal_sinh]
  change criticalModeConjugationMatrix ((K/2 : ℝ) : ℂ) 1 1 *
      criticalModeConjugationMatrix (K : ℂ) 1 (-z⁻¹) *
      criticalModeConjugationMatrix ((K/2 : ℝ) : ℂ) 1 1 =
    criticalModeConjugationMatrix (1/2) (γ : ℂ) u
  rw [hA,hB,hC]
  have h := criticalMode_product θ
  change (!![(Real.cosh K : ℂ), Complex.I*(Real.sinh K : ℂ);
        -Complex.I*(Real.sinh K : ℂ), (Real.cosh K : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ) *
      !![(Real.sqrt 2 : ℂ), -Complex.I*z⁻¹;Complex.I*z,(Real.sqrt 2 : ℂ)] *
      !![(Real.cosh K : ℂ), Complex.I*(Real.sinh K : ℂ);
        -Complex.I*(Real.sinh K : ℂ), (Real.cosh K : ℂ)] =
      !![(Real.cosh γ : ℂ), Complex.I*criticalModeMultiplier θ*(Real.sinh γ : ℂ);
      -Complex.I*(star (criticalModeMultiplier θ))*(Real.sinh γ : ℂ), (Real.cosh γ : ℂ)] at h
  rw [h]
  by_cases hθ : θ = 0
  · have hs : Real.sinh γ = 0 := by simp [γ,hθ,criticalModeDispersion,Real.arsinh_zero]
    simp [hs]
  · have hu : u = criticalModeMultiplier θ := if_neg hθ
    rw [hu]

end CornerActualScan
end IsingInAField
