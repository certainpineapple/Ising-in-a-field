import IsingInAField.CriticalModeDispersion
import Mathlib.Data.Matrix.Notation

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem critical_mode_block_expand (c s r x y : ℝ) :
    (!![(c : ℂ), Complex.I * (s : ℂ); -Complex.I * (s : ℂ), (c : ℂ)] :
          Matrix (Fin 2) (Fin 2) ℂ) *
      !![(r : ℂ), -Complex.I * ((x : ℂ) - Complex.I * (y : ℂ));
         Complex.I * ((x : ℂ) + Complex.I * (y : ℂ)), (r : ℂ)] *
      !![(c : ℂ), Complex.I * (s : ℂ); -Complex.I * (s : ℂ), (c : ℂ)] =
    !![((r*(c^2+s^2)-2*c*s*x : ℝ) : ℂ),
         Complex.I * ((2*r*c*s-(c^2+s^2)*x : ℝ) : ℂ) - ((c^2-s^2)*y : ℝ);
       -Complex.I * ((2*r*c*s-(c^2+s^2)*x : ℝ) : ℂ) - ((c^2-s^2)*y : ℝ),
         ((r*(c^2+s^2)-2*c*s*x : ℝ) : ℂ)] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;>
    apply Complex.ext <;>
    simp only [pow_two] <;>
    simp [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
      Complex.sub_re,Complex.sub_im] <;> ring

/-- The exact two-flavor conjugation matrix on a momentum mode. The factor
with exp(-iθ) is the eigenvalue of the actual twisted shift. -/
theorem criticalMode_product (θ : ℝ) :
    let K := criticalSquareCoupling
    let c := (Real.cosh K : ℂ)
    let s := (Real.sinh K : ℂ)
    let r := (Real.sqrt 2 : ℂ)
    let z := Complex.exp ((θ : ℂ) * Complex.I)
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      !![c,Complex.I*s;-Complex.I*s,c]
    let B : Matrix (Fin 2) (Fin 2) ℂ :=
      !![r,-Complex.I*z⁻¹;Complex.I*z,r]
    let u := criticalModeMultiplier θ
    let γ := criticalModeDispersion θ
    A * B * A = !![(Real.cosh γ : ℂ), Complex.I*u*(Real.sinh γ : ℂ);
      -Complex.I*(star u)*(Real.sinh γ : ℂ), (Real.cosh γ : ℂ)] := by
  dsimp only
  let K := criticalSquareCoupling
  let c := Real.cosh K
  let s := Real.sinh K
  let r := Real.sqrt 2
  have hcs : c^2+s^2 = r := by
    rw [← Real.cosh_two_mul]
    exact critical_cosh_two_coupling
  have hss : 2*c*s = 1 := by
    rw [mul_right_comm,← Real.sinh_two_mul]
    exact critical_sinh_two_coupling
  have hdiff : c^2-s^2 = 1 := Real.cosh_sq_sub_sinh_sq K
  have hr : r*r = 2 := by rw [← pow_two,Real.sq_sqrt (by norm_num)]
  have hssr : 2*r*c*s = r := by rw [mul_right_comm 2 r c,mul_right_comm _ r s,hss,one_mul]
  have hz : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
    rw [Complex.exp_mul_I]
    simp [mul_comm Complex.I]
  have hzi : (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ =
      (Real.cos θ : ℂ) - Complex.I * (Real.sin θ : ℂ) := by
    rw [← Complex.exp_neg,← neg_mul,Complex.exp_mul_I]
    simp [sub_eq_add_neg,mul_comm Complex.I]
  rw [hzi,hz,critical_mode_block_expand]
  change !![((r*(c^2+s^2)-2*c*s*Real.cos θ : ℝ) : ℂ),
      Complex.I * ((2*r*c*s-(c^2+s^2)*Real.cos θ : ℝ) : ℂ) -
        ((c^2-s^2)*Real.sin θ : ℝ);
      -Complex.I * ((2*r*c*s-(c^2+s^2)*Real.cos θ : ℝ) : ℂ) -
        ((c^2-s^2)*Real.sin θ : ℝ),
      ((r*(c^2+s^2)-2*c*s*Real.cos θ : ℝ) : ℂ)] = _
  rw [hcs,hssr,hss,hdiff,hr,one_mul,one_mul,criticalModeDispersion_cosh]
  have hupper := criticalModeMultiplier_sinh θ
  have hupper' : Complex.I * (criticalModeMultiplier θ * (Real.sinh (criticalModeDispersion θ) : ℂ)) =
      Complex.I * ((r- r * Real.cos θ : ℝ) : ℂ) - (Real.sin θ : ℂ) := by
    rw [hupper]
    simp only [Complex.ofReal_sub,Complex.ofReal_mul]
    linear_combination (Real.sin θ : ℂ) * Complex.I_mul_I
  have hlower' :
      -Complex.I * ((star (criticalModeMultiplier θ)) *
          (Real.sinh (criticalModeDispersion θ) : ℂ)) =
      -Complex.I * ((r - r * Real.cos θ : ℝ) : ℂ) - (Real.sin θ : ℂ) := by
    simpa only [map_mul,map_sub,Complex.conj_I,Complex.conj_ofReal,← Complex.star_def]
      using congrArg (starRingEnd ℂ) hupper'
  simp only [← mul_assoc] at hupper' hlower'
  rw [hupper',hlower']

end CornerActualScan
end IsingInAField
