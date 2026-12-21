import IsingInAField.CriticalHilbertWindowMoment
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Matrix MeasureTheory Set
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- The componentwise exponential maps the logarithmic window to the
physical positive integration box. -/
noncomputable def criticalHilbertExpBox {ι : Type*} (a : ℝ) (z : ι → ℝ) (i : ι) : ℝ :=
  a*Real.exp (z i)

theorem criticalHilbertExpBox_image {ι : Type*} {a : ℝ} (ha : 0 < a) (T : ℝ) :
    criticalHilbertExpBox (ι := ι) a '' (Set.univ.pi fun _ => Icc 0 T) =
      Set.univ.pi (fun _ => Icc a (a*Real.exp T)) := by
  ext x
  simp only [Set.mem_image, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · rintro ⟨z,hz,rfl⟩ i
    change a ≤ a*Real.exp (z i) ∧ a*Real.exp (z i) ≤ a*Real.exp T
    exact ⟨le_mul_of_one_le_right ha.le (Real.one_le_exp_iff.mpr (hz i).1),
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hz i).2) ha.le⟩
  · intro hx
    let z (i : ι) := Real.log (x i/a)
    have hp (i : ι) : 0 < x i/a := div_pos (ha.trans_le (hx i).1) ha
    refine ⟨z, fun i => ⟨Real.log_nonneg ((one_le_div ha).mpr (hx i).1), ?_⟩, ?_⟩
    · apply Real.exp_le_exp.mp
      rw [Real.exp_log (hp i)]
      exact (div_le_iff₀ ha).mpr (by simpa [mul_comm] using (hx i).2)
    · funext i
      change a*Real.exp (z i) = x i
      rw [Real.exp_log (hp i)]
      field_simp

theorem criticalHilbertExpBox_injective {ι : Type*} {a : ℝ} (ha : 0 < a) :
    Function.Injective (criticalHilbertExpBox (ι := ι) a) := by
  intro x y h
  funext i
  exact Real.exp_injective (mul_left_cancel₀ ha.ne' (congrFun h i))

noncomputable def criticalHilbertExpBox_derivative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ℝ) (z : ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  (Matrix.toLin' (diagonal (criticalHilbertExpBox a z))).toContinuousLinearMap

theorem criticalHilbertExpBox_hasFDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ℝ) (z : ι → ℝ) :
    HasFDerivAt (criticalHilbertExpBox a) (criticalHilbertExpBox_derivative a z) z := by
  apply hasFDerivAt_pi''
  intro i
  have h₁ : HasDerivAt (fun t : ℝ => a*Real.exp t) (a*Real.exp (z i)) (z i) :=
    (Real.hasDerivAt_exp (z i)).const_mul a
  have h₂ : HasFDerivAt (fun x : ι → ℝ => x i) (ContinuousLinearMap.proj (R := ℝ) i) z :=
    hasFDerivAt_apply i z
  convert h₁.comp_hasFDerivAt z h₂ using 1
  ext x
  simp [criticalHilbertExpBox_derivative,criticalHilbertExpBox,Matrix.toLin'_apply',
    Matrix.mulVecLin_apply,Matrix.mulVec_diagonal,mul_assoc,mul_comm,mul_left_comm]

theorem criticalHilbertExpBox_det {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ℝ) (z : ι → ℝ) :
    (criticalHilbertExpBox_derivative a z).det = ∏ i, criticalHilbertExpBox a z i := by
  change LinearMap.det (Matrix.toLin' (diagonal (criticalHilbertExpBox a z))) = _
  rw [← LinearMap.det_toMatrix',LinearMap.toMatrix'_toLin',Matrix.det_diagonal]

/-- Componentwise exponential substitution with the explicit Jacobian. -/
theorem criticalHilbertExpBox_integral {ι : Type*} [Fintype ι] [DecidableEq ι] {a : ℝ}
    (ha : 0 < a) (T : ℝ) (f : (ι → ℝ) → ℝ) :
    (∫ x in Set.univ.pi (fun _ => Icc a (a*Real.exp T)), f x) =
      ∫ z in Set.univ.pi (fun _ => Icc 0 T),
        (∏ i, criticalHilbertExpBox a z i)*f (criticalHilbertExpBox a z) := by
  let V := Set.univ.pi (fun _ : ι => Icc (0 : ℝ) T)
  have hV : MeasurableSet V := (isCompact_univ_pi fun _ => isCompact_Icc).isClosed.measurableSet
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume hV
    (fun z _ => (criticalHilbertExpBox_hasFDerivAt a z).hasFDerivWithinAt)
    (criticalHilbertExpBox_injective ha).injOn f
  rw [criticalHilbertExpBox_image ha] at h
  rw [h]
  apply setIntegral_congr_fun hV
  intro z _
  dsimp only
  have hp : 0 ≤ ∏ i, criticalHilbertExpBox a z i :=
    Finset.prod_nonneg fun i _ => mul_nonneg ha.le (Real.exp_pos _).le
  rw [criticalHilbertExpBox_det,abs_of_nonneg hp,smul_eq_mul]

end CornerActualScan
end IsingInAField
