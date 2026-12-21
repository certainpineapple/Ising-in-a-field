import IsingInAField.CriticalMomentumReflection

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- Inverse Fourier matrix, using the normalization FᴴF=L I. -/
noncomputable def criticalMomentumInverse (L : ℕ) (antiperiodic : Bool) :
    Matrix (Fin L) (Fin L) ℂ :=
  (L : ℂ)⁻¹ • (criticalMomentumMatrix L antiperiodic).conjTranspose

private theorem criticalMomentumInverse_mul (L : ℕ) (hL : 0 < L) (antiperiodic : Bool) :
    criticalMomentumInverse L antiperiodic * criticalMomentumMatrix L antiperiodic = 1 := by
  rw [criticalMomentumInverse,Matrix.smul_mul,criticalMomentumMatrix_conjTranspose_mul,
    smul_smul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hL.ne'),one_smul]

private theorem criticalMomentumMatrix_mul_inverse (L : ℕ) (hL : 0 < L) (antiperiodic : Bool) :
    criticalMomentumMatrix L antiperiodic * criticalMomentumInverse L antiperiodic = 1 :=
  Matrix.mul_eq_one_comm.mp (criticalMomentumInverse_mul L hL antiperiodic)

/-- The Fourier multiplier with a possibly different value at each finite
periodic or antiperiodic momentum. -/
noncomputable def criticalMomentumOperator {L : ℕ} (antiperiodic : Bool) (d : Fin L → ℂ) :
    Matrix (Fin L) (Fin L) ℂ :=
  criticalMomentumMatrix L antiperiodic * diagonal d * criticalMomentumInverse L antiperiodic

theorem criticalMomentumOperator_mul_basis {L : ℕ} (hL : 0 < L)
    (antiperiodic : Bool) (d : Fin L → ℂ) :
    criticalMomentumOperator antiperiodic d * criticalMomentumMatrix L antiperiodic =
      criticalMomentumMatrix L antiperiodic * diagonal d := by
  rw [criticalMomentumOperator,Matrix.mul_assoc,criticalMomentumInverse_mul L hL,mul_one]

theorem criticalMomentumOperator_det {L : ℕ} (hL : 0 < L)
    (antiperiodic : Bool) (d : Fin L → ℂ) :
    (criticalMomentumOperator antiperiodic d).det = ∏ j, d j := by
  rw [criticalMomentumOperator,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,
    mul_right_comm,← Matrix.det_mul,criticalMomentumMatrix_mul_inverse L hL,
    Matrix.det_one,one_mul]

private theorem criticalMomentumOperator_one {L : ℕ} (hL : 0 < L) (antiperiodic : Bool) :
    criticalMomentumOperator antiperiodic (fun _ : Fin L => 1) = 1 := by
  rw [criticalMomentumOperator,show diagonal (fun _ : Fin L => (1 : ℂ)) = 1 from Matrix.diagonal_one,
    mul_one,criticalMomentumMatrix_mul_inverse L hL]

private theorem criticalMomentumOperator_mul {L : ℕ} (hL : 0 < L)
    (antiperiodic : Bool) (d e : Fin L → ℂ) :
    criticalMomentumOperator antiperiodic d * criticalMomentumOperator antiperiodic e =
      criticalMomentumOperator antiperiodic (fun j => d j * e j) := by
  unfold criticalMomentumOperator
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (criticalMomentumInverse L antiperiodic),
    criticalMomentumInverse_mul L hL,one_mul,← Matrix.mul_assoc (diagonal d),
    Matrix.diagonal_mul_diagonal]

private theorem criticalMomentumOperator_adjoint {L : ℕ} (antiperiodic : Bool) (d : Fin L → ℂ) :
    (criticalMomentumOperator antiperiodic d).conjTranspose =
      criticalMomentumOperator antiperiodic (fun j => star (d j)) := by
  have h : star ((L : ℂ)⁻¹) = (L : ℂ)⁻¹ := by simp [Complex.star_def]
  unfold criticalMomentumOperator criticalMomentumInverse
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.diagonal_conjTranspose,
    Matrix.conjTranspose_smul,Matrix.conjTranspose_conjTranspose,h]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_assoc]
  rfl

private theorem criticalMomentumOperator_entry {L : ℕ} (antiperiodic : Bool)
    (d : Fin L → ℂ) (i k : Fin L) :
    criticalMomentumOperator antiperiodic d i k =
      (L : ℂ)⁻¹ * ∑ j, (criticalMomentumRoot antiperiodic j)^i.val * d j *
        star ((criticalMomentumRoot antiperiodic j)^k.val) := by
  unfold criticalMomentumOperator criticalMomentumInverse
  rw [Matrix.mul_smul]
  simp only [Matrix.smul_apply,smul_eq_mul]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,criticalMomentumMatrix,Matrix.conjTranspose_apply,Matrix.of_apply]

theorem criticalMomentumOperator_real {L : ℕ} (antiperiodic : Bool)
    (d : Fin L → ℂ)
    (hd : ∀ j, d (criticalMomentumReflection antiperiodic j) = star (d j)) :
    ∀ i k, ((criticalMomentumOperator antiperiodic d i k).re : ℂ) =
      criticalMomentumOperator antiperiodic d i k := by
  intro i k
  let z := criticalMomentumOperator antiperiodic d i k
  have hz : star z = z := by
    simp only [z,criticalMomentumOperator_entry,Complex.star_def,map_mul,map_inv₀,map_natCast,map_sum]
    congr 1
    symm
    apply Fintype.sum_equiv (criticalMomentumReflectionEquiv L antiperiodic)
    intro j
    have he : criticalMomentumReflectionEquiv L antiperiodic j =
        criticalMomentumReflection antiperiodic j := rfl
    rw [he,criticalMomentumRoot_reflection,hd]
    simp only [Complex.star_def,map_mul,map_pow,starRingEnd_self_apply]
  have hi := congrArg Complex.im hz
  change (star z).im = z.im at hi
  have h0 : z.im = 0 := by
    simp only [Complex.star_def,Complex.conj_im] at hi
    linarith
  exact Complex.ext rfl (by simpa using h0.symm)

/-- The real orthogonal multiplier O in the E23 projector. -/
noncomputable def criticalPhaseMatrix (L : ℕ) (antiperiodic : Bool) : Matrix (Fin L) (Fin L) ℝ :=
  (criticalMomentumOperator antiperiodic (criticalGridMultiplier antiperiodic)).map Complex.re

theorem criticalPhaseMatrix_cast (L : ℕ) (antiperiodic : Bool) :
    Complex.ofRealHom.mapMatrix (criticalPhaseMatrix L antiperiodic) =
      criticalMomentumOperator antiperiodic (criticalGridMultiplier antiperiodic) := by
  ext i k
  exact criticalMomentumOperator_real antiperiodic _ (criticalGridMultiplier_reflection antiperiodic) i k

theorem criticalPhaseMatrix_orthogonal (L : ℕ) (hL : 0 < L) (antiperiodic : Bool) :
    (criticalPhaseMatrix L antiperiodic).transpose * criticalPhaseMatrix L antiperiodic = 1 := by
  let O := criticalPhaseMatrix L antiperiodic
  let F : Matrix (Fin L) (Fin L) ℝ →+* Matrix (Fin L) (Fin L) ℂ :=
    Complex.ofRealHom.mapMatrix
  have hf : Function.Injective F := by
    intro A B h
    ext i j
    exact Complex.ofReal_injective (congrFun (congrFun h i) j)
  change O.transpose * O = 1
  apply hf
  rw [map_mul,map_one]
  have hAdj : F O.transpose = (F O).conjTranspose := by
    ext i j
    simp [F,RingHom.mapMatrix_apply,Matrix.conjTranspose_apply,Matrix.transpose_apply,
      Matrix.map_apply,Complex.star_def]
  rw [hAdj,show F O = _ from criticalPhaseMatrix_cast L antiperiodic,
    criticalMomentumOperator_adjoint,criticalMomentumOperator_mul hL]
  have he (j : Fin L) :
      star (criticalGridMultiplier antiperiodic j) * criticalGridMultiplier antiperiodic j = 1 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,criticalGridMultiplier_normSq,Complex.ofReal_one]
  simp_rw [he,criticalMomentumOperator_one hL]

/-- The physical real phase transform has determinant +1 in both sectors. -/
theorem criticalPhaseMatrix_det (L : ℕ) (hL : 0 < L) (antiperiodic : Bool) :
    (criticalPhaseMatrix L antiperiodic).det = 1 := by
  apply Complex.ofReal_injective
  change Complex.ofRealHom ((criticalPhaseMatrix L antiperiodic).det) = 1
  rw [RingHom.map_det,criticalPhaseMatrix_cast,criticalMomentumOperator_det hL,
    criticalGridMultiplier_prod]

/-- The real symmetric dispersion matrix G on the same momentum grid as O. -/
noncomputable def criticalDispersionMatrix (L : ℕ) (antiperiodic : Bool) :
    Matrix (Fin L) (Fin L) ℝ :=
  (criticalMomentumOperator antiperiodic
    (fun j : Fin L => (criticalModeDispersion (criticalMomentumAngle antiperiodic j) : ℂ))).map
      Complex.re

theorem criticalDispersionMatrix_cast (L : ℕ) (antiperiodic : Bool) :
    Complex.ofRealHom.mapMatrix (criticalDispersionMatrix L antiperiodic) =
      criticalMomentumOperator antiperiodic
        (fun j : Fin L => (criticalModeDispersion (criticalMomentumAngle antiperiodic j) : ℂ)) := by
  ext i k
  apply criticalMomentumOperator_real
  intro j
  rw [criticalGridDispersion_reflection,Complex.star_def,Complex.conj_ofReal]

theorem criticalDispersionMatrix_isSymm (L : ℕ) (antiperiodic : Bool) :
    (criticalDispersionMatrix L antiperiodic).IsSymm := by
  let G := criticalDispersionMatrix L antiperiodic
  let F : Matrix (Fin L) (Fin L) ℝ →+* Matrix (Fin L) (Fin L) ℂ :=
    Complex.ofRealHom.mapMatrix
  have hf : Function.Injective F := by
    intro A B h
    ext i j
    exact Complex.ofReal_injective (congrFun (congrFun h i) j)
  change G.transpose = G
  apply hf
  have hAdj : F G.transpose = (F G).conjTranspose := by
    ext i j
    simp [F,RingHom.mapMatrix_apply,Matrix.conjTranspose_apply,Matrix.transpose_apply,
      Matrix.map_apply,Complex.star_def]
  rw [hAdj,show F G = _ from criticalDispersionMatrix_cast L antiperiodic,
    criticalMomentumOperator_adjoint]
  simp only [Complex.star_def,Complex.conj_ofReal]

theorem criticalDispersionMatrix_commutes_phase (L : ℕ) (hL : 0 < L)
    (antiperiodic : Bool) :
    Commute (criticalDispersionMatrix L antiperiodic) (criticalPhaseMatrix L antiperiodic) := by
  let G := criticalDispersionMatrix L antiperiodic
  let O := criticalPhaseMatrix L antiperiodic
  let F : Matrix (Fin L) (Fin L) ℝ →+* Matrix (Fin L) (Fin L) ℂ :=
    Complex.ofRealHom.mapMatrix
  have hf : Function.Injective F := by
    intro A B h
    ext i j
    exact Complex.ofReal_injective (congrFun (congrFun h i) j)
  change G * O = O * G
  apply hf
  rw [map_mul,map_mul,show F G = _ from criticalDispersionMatrix_cast L antiperiodic,
    show F O = _ from criticalPhaseMatrix_cast L antiperiodic,
    criticalMomentumOperator_mul hL,criticalMomentumOperator_mul hL]
  simp only [mul_comm]

theorem criticalGridDispersion_nonneg {L : ℕ} (antiperiodic : Bool) (j : Fin L) :
    0 ≤ criticalModeDispersion (criticalMomentumAngle antiperiodic j) := by
  have hj := criticalMomentumAngle_mem_Ico antiperiodic j
  unfold criticalModeDispersion
  apply mul_nonneg (by norm_num)
  rw [Real.arsinh_nonneg_iff]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hj.1]) (by linarith [hj.2])
end CornerActualScan
end IsingInAField
