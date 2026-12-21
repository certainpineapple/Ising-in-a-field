import IsingInAField.CriticalGaussianTransfer
import IsingInAField.CriticalRotatedSign

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem criticalMajoranaMode_mul_modes {L : ℕ} (f g : Fin L → ℂ) :
    criticalMajoranaMode f false * criticalMajoranaMode g true =
      ∑ j, ∑ k, (f j*g k) • (criticalMajorana (j,false)*criticalMajorana (k,true)) := by
  unfold criticalMajoranaMode
  rw [Matrix.sum_mul]
  simp only [Matrix.mul_sum,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [mul_comm (g k) (f j)]

/-- Factoring the quadratic coefficient by real row rotations turns H into
the weighted sum of its mode-sign involutions. -/
theorem criticalMajoranaHamiltonian_eq_sign_sum {L : ℕ}
    (U V : Matrix (Fin L) (Fin L) ℝ) (d : Fin L → ℝ) :
    criticalMajoranaHamiltonian ((U.transpose * diagonal d * V).map Complex.ofRealHom) =
      ∑ j, (d j : ℂ) • criticalRotatedSign U V j := by
  have hc (j k : Fin L) :
      ((U.transpose * diagonal d * V).map Complex.ofRealHom) j k =
        ∑ l, (d l : ℂ) * ((U l j : ℂ) * (V l k : ℂ)) := by
    rw [Matrix.map_apply,Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.transpose_apply,map_sum,map_mul]
    apply Finset.sum_congr rfl
    intro l _
    change ((U l j : ℂ) * (d l : ℂ)) * (V l k : ℂ) = _
    ring
  unfold criticalMajoranaHamiltonian
  simp_rw [hc,Finset.sum_smul]
  let F (j k l : Fin L) := ((d l : ℂ) * ((U l j : ℂ) * (V l k : ℂ))) •
    (criticalMajorana (j,false) * criticalMajorana (k,true))
  change -Complex.I • (∑ j, ∑ k, ∑ l, F j k l) = _
  have hswap : (∑ j, ∑ k, ∑ l, F j k l) = ∑ l, ∑ j, ∑ k, F j k l := by
    calc
      _ = ∑ j, ∑ l, ∑ k, F j k l := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  rw [hswap,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro l _
  simp only [criticalRotatedSign,criticalRotatedMajorana,Bool.false_eq_true,if_false,if_true,
    criticalMajoranaMode_mul_modes,F]
  rw [smul_comm (d l : ℂ) (-Complex.I)]
  simp only [Finset.smul_sum,smul_smul]

private theorem criticalDispersionMatrix_isHermitian (L : ℕ) (anti : Bool) :
    (criticalDispersionMatrix L anti).IsHermitian := by
  simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using
    criticalDispersionMatrix_isSymm L anti
/-- The row rotation used to diagonalize G itself. -/
noncomputable def criticalSignedModeBasis (L : ℕ) (anti : Bool) : Matrix (Fin L) (Fin L) ℝ :=
  let h := criticalDispersionMatrix_isHermitian L anti
  (h.eigenvectorUnitary : Matrix (Fin L) (Fin L) ℝ).transpose

/-- The corresponding real dispersion eigenvalues, counted with multiplicity. -/
noncomputable def criticalSignedModeWeights (L : ℕ) (anti : Bool) : Fin L → ℝ :=
  (criticalDispersionMatrix_isHermitian L anti).eigenvalues

theorem criticalSignedModeBasis_orthogonal (L : ℕ) (anti : Bool) :
    criticalSignedModeBasis L anti * (criticalSignedModeBasis L anti).transpose = 1 := by
  unfold criticalSignedModeBasis
  dsimp only
  rw [Matrix.transpose_transpose]
  simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
    unitary.coe_star_mul_self ((criticalDispersionMatrix_isHermitian L anti).eigenvectorUnitary)

theorem criticalSignedModeBasis_factor (L : ℕ) (anti : Bool) :
    criticalDispersionMatrix L anti = (criticalSignedModeBasis L anti).transpose *
      diagonal (criticalSignedModeWeights L anti) * criticalSignedModeBasis L anti := by
  unfold criticalSignedModeBasis criticalSignedModeWeights
  simp only [Matrix.transpose_transpose]
  simpa only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial,
    RCLike.ofReal_real_eq_id,Function.id_comp] using
    (criticalDispersionMatrix_isHermitian L anti).spectral_theorem

/-- The second flavor is rotated by R O on the same finite grid. -/
noncomputable def criticalSignedModeBasisB (L : ℕ) (anti : Bool) : Matrix (Fin L) (Fin L) ℝ :=
  criticalSignedModeBasis L anti * criticalPhaseMatrix L anti

theorem criticalSignedModeBasisB_orthogonal (L : ℕ) (hL : 0 < L) (anti : Bool) :
    criticalSignedModeBasisB L anti * (criticalSignedModeBasisB L anti).transpose = 1 := by
  have hO := Matrix.mul_eq_one_comm.mp (criticalPhaseMatrix_orthogonal L hL anti)
  unfold criticalSignedModeBasisB
  rw [Matrix.transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (criticalPhaseMatrix L anti),
    hO,one_mul,criticalSignedModeBasis_orthogonal]

theorem criticalDispersionGenerator_eq_sign_sum (n : ℕ) (anti : Bool) :
    criticalDispersionGenerator n anti = (1/2 : ℂ) •
      ∑ j, (criticalSignedModeWeights (n+2) anti j : ℂ) •
        criticalRotatedSign (criticalSignedModeBasis (n+2) anti) (criticalSignedModeBasisB (n+2) anti) j := by
  unfold criticalDispersionGenerator
  rw [criticalSignedModeBasis_factor, Matrix.mul_assoc
    ((criticalSignedModeBasis (n+2) anti).transpose * diagonal (criticalSignedModeWeights (n+2) anti)),
    ← criticalSignedModeBasisB,criticalMajoranaHamiltonian_eq_sign_sum]

end CornerActualScan
end IsingInAField
