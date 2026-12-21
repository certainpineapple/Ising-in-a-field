import IsingInAField.CriticalGaussianProjectorRank

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- Distinct Gaussian sign projectors are orthogonal. -/
theorem criticalGaussianJointProjector_mul_zero (n : ℕ) (anti : Bool) {s t : Bits (n+2)}
    (h : s ≠ t) :
    criticalGaussianJointProjector n anti s * criticalGaussianJointProjector n anti t = 0 := by
  let P := criticalGaussianJointProjector n anti s
  let Q := criticalGaussianJointProjector n anti t
  let U := criticalSignedModeBasis (n+2) anti
  let V := criticalSignedModeBasisB (n+2) anti
  obtain ⟨j,hj⟩ : ∃ j, s j ≠ t j := not_forall.mp (fun eq => h (funext eq))
  let S := criticalRotatedSign U V j
  let x := (chainSpin (s j) : ℂ)
  let y := (chainSpin (t j) : ℂ)
  have hu := criticalSignedModeBasis_orthogonal (n+2) anti
  have hv := criticalSignedModeBasisB_orthogonal (n+2) (by omega) anti
  have hs : S*P = x • P := criticalJointProjector_sign_action U V hu hv s j
  have ht : S*Q = y • Q := criticalJointProjector_sign_action U V hu hv t j
  have htS : S.conjTranspose = S := criticalRotatedSign_isHermitian (n+1) U V hu hv j
  have htP : P.conjTranspose = P := criticalGaussianJointProjector_isHermitian n anti s
  have hs' : P*S = x • P := by
    have he := congrArg Matrix.conjTranspose hs
    rw [Matrix.conjTranspose_mul,htS,htP,Matrix.conjTranspose_smul,htP,
      show star x = x from Complex.conj_ofReal _] at he
    exact he
  have hxy : x-y ≠ 0 := by
    cases hs : s j <;> cases ht : t j <;> norm_num [x,y,chainSpin,hs,ht] at hj ⊢
  have he : (x-y) • (P*Q) = 0 := by
    rw [sub_smul]
    have hh : x • (P*Q) = y • (P*Q) := by
      rw [← Matrix.smul_mul,← hs',Matrix.mul_assoc,ht,Matrix.mul_smul]
    rw [hh,sub_self]
  exact (smul_eq_zero.mp he).resolve_left hxy

private theorem critical_trace_conjTranspose_mul_self_eq_zero {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℂ) (h : trace (A.conjTranspose*A) = 0) : A = 0 := by
  have he : trace (A.conjTranspose*A) = (∑ i, ∑ j, Complex.normSq (A j i) : ℝ) := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
      Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm,Complex.star_def,Complex.mul_conj]
  have hsum : (∑ i, ∑ j, Complex.normSq (A j i)) = 0 := by
    rw [he] at h
    exact Complex.ofReal_injective h
  ext i j
  have hn := (Finset.sum_eq_zero_iff_of_nonneg (by
    intro i _
    exact Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _))).mp hsum j (Finset.mem_univ j)
  have hq := (Finset.sum_eq_zero_iff_of_nonneg (by intro i _; exact Complex.normSq_nonneg _)).mp
    hn i (Finset.mem_univ i)
  simpa only [Matrix.zero_apply,Complex.normSq_eq_zero] using hq

/-- A Hermitian idempotent with zero trace has zero range. -/
theorem critical_hermitian_idempotent_eq_zero_of_trace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : Matrix ι ι ℂ) (hW : W.IsHermitian) (hI : W * W = W) (hT : trace W = 0) : W = 0 := by
  apply critical_trace_conjTranspose_mul_self_eq_zero
  rw [hW,hI,hT]
/-- Every spin configuration lies in the sum of the one-dimensional
Gaussian sign spaces. -/
theorem criticalGaussianJointProjector_sum (n : ℕ) (anti : Bool) :
    (∑ s : Bits (n+2), criticalGaussianJointProjector n anti s) = 1 := by
  let P := criticalGaussianJointProjector n anti
  let Q := ∑ s, P s
  have hQ : Q*Q = Q := by
    unfold Q
    simp only [Matrix.sum_mul,Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_eq_single s]
    · exact criticalGaussianJointProjector_idempotent n anti s
    · intro t _ h
      exact criticalGaussianJointProjector_mul_zero n anti h
    · simp
  have hQH : Q.conjTranspose = Q := by
    unfold Q
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun s _ => criticalGaussianJointProjector_isHermitian n anti s)
  have htr : trace Q = trace (1 : Matrix (Bits (n+2)) (Bits (n+2)) ℂ) := by
    unfold Q
    simp [P,Matrix.trace_sum,criticalGaussianJointProjector_trace,Matrix.trace_one]
  let W := 1-Q
  have hW : W.conjTranspose*W = W := by
    unfold W
    simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hQH,Matrix.sub_mul,Matrix.mul_sub,
      mul_one,one_mul,hQ,sub_self,sub_zero]
  have hwtr : trace (W.conjTranspose*W) = 0 := by rw [hW]; simp [W,Matrix.trace_sub,htr]
  have hw := critical_trace_conjTranspose_mul_self_eq_zero W hwtr
  exact (sub_eq_zero.mp hw).symm

/-- The full Gaussian transfer is the sum of its exact one-dimensional
sign projectors with their corresponding eigenvalues. -/
theorem criticalGaussianTransfer_spectral_resolution (n : ℕ) (anti : Bool) :
    NormedSpace.exp ℂ (criticalDispersionGenerator n anti) =
      ∑ s : Bits (n+2), (Real.exp (criticalSignedEnergy (n+2) anti s) : ℂ) •
        criticalGaussianJointProjector n anti s := by
  let A := NormedSpace.exp ℂ (criticalDispersionGenerator n anti)
  calc
    A = A * (∑ s : Bits (n+2), criticalGaussianJointProjector n anti s) := by
      rw [criticalGaussianJointProjector_sum,mul_one]
    _ = _ := by
      rw [Matrix.mul_sum]
      exact Finset.sum_congr rfl (fun s _ => criticalGaussianTransfer_eigenprojector n anti s)

end CornerActualScan
end IsingInAField
