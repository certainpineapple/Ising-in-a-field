import IsingInAField.CriticalHilbertMoments

open Filter Matrix MeasureTheory Set
open scoped BigOperators Topology

namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalHilbertEigenvalue (n : ℕ) (i : Fin n) : ℝ :=
  (criticalHilbertCorner_posSemidef n).isHermitian.eigenvalues i

theorem criticalHilbertEigenvalue_mem (n : ℕ) (i : Fin n) :
    criticalHilbertEigenvalue n i ∈ Icc (0 : ℝ) (4/Real.pi) := by
  let H := criticalHilbertCorner n
  let hH := (criticalHilbertCorner_posSemidef n).isHermitian
  let v : Fin n → ℝ := hH.eigenvectorBasis i
  let e := criticalHilbertEigenvalue n i
  have hnn : 0 ≤ e := (criticalHilbertCorner_posSemidef n).eigenvalues_nonneg i
  refine ⟨hnn,?_⟩
  have hv : H.mulVec v = e • v := by
    simpa only [criticalHilbertEigenvalue,H,hH,v,e,RCLike.ofReal_real_eq_id,id_eq]
      using hH.mulVec_eigenvectorBasis i
  have hb := criticalHilbertCorner_operator_sq n v
  change (∑ j, (H.mulVec v j)^2) ≤ (4/Real.pi)^2 * ∑ j, (v j)^2 at hb
  rw [hv] at hb
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum] at hb
  have hs : 0 < ∑ j, (v j)^2 := by
    have hne : v ≠ 0 := hH.eigenvectorBasis.toBasis.ne_zero i
    obtain ⟨j,hj⟩ : ∃ j, v j ≠ 0 := not_forall.mp (fun h => hne (funext h))
    exact (sq_pos_of_ne_zero hj).trans_le
      (Finset.single_le_sum (fun k _ => sq_nonneg (v k)) (Finset.mem_univ j))
  have hh := le_of_mul_le_mul_right hb hs
  nlinarith [show 0 < (4/Real.pi) by positivity]

theorem criticalHilbertEigenvalue_trace_pow (n m : ℕ) :
    Matrix.trace ((criticalHilbertCorner n)^(m+1)) = ∑ i, criticalHilbertEigenvalue n i^(m+1) := by
  let A := criticalHilbertCorner n
  let hA := (criticalHilbertCorner_posSemidef n).isHermitian
  let U : Matrix (Fin n) (Fin n) ℝ := hA.eigenvectorUnitary
  let d := criticalHilbertEigenvalue n
  have hU : U.transpose * U = 1 := by
    simpa only [U,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_eq_transpose_of_trivial] using
      unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hdiag : A = U * diagonal d * U.transpose := by
    simpa only [U,d,criticalHilbertEigenvalue,Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id,Function.id_comp]
      using hA.spectral_theorem
  have hp (k : ℕ) : A^(k+1) = U * diagonal (fun i => d i^(k+1)) * U.transpose := by
    induction k with
    | zero => simpa using hdiag
    | succ k ih =>
      rw [pow_succ,ih]
      conv_lhs => rw [hdiag]
      simp only [mul_assoc, ← mul_assoc U.transpose U, hU, one_mul]
      rw [← mul_assoc (Matrix.diagonal _) (Matrix.diagonal d) U.transpose, diagonal_mul_diagonal]
      rfl
  change Matrix.trace (A^(m+1)) = _
  rw [hp,Matrix.trace_mul_cycle,hU,one_mul,Matrix.trace_diagonal]

theorem criticalHilbertEigenvalue_moments (m : ℕ) :
    Tendsto (fun n : ℕ => (∑ i, criticalHilbertEigenvalue n i^(m+1)) / Real.log (n : ℝ))
      atTop (𝓝 ((1/Real.pi^2) * ∫ x : ℝ in Ioi 0, (1/Real.cosh x)^(m+1))) := by
  simpa only [criticalHilbertEigenvalue_trace_pow] using criticalHilbertCorner_moments m

end CornerActualScan
end IsingInAField
