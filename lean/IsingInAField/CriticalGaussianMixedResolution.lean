import IsingInAField.CriticalGaussianMixed

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

theorem criticalJointProjector_mul_eq_zero (n : ℕ)
    (U V : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (hU : U*U.transpose = 1)
    (hV : V*V.transpose = 1) {s t : Bits (n+1)} (hst : s ≠ t) :
    criticalJointProjector U V hU hV s * criticalJointProjector U V hU hV t = 0 := by
  let P := criticalJointProjector U V hU hV s
  let Q := criticalJointProjector U V hU hV t
  obtain ⟨j,hj⟩ : ∃ j, s j ≠ t j := not_forall.mp (fun e => hst (funext e))
  let S := criticalRotatedSign U V j
  let x := (chainSpin (s j) : ℂ)
  let y := (chainSpin (t j) : ℂ)
  have hp : P.conjTranspose = P := criticalJointPartial_isHermitian n _ _ hU hV s _
  have hs : P*S = x • P := by
    have he := congrArg Matrix.conjTranspose (criticalJointProjector_sign_action U V hU hV s j)
    change (S*P).conjTranspose = (x • P).conjTranspose at he
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_smul,hp,criticalRotatedSign_isHermitian n
      U V hU hV j,show star x = x from Complex.conj_ofReal _] at he
    exact he
  have ht : S*Q = y • Q := criticalJointProjector_sign_action U V hU hV t j
  have hxy : x-y ≠ 0 := by
    cases hs : s j <;> cases ht : t j <;> norm_num [x,y,chainSpin,hs,ht] at hj ⊢
  have he : (x-y) • (P*Q) = 0 := by
    rw [sub_smul,← Matrix.smul_mul,← hs,Matrix.mul_assoc,ht,Matrix.mul_smul,sub_self]
  exact (smul_eq_zero.mp he).resolve_left hxy

theorem criticalJointProjector_complete (n : ℕ) (U V : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hU : U*U.transpose = 1) (hV : V*V.transpose = 1) :
    (∑ s : Bits (n+1), criticalJointProjector U V hU hV s) = 1 := by
  classical
  let P := criticalJointProjector U V hU hV
  let Q := ∑ s, P s
  have hQ : Q*Q = Q := by
    unfold Q
    simp only [Matrix.sum_mul,Matrix.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_eq_single s]
    · exact criticalJointPartial_idempotent _ _ hU hV _ _
    · intro t _ h
      exact criticalJointProjector_mul_eq_zero n U V hU hV h
    · simp
  have hh : Q.conjTranspose = Q := by
    unfold Q
    rw [Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl (fun s _ => criticalJointPartial_isHermitian n U V hU hV s _)
  have htr : trace Q = trace (1 : Matrix (Bits (n+1)) (Bits (n+1)) ℂ) := by
    simp [Q,P,Matrix.trace_sum,criticalJointProjector_trace,Matrix.trace_one]
  let W := 1-Q
  have hw : W.IsHermitian := by
    change (1-Q).conjTranspose = 1-Q
    rw [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hh]
  have hw₂ : W*W = W := by
    simp only [W,Matrix.sub_mul,Matrix.mul_sub,mul_one,one_mul,hQ,sub_self,sub_zero]
  have hwt : trace W = 0 := by simp [W,Matrix.trace_sub,htr]
  exact (sub_eq_zero.mp (critical_hermitian_idempotent_eq_zero_of_trace W hw hw₂ hwt)).symm

/-- All sign choices occur in the finite mixed Gaussian spectrum,
each on a trace-one orthogonal projection. -/
theorem criticalGaussianMixed_spectral_resolution (n : ℕ)
    (U V : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (hU : U*U.transpose = 1)
    (hV : V*V.transpose = 1) (v : Fin (n+1) → ℝ) :
    criticalGaussianMixed U V hU hV v =
      ∑ s : Bits (n+1), (criticalBinaryOccupationWeight v s : ℂ) •
        criticalJointProjector U V hU hV s := by
  calc
    _ = criticalGaussianMixed U V hU hV v * (∑ s, criticalJointProjector U V hU hV s) := by
      rw [criticalJointProjector_complete n U V hU hV,mul_one]
    _ = _ := by
      rw [Matrix.mul_sum]
      exact Finset.sum_congr rfl (fun s _ => criticalGaussianMixed_eigenprojector U V hU hV v s)

end CornerActualScan
end IsingInAField
