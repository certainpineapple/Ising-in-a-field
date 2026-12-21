import IsingInAField.WindingCylinderTransfer
import IsingInAField.CornerHalfReverse
import IsingInAField.CornerBoxTrace

open Matrix
open scoped BigOperators

namespace IsingInAField

/-- The square-lattice zero-field critical coupling in the normalization
used for the periodic transfer matrix. -/
noncomputable def criticalSquareCoupling : ℝ := Real.log (1+Real.sqrt 2)/2

theorem criticalSquareCoupling_pos : 0 < criticalSquareCoupling := by
  unfold criticalSquareCoupling
  exact div_pos (Real.log_pos (by
    have h : 0 < Real.sqrt (2 : ℝ) := by positivity
    linarith)) (by norm_num)

theorem criticalSquare_q_eq : Real.exp (-2*criticalSquareCoupling) = Real.sqrt 2-1 := by
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < 1+Real.sqrt (2 : ℝ) := by positivity
  rw [show -2 * criticalSquareCoupling = -Real.log (1+Real.sqrt 2) by
    unfold criticalSquareCoupling; ring,Real.exp_neg,Real.exp_log hp]
  apply inv_eq_of_mul_eq_one_right
  nlinarith

theorem criticalSquare_q_eq_tanh :
    Real.exp (-2*criticalSquareCoupling) = Real.tanh criticalSquareCoupling := by
  let K := criticalSquareCoupling
  let t := Real.exp K
  have ht : 0 < t := Real.exp_pos _
  have ht₂ : t^2 = 1+Real.sqrt 2 := by
    unfold t
    rw [pow_two,← Real.exp_add,show K+K = Real.log (1+Real.sqrt 2) by
      unfold K criticalSquareCoupling; ring,Real.exp_log (by positivity)]
  have hsq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  rw [criticalSquare_q_eq,Real.tanh_eq_sinh_div_cosh,Real.sinh_eq,Real.cosh_eq,Real.exp_neg]
  change Real.sqrt 2-1 = ((t-t⁻¹)/2)/((t+t⁻¹)/2)
  have hden : 0 < t+t⁻¹ := add_pos ht (inv_pos.mpr ht)
  rw [div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)]
  apply (eq_div_iff hden.ne').2
  field_simp [ht.ne']
  rw [← pow_two t,ht₂]
  nlinarith

namespace CornerActualScan

def criticalPeriodicSuccessor {L : ℕ} (j : Fin L) : Fin L :=
  ⟨(j.val+1)%L, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

/-- One zero-field periodic row, with the closing bond retained. -/
def criticalPeriodicRowWeight (L : ℕ) (q : ℝ) (s : Bits L) : ℝ :=
  ∏ i, cornerSpinBond q (s i) (s (criticalPeriodicSuccessor i))

/-- The E23 physical symmetric transfer in the bond basis. The
parameter q can be specialized to exp(-2 Kc) afterwards. -/
noncomputable def criticalPeriodicTransfer (L : ℕ) (q : ℝ) :
    Matrix (Bits L) (Bits L) ℝ :=
  let W := cornerBasisMatrix L q (Real.sqrt (1-q^2))
  W * diagonal (criticalPeriodicRowWeight L q) * W.transpose

private theorem exp_chain_pair_eq_reduced (K : ℝ) (a b : Bool) :
    Real.exp (K * chainSpin a * chainSpin b) =
      Real.exp K * cornerSpinBond (Real.exp (-2*K)) a b := by
  cases a <;> cases b <;>
    simp only [chainSpin,cornerSpinBond,Bool.false_eq_true,Bool.true_eq_false,if_true,if_false,
      mul_one,mul_neg,neg_mul,neg_neg,← Real.exp_add] <;>
    ring_nf

private theorem windingCylinderRowFactor_zero_reduced (L : ℕ) (K : ℝ) (s : Bits L) :
    windingCylinderRowFactor L K 0 s =
      Real.exp (K*L) * criticalPeriodicRowWeight L (Real.exp (-2*K)) s := by
  unfold windingCylinderRowFactor
  simp only [zero_mul,Finset.sum_const_zero,add_zero,Real.exp_sum]
  simp_rw [exp_chain_pair_eq_reduced,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,← Real.exp_nat_mul]
  rw [mul_comm (L : ℝ) K]
  rfl

private theorem windingCylinderVertical_reduced (L : ℕ) (K : ℝ) :
    windingCylinderVertical L K =
      Real.exp (K*L) • Matrix.of (fun s t : Bits L => ∏ i, cornerSpinBond (Real.exp (-2*K)) (s i) (t i)) := by
  ext s t
  unfold windingCylinderVertical
  simp only [Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  simp_rw [exp_chain_pair_eq_reduced,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,← Real.exp_nat_mul]
  rw [mul_comm (L : ℝ) K]

private theorem trace_pow_mul_rotate {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (A B : Matrix ι ι R) (n : ℕ) :
    Matrix.trace ((A*B)^n) = Matrix.trace ((B*A)^n) := by
  have h (j : ℕ) : (A*B)^(j+1) = A*(B*A)^j*B := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,ih,pow_succ]
      simp only [Matrix.mul_assoc]
  cases n with
  | zero => simp
  | succ n =>
    rw [h,Matrix.trace_mul_comm,pow_succ',Matrix.mul_assoc]

/-- Each horizontal and vertical bond gives one factor exp(K). After
peeling these factors, the E23 transfer has the exact torus trace. -/
theorem criticalPeriodicTransfer_trace_eq_torus (L n : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    Matrix.trace ((criticalPeriodicTransfer L (Real.exp (-2*K)))^(n+1)) =
      Real.exp (-2*K*(L : ℝ)*((n+1 : ℕ) : ℝ)) * windingTorusPartition L (n+1) 0 K 0 := by
  let q := Real.exp (-2*K)
  let W := cornerBasisMatrix L q (Real.sqrt (1-q^2))
  let D := Matrix.diagonal (criticalPeriodicRowWeight L q)
  have hq : 0 < q := Real.exp_pos _
  have hq₁ : q ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hq₂ : q^2 ≤ 1 := pow_le_one₀ hq.le hq₁
  have hG : W.transpose * W = Matrix.of (fun s t : Bits L => ∏ i, cornerSpinBond q (s i) (t i)) := by
    ext s t
    exact corner_basis_overlap L q hq₂ s t
  have hT : windingCylinderTransfer L K 0 = Real.exp (2*K*L) • (D * (W.transpose * W)) := by
    rw [windingCylinderTransfer,windingCylinderVertical_reduced]
    have he : Matrix.diagonal (windingCylinderRowFactor L K 0) = Real.exp (K*L) • D := by
      rw [← Matrix.diagonal_smul]
      apply congrArg Matrix.diagonal
      funext s
      exact windingCylinderRowFactor_zero_reduced L K s
    rw [he, ← hG,smul_mul_assoc,mul_smul_comm,smul_smul,← Real.exp_add]
    congr 1
    ring
  rw [windingTorusPartition_eq_cylinderTrace,hT,smul_pow,Matrix.trace_smul]
  change Matrix.trace ((W * D * W.transpose)^(n+1)) =
    Real.exp (-2*K*(L : ℝ)*((n+1 : ℕ) : ℝ)) *
      (Real.exp (2*K*L)^(n+1) * Matrix.trace ((D * (W.transpose * W))^(n+1)))
  rw [Matrix.mul_assoc W D W.transpose,trace_pow_mul_rotate,Matrix.mul_assoc D W.transpose W,
    ← Real.exp_nat_mul]
  have hscale : Real.exp (-2*K*(L : ℝ)*((n+1 : ℕ) : ℝ)) *
      Real.exp (((n+1 : ℕ) : ℝ)*(2*K*L)) = 1 := by
    rw [← Real.exp_add,show -2*K*(L : ℝ)*((n+1 : ℕ) : ℝ)+((n+1 : ℕ) : ℝ)*(2*K*L) = 0 by ring,
      Real.exp_zero]
  rw [← mul_assoc (Real.exp _) (Real.exp _) (Matrix.trace _),hscale,one_mul]

theorem criticalPeriodicTransfer_posDef (L : ℕ) (q : ℝ) (hq : 0 < q) (hq₁ : q < 1) :
    (criticalPeriodicTransfer L q).PosDef := by
  let W := cornerBasisMatrix L q (Real.sqrt (1-q^2))
  have hW : IsUnit W := cornerBasisMatrix_isUnit L q _
    (Real.sqrt_pos.mpr (by nlinarith [mul_pos hq (sub_pos.mpr hq₁)] : 0 < 1-q^2)).ne'
  have hd (s : Bits L) : 0 < criticalPeriodicRowWeight L q s := by
    apply Finset.prod_pos
    intro i _
    unfold cornerSpinBond
    split_ifs <;> positivity
  have hD := Matrix.PosDef.diagonal hd
  have hinj : Function.Injective W.vecMul := Matrix.vecMul_injective_iff_isUnit.mpr hW
  simpa only [criticalPeriodicTransfer,W,Matrix.conjTranspose_eq_transpose_of_trivial]
    using hD.mul_mul_conjTranspose_same hinj

end CornerActualScan
end IsingInAField
