import IsingInAField.CriticalPeriodicPolar

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalZSite {L : ℕ} (j : Fin L) : Matrix (Bits L) (Bits L) ℝ :=
  diagonal (fun s => chainSpin (s j))

noncomputable def criticalXSite {L : ℕ} (j : Fin L) : Matrix (Bits L) (Bits L) ℝ :=
  cornerBitTensor (fun i => if i = j then criticalPauliX else 1)

noncomputable def criticalHadamardTensor (L : ℕ) : Matrix (Bits L) (Bits L) ℝ :=
  cornerBitTensor (fun _ => criticalHadamard)

private theorem criticalHadamardTensor_sq (L : ℕ) :
    criticalHadamardTensor L * criticalHadamardTensor L = 1 := by
  simp [criticalHadamardTensor,cornerBitTensor_mul,criticalHadamard_sq,cornerBitTensor_one]

private theorem criticalHadamardTensor_transpose (L : ℕ) :
    (criticalHadamardTensor L).transpose = criticalHadamardTensor L := by
  simp [criticalHadamardTensor,cornerBitTensor_transpose,criticalHadamard_transpose]

private theorem criticalBitTensor_diagonal {L : ℕ} (f : Fin L → Bool → ℝ) :
    cornerBitTensor (fun i => diagonal (f i)) = diagonal (fun s => ∏ i, f i (s i)) := by
  ext a b
  simp only [cornerBitTensor,Matrix.of_apply,Matrix.diagonal_apply]
  by_cases h : a = b
  · subst b
    simp
  · obtain ⟨i, hi⟩ : ∃ i, a i ≠ b i := not_forall.mp (fun hab => h (funext hab))
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

private theorem criticalZSite_tensor {L : ℕ} (j : Fin L) :
    criticalZSite j = cornerBitTensor (fun i => if i = j then criticalPauliZ else 1) := by
  unfold criticalZSite criticalPauliZ
  have h : (fun i => if i = j then diagonal chainSpin else (1 : Matrix Bool Bool ℝ)) =
      (fun i => diagonal (fun s => if i = j then chainSpin s else 1)) := by
    funext i
    split_ifs with hi
    · rfl
    · exact Matrix.diagonal_one.symm
  rw [h,criticalBitTensor_diagonal]
  apply congrArg diagonal
  funext a
  simp

private theorem criticalHadamardTensor_Z {L : ℕ} (j : Fin L) :
    criticalHadamardTensor L * criticalZSite j * criticalHadamardTensor L =
      criticalXSite j := by
  rw [criticalZSite_tensor]
  simp only [criticalHadamardTensor,criticalXSite,cornerBitTensor_mul]
  apply congrArg cornerBitTensor
  funext i
  split_ifs
  · exact criticalHadamard_Z
  · rw [mul_one,criticalHadamard_sq]

private theorem criticalHadamardTensor_ZZ {L : ℕ} (j k : Fin L) :
    criticalHadamardTensor L * (criticalZSite j * criticalZSite k) * criticalHadamardTensor L =
      criticalXSite j * criticalXSite k := by
  rw [← criticalHadamardTensor_Z j, ← criticalHadamardTensor_Z k]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (criticalHadamardTensor L) (criticalHadamardTensor L),
    criticalHadamardTensor_sq,one_mul]

private theorem criticalFieldSum_diagonal (L : ℕ) (t : ℝ) :
    t • (∑ j : Fin L, criticalZSite j) =
      diagonal (fun s => t * ∑ j, chainSpin (s j)) := by
  ext a b
  simp only [Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,criticalZSite,Matrix.diagonal_apply]
  split_ifs <;> simp

private theorem criticalBondSum_diagonal (L : ℕ) (t : ℝ) :
    t • (∑ j : Fin L, criticalZSite j * criticalZSite (criticalPeriodicSuccessor j)) =
      diagonal (fun s => t * ∑ j, chainSpin (s j) * chainSpin (s (criticalPeriodicSuccessor j))) := by
  ext a b
  simp only [criticalZSite,Matrix.diagonal_mul_diagonal,Matrix.smul_apply,Matrix.sum_apply,
    smul_eq_mul,Matrix.diagonal_apply]
  split_ifs <;> simp

private theorem criticalBond_exp (K : ℝ) (a b : Bool) :
    cornerSpinBond (Real.exp (-2*K)) a b = Real.exp (-K) *
      Real.exp (K * (chainSpin a * chainSpin b)) := by
  rw [← Real.exp_add]
  cases a <;> cases b <;>
    simp [cornerSpinBond,chainSpin,Real.exp_eq_one_iff] <;> ring

private theorem criticalPeriodicRowWeight_exp (L : ℕ) (K : ℝ) :
    diagonal (criticalPeriodicRowWeight L (Real.exp (-2*K))) =
      Real.exp (-K)^L • NormedSpace.exp ℝ
        (K • ∑ j : Fin L, criticalZSite j * criticalZSite (criticalPeriodicSuccessor j)) := by
  rw [criticalBondSum_diagonal,critical_exp_diagonal,← Matrix.diagonal_smul]
  apply congrArg diagonal
  funext s
  unfold criticalPeriodicRowWeight
  simp_rw [criticalBond_exp,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,Real.exp_sum]

private theorem criticalAmplitudeTensor_exp (L : ℕ) :
    let K := criticalSquareCoupling
    cornerBitTensor (fun _ : Fin L => diagonal (criticalBitAmplitude (Real.exp (-2*K)))) =
      ((Real.sqrt (Real.cosh K))⁻¹)^L • NormedSpace.exp ℝ
        ((K/2) • ∑ j : Fin L, criticalZSite j) := by
  dsimp only
  rw [criticalBitTensor_diagonal,criticalFieldSum_diagonal,critical_exp_diagonal,
    ← Matrix.diagonal_smul]
  apply congrArg diagonal
  funext s
  simp_rw [criticalBitAmplitude_exp,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,Real.exp_sum]

private theorem criticalHadamardTensor_bondExp (L : ℕ) (K : ℝ) :
    criticalHadamardTensor L * NormedSpace.exp ℝ
        (K • ∑ j : Fin L, criticalZSite j * criticalZSite (criticalPeriodicSuccessor j)) *
      criticalHadamardTensor L =
      NormedSpace.exp ℝ (K • ∑ j : Fin L, criticalXSite j * criticalXSite (criticalPeriodicSuccessor j)) := by
  rw [← criticalHadamard_conj_exp _ _ (criticalHadamardTensor_sq L),Matrix.mul_smul,
    Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul]
  simp_rw [criticalHadamardTensor_ZZ]

/-- Exact orthogonal similarity from the physical periodic transfer to the
three Pauli exponentials at the isotropic critical coupling. -/
theorem criticalPeriodicTransfer_eq_pauli (L : ℕ) :
    let K := criticalSquareCoupling
    let q := Real.exp (-2*K)
    let U := cornerBitTensor (fun _ : Fin L => criticalBitRotation q)
    let A : Matrix (Bits L) (Bits L) ℝ := NormedSpace.exp ℝ ((K/2) • ∑ j : Fin L, criticalZSite j)
    let B : Matrix (Bits L) (Bits L) ℝ := NormedSpace.exp ℝ
      (K • ∑ j : Fin L, criticalXSite j * criticalXSite (criticalPeriodicSuccessor j))
    U.transpose * U = 1 ∧
    criticalPeriodicTransfer L q = U * ((Real.exp (-K) / Real.cosh K)^L • (A * B * A)) *
      U.transpose := by
  dsimp only
  let K := criticalSquareCoupling
  let q := Real.exp (-2*K)
  let U := cornerBitTensor (fun _ : Fin L => criticalBitRotation q)
  let D := cornerBitTensor (fun _ : Fin L => diagonal (criticalBitAmplitude q))
  let H := criticalHadamardTensor L
  let C := diagonal (criticalPeriodicRowWeight L q)
  have hq := criticalSquareBond_mem_Ioo
  constructor
  · rw [cornerBitTensor_transpose,cornerBitTensor_mul]
    simp_rw [criticalBitRotation_orthogonal hq.1.le hq.2,cornerBitTensor_one]
  have hV : cornerBasisMatrix L q (Real.sqrt (1-q^2)) = U * D * H := by
    rw [← criticalBitBasis_tensor]
    unfold U D H criticalHadamardTensor
    rw [cornerBitTensor_mul,cornerBitTensor_mul]
    apply congrArg cornerBitTensor
    funext j
    exact criticalBitRotation_factor hq.1.le hq.2
  have hDt : D.transpose = D := by
    simp [D,cornerBitTensor_transpose,Matrix.diagonal_transpose]
  have hs : ((Real.sqrt (Real.cosh K))⁻¹)^L * Real.exp (-K)^L *
        ((Real.sqrt (Real.cosh K))⁻¹)^L =
      (Real.exp (-K) / Real.cosh K)^L := by
    rw [← mul_pow,← mul_pow]
    congr 1
    rw [mul_right_comm,← pow_two,inv_pow,Real.sq_sqrt (Real.cosh_pos K).le,div_eq_mul_inv,mul_comm]
  have hMiddle :
      H * C * H =
        Real.exp (-K)^L • NormedSpace.exp ℝ
          (K • ∑ j : Fin L, criticalXSite j * criticalXSite (criticalPeriodicSuccessor j)) := by
    rw [show C = _ from criticalPeriodicRowWeight_exp L K,Matrix.mul_smul,Matrix.smul_mul]
    exact congrArg (Real.exp (-K)^L • ·) (criticalHadamardTensor_bondExp L K)
  have hD :
      D = ((Real.sqrt (Real.cosh K))⁻¹)^L • NormedSpace.exp ℝ
        ((K/2) • ∑ j : Fin L, criticalZSite j) := criticalAmplitudeTensor_exp L
  have hSandwich :
      D * (H * C * H) * D = (Real.exp (-K) / Real.cosh K)^L •
        (NormedSpace.exp ℝ ((K/2) • ∑ j : Fin L, criticalZSite j) *
         NormedSpace.exp ℝ
           (K • ∑ j : Fin L, criticalXSite j * criticalXSite (criticalPeriodicSuccessor j)) *
         NormedSpace.exp ℝ ((K/2) • ∑ j : Fin L, criticalZSite j)) := by
    rw [hMiddle,hD]
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [← mul_assoc,hs]
  change criticalPeriodicTransfer L q = _
  unfold criticalPeriodicTransfer
  dsimp only
  rw [hV,Matrix.transpose_mul,Matrix.transpose_mul,hDt,criticalHadamardTensor_transpose]
  calc
    _ = U * (D * (H * C * H) * D) * U.transpose := by
      change (U * D * H) * C * (H * (D * U.transpose)) = _
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [hSandwich]

end CornerActualScan
end IsingInAField
