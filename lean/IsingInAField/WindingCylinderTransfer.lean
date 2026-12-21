import IsingInAField.WindingAxialSeamPressure
import IsingInAField.WindingRectangularPartition
import IsingInAField.WindingFiniteGKS
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Real.StarOrdered
import Mathlib.Tactic.NoncommRing

open scoped Matrix

namespace IsingInAField

private def windingCylinderNext {n : ℕ} (x : Fin n) : Fin n :=
  ⟨(x.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt x.isLt)⟩

abbrev WindingCylinderRow (m : ℕ) := Fin m → Bool

/-- Boltzmann factor within a horizontal cyclic row. -/
noncomputable def windingCylinderRowFactor (m : ℕ) (K h : ℝ) (s : WindingCylinderRow m) : ℝ :=
  Real.exp ((∑ x, K * chainSpin (s x) * chainSpin (s (windingCylinderNext x))) +
    ∑ x, h * chainSpin (s x))

/-- Interaction between consecutive rows, a product of identical two-spin
kernels. -/
noncomputable def windingCylinderVertical (m : ℕ) (K : ℝ) :
    Matrix (WindingCylinderRow m) (WindingCylinderRow m) ℝ :=
  Matrix.of fun s t => ∏ x, Real.exp (K * chainSpin (s x) * chainSpin (t x))

/-- Unnormalized horizontal-row transfer, with the row factor on the
source row. A cyclic product counts each row factor once. -/
noncomputable def windingCylinderTransfer (m : ℕ) (K h : ℝ) :
    Matrix (WindingCylinderRow m) (WindingCylinderRow m) ℝ :=
  Matrix.diagonal (windingCylinderRowFactor m K h) * windingCylinderVertical m K

private theorem windingCylinderTransfer_apply (m : ℕ) (K h : ℝ)
    (s t : WindingCylinderRow m) :
    windingCylinderTransfer m K h s t =
      windingCylinderRowFactor m K h s * ∏ x, Real.exp (K * chainSpin (s x) * chainSpin (t x)) := by
  simp [windingCylinderTransfer, windingCylinderVertical, Matrix.diagonal_mul]

private theorem windingTorusDestination_zero_east {m l : ℕ} (x : Fin m) (y : Fin l) :
    windingTorusDestination 0 ((x, y), false) = (windingCylinderNext x, y) := by
  unfold windingTorusDestination
  simp only [Bool.false_eq_true, if_false]
  congr 1
  split
  · apply Fin.ext
    change (y.val + 0) % l = y.val
    simp [Nat.mod_eq_of_lt y.isLt]
  · rfl

private theorem windingTorusDestination_zero_north {m l : ℕ} (x : Fin m) (y : Fin l) :
    windingTorusDestination 0 ((x, y), true) = (x, windingCylinderNext y) := rfl

private def windingCylinderSpinEquiv (m l : ℕ) :
    (WindingTorusSite m l → Bool) ≃ (Fin l → WindingCylinderRow m) where
  toFun s y x := s (x, y)
  invFun p v := p v.2 v.1
  left_inv _ := by funext v; cases v; rfl
  right_inv _ := rfl

/-- The actual rectangular torus partition is the cyclic trace of its row
transfer. This uses the same indexed bonds as the cover pressures. -/
theorem windingTorusPartition_eq_cylinderTrace (m l : ℕ) (K h : ℝ) :
    windingTorusPartition m (l + 1) 0 K h = Matrix.trace ((windingCylinderTransfer m K h)^(l+1)) := by
  rw [winding_trace_eq_cyclic_rows]
  unfold windingTorusPartition windingBasePartition
  refine Fintype.sum_equiv (windingCylinderSpinEquiv m (l+1)) _ _ ?_
  intro s
  change Real.exp (windingBaseEnergy Prod.fst (windingTorusDestination 0)
      (fun _ => K) (fun _ => h) s) =
    ∏ y : Fin (l+1), windingCylinderTransfer m K h (fun x => s (x,y))
      (fun x => s (x, windingCylinderNext y))
  simp only [windingCylinderTransfer_apply, windingCylinderRowFactor, ← Finset.prod_mul_distrib,
    ← Real.exp_sum]
  unfold windingBaseEnergy
  have hEdges :
      (∑ e : WindingTorusEdge m (l+1), K * chainSpin (s e.1) *
          chainSpin (s (windingTorusDestination 0 e))) =
      ∑ y : Fin (l+1), ((∑ x : Fin m, K * chainSpin (s (x,y)) *
        chainSpin (s (x,windingCylinderNext y))) +
        ∑ x : Fin m, K * chainSpin (s (x,y)) * chainSpin (s (windingCylinderNext x,y))) := by
    rw [Fintype.sum_prod_type' (fun v dir => K * chainSpin (s v) *
      chainSpin (s (windingTorusDestination 0 (v, dir))))]
    simp_rw [Fintype.sum_bool]
    rw [Fintype.sum_prod_type' (fun x y =>
      K * chainSpin (s (x,y)) * chainSpin (s (windingTorusDestination 0 ((x,y), true))) +
      K * chainSpin (s (x,y)) * chainSpin (s (windingTorusDestination 0 ((x,y), false))))]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    simp only [windingTorusDestination_zero_north, windingTorusDestination_zero_east]
  have hSites : (∑ v : WindingTorusSite m (l+1), h * chainSpin (s v)) =
      ∑ y : Fin (l+1), ∑ x : Fin m, h * chainSpin (s (x,y)) := by
    rw [Fintype.sum_prod_type' (fun x y => h * chainSpin (s (x,y))), Finset.sum_comm]
  simp_rw [← Real.exp_add]
  rw [← Real.exp_sum, hEdges, hSites, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  ring

private theorem windingCylinder_exp_pair (K : ℝ) (s t : Bool) :
    Real.exp (K * chainSpin s * chainSpin t) =
      Real.sinh K * (chainSpin s * chainSpin t) + Real.cosh K := by
  cases s <;> cases t <;> norm_num [chainSpin] <;> rw [add_comm]
  all_goals exact (Real.cosh_sub_sinh K).symm

/-- The tensor-product vertical kernel has a Gram expansion by spin
characters. -/
theorem windingCylinderVertical_posSemidef (m : ℕ) (K : ℝ) (hK : 0 ≤ K) :
    (windingCylinderVertical m K).PosSemidef := by
  classical
  let c := windingCharacterExpansionCoeff (fun _ : Fin m => K)
  let X : Matrix (Finset (Fin m)) (WindingCylinderRow m) ℝ :=
    Matrix.of fun F s => Real.sqrt (c F) * ∏ x ∈ F, chainSpin (s x)
  have hG : windingCylinderVertical m K = Xᴴ * X := by
    ext s t
    simp only [windingCylinderVertical, Matrix.of_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, star_trivial, X]
    simp_rw [windingCylinder_exp_pair, Finset.prod_add]
    have hu : (Finset.univ : Finset (Fin m)).powerset = Finset.univ := by ext F; simp
    rw [hu]
    apply Finset.sum_congr rfl
    intro F _
    simp only [← mul_assoc, Finset.prod_mul_distrib]
    have hcp : 0 ≤ c F := windingCharacterExpansionCoeff_nonneg _ (fun _ => hK) _
    rw [show (Real.sqrt (c F)) * (∏ x ∈ F, chainSpin (s x)) * Real.sqrt (c F) *
        (∏ x ∈ F, chainSpin (t x)) = c F * (∏ x ∈ F, chainSpin (s x)) *
        (∏ x ∈ F, chainSpin (t x)) by
      calc
        _ = (Real.sqrt (c F) * Real.sqrt (c F)) * (∏ x ∈ F, chainSpin (s x)) *
              (∏ x ∈ F, chainSpin (t x)) := by ring
        _ = _ := by rw [Real.mul_self_sqrt hcp]]
    unfold c windingCharacterExpansionCoeff
    ring
  rw [hG]
  exact Matrix.posSemidef_conjTranspose_mul_self X

/-- The transfer matrix conjugated to a real symmetric Gram matrix. -/
noncomputable def windingCylinderSymmetric (m : ℕ) (K h : ℝ) :
    Matrix (WindingCylinderRow m) (WindingCylinderRow m) ℝ :=
  Matrix.diagonal (fun s => Real.sqrt (windingCylinderRowFactor m K h s)) *
    windingCylinderVertical m K *
    Matrix.diagonal (fun s => Real.sqrt (windingCylinderRowFactor m K h s))

theorem windingCylinderSymmetric_posSemidef (m : ℕ) (K h : ℝ) (hK : 0 ≤ K) :
    (windingCylinderSymmetric m K h).PosSemidef := by
  simpa only [windingCylinderSymmetric, Matrix.diagonal_conjTranspose, star_trivial] using
    (windingCylinderVertical_posSemidef m K hK).conjTranspose_mul_mul_same
      (Matrix.diagonal (fun s => Real.sqrt (windingCylinderRowFactor m K h s)))

private theorem windingConjugated_pow {A : Type*} [Monoid A] (S T B : A)
    (hST : S * T = 1) (hTS : T * S = 1) (n : ℕ) :
    (S * B * T)^n = S * B^n * T := by
  induction n with
  | zero => simp [hST]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    calc
      _ = S * B^n * (T * S) * B * T := by simp [mul_assoc]
      _ = _ := by rw [hTS, mul_one, mul_assoc S]

theorem windingCylinderTransfer_trace_eq_symmetric (m n : ℕ) (K h : ℝ) :
    Matrix.trace ((windingCylinderTransfer m K h)^n) =
      Matrix.trace ((windingCylinderSymmetric m K h)^n) := by
  let S : Matrix (WindingCylinderRow m) (WindingCylinderRow m) ℝ :=
    Matrix.diagonal (fun s => Real.sqrt (windingCylinderRowFactor m K h s))
  let T : Matrix (WindingCylinderRow m) (WindingCylinderRow m) ℝ :=
    Matrix.diagonal (fun s => (Real.sqrt (windingCylinderRowFactor m K h s))⁻¹)
  have hST : S * T = 1 := by
    unfold S T
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    apply congrArg Matrix.diagonal
    funext s
    exact mul_inv_cancel₀ (Real.sqrt_pos.2 (Real.exp_pos _)).ne'
  have hTS : T * S = 1 := by
    unfold S T
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    apply congrArg Matrix.diagonal
    funext s
    exact inv_mul_cancel₀ (Real.sqrt_pos.2 (Real.exp_pos _)).ne'
  have hSS : S * S = Matrix.diagonal (windingCylinderRowFactor m K h) := by
    unfold S
    rw [Matrix.diagonal_mul_diagonal]
    apply congrArg Matrix.diagonal
    funext s
    exact Real.mul_self_sqrt (Real.exp_pos _).le
  have hsim : windingCylinderTransfer m K h = S * windingCylinderSymmetric m K h * T := by
    change Matrix.diagonal (windingCylinderRowFactor m K h) * windingCylinderVertical m K =
      S * (S * windingCylinderVertical m K * S) * T
    calc
      _ = (S * S) * windingCylinderVertical m K * (S * T) := by rw [hSS, hST, mul_one]
      _ = _ := by noncomm_ring
  rw [hsim, windingConjugated_pow _ _ _ hST hTS, Matrix.trace_mul_comm, ← mul_assoc, hTS, one_mul]

theorem windingCylinderPartition_eq_eigenvalues (m n : ℕ) (K h : ℝ) (hK : 0 ≤ K) :
    windingTorusPartition m (n+1) 0 K h =
      ∑ j, (windingCylinderSymmetric_posSemidef m K h hK).1.eigenvalues j ^ (n+1) := by
  classical
  rw [windingTorusPartition_eq_cylinderTrace, windingCylinderTransfer_trace_eq_symmetric]
  let H := (windingCylinderSymmetric_posSemidef m K h hK).1
  let U : Matrix (WindingCylinderRow m) (WindingCylinderRow m) ℝ := H.eigenvectorUnitary
  let d := H.eigenvalues
  have hU : Uᵀ * U = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using unitary.coe_star_mul_self H.eigenvectorUnitary
  have hUt : U * Uᵀ = 1 := by
    simpa only [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
      using unitary.coe_mul_star_self H.eigenvectorUnitary
  have hd : windingCylinderSymmetric m K h = U * Matrix.diagonal d * Uᵀ := by
    simpa only [U, d, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, Function.id_comp] using H.spectral_theorem
  conv_lhs => rw [hd]
  rw [windingConjugated_pow _ _ _ hUt hU, Matrix.trace_mul_cycle, hU, one_mul,
    Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

end IsingInAField
