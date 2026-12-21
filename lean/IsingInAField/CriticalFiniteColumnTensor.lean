import IsingInAField.CriticalAlternatingColumn

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- The horizontal W tensor product and the two auxiliary slots of a
column; kept in the exact manuscript order. -/
noncomputable def criticalColumnTensor {j D : ℕ}
    (W : Fin j → Matrix Bool Bool ℂ) (P Q : Matrix (Fin D) (Fin D) ℂ) :
    Matrix (Bits j × (Fin D × Fin D)) (Bits j × (Fin D × Fin D)) ℂ :=
  Matrix.of fun x y => (∏ i, W i (x.1 i) (y.1 i)) * P x.2.1 y.2.1 * Q x.2.2 y.2.2

private theorem critical_tensor_piSum {j : ℕ} (g : Fin j → Bool → ℂ) :
    (∑ x : Bits j, ∏ i, g i (x i)) = ∏ i, ∑ t : Bool, g i t := by
  simpa using Finset.sum_prod_piFinset (Finset.univ : Finset Bool) g

theorem criticalColumnTensor_mul {j D : ℕ} (W V : Fin j → Matrix Bool Bool ℂ)
    (P Q S T : Matrix (Fin D) (Fin D) ℂ) :
    criticalColumnTensor W P Q * criticalColumnTensor V S T =
      criticalColumnTensor (fun i => W i*V i) (P*S) (Q*T) := by
  classical
  ext x y
  simp only [criticalColumnTensor,Matrix.mul_apply,Matrix.of_apply,Fintype.sum_prod_type]
  let f (r : Bits j) := ∏ i, W i (x.1 i) (r i) * V i (r i) (y.1 i)
  let g (a : Fin D) := P x.2.1 a * S a y.2.1
  let h (b : Fin D) := Q x.2.2 b * T b y.2.2
  calc
    _ = ∑ r, ∑ a, ∑ b, f r*g a*h b := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => ?_
      unfold f g h
      rw [Finset.prod_mul_distrib]
      ring
    _ = _ := by
      simp only [← Finset.mul_sum,← Finset.sum_mul, f,g,h]
      rw [critical_tensor_piSum (fun i t => W i (x.1 i) t * V i t (y.1 i))]

theorem criticalColumnTensor_trace {j D : ℕ} (W : Fin j → Matrix Bool Bool ℂ)
    (P Q : Matrix (Fin D) (Fin D) ℂ) :
    (criticalColumnTensor W P Q).trace = (∏ i, (W i).trace)*P.trace*Q.trace := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply,criticalColumnTensor,Matrix.of_apply,Fintype.sum_prod_type]
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  rw [critical_tensor_piSum (fun i t => W i t t)]

theorem criticalColumnTensor_one (j D : ℕ) :
    criticalColumnTensor (j:=j) (D:=D) (fun _ => 1) 1 1 = 1 := by
  classical
  ext x y
  simp only [criticalColumnTensor,Matrix.of_apply,Matrix.one_apply]
  by_cases hr : x.1=y.1
  · simp only [hr,if_pos rfl,Finset.prod_const_one,one_mul]
    by_cases ha : x.2.1=y.2.1 <;> by_cases hb : x.2.2=y.2.2 <;>
      simp [Prod.ext_iff,hr,ha,hb]
  · obtain ⟨a,ha⟩ := Function.ne_iff.mp hr
    have hzero : (∏ i, if x.1 i=y.1 i then (1 : ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha)
    simp [hzero,Prod.ext_iff,hr]

theorem criticalColumnTensor_adjoint {j D : ℕ} (W : Fin j → Matrix Bool Bool ℂ)
    (P Q : Matrix (Fin D) (Fin D) ℂ) :
    (criticalColumnTensor W P Q)ᴴ = criticalColumnTensor (fun i => (W i)ᴴ) Pᴴ Qᴴ := by
  ext x y
  simp only [criticalColumnTensor,Matrix.conjTranspose_apply,Matrix.of_apply,StarMul.star_mul,star_prod]
  ring

theorem criticalColumnTensor_scan {j D : ℕ} (L : ℕ)
    (W : Fin L → Fin j → Matrix Bool Bool ℂ)
    (P Q : Fin L → Matrix (Fin D) (Fin D) ℂ) :
    scanMatrixProduct L (fun x => criticalColumnTensor (W x) (P x) (Q x)) =
      criticalColumnTensor (fun i => scanMatrixProduct L (fun x => W x i))
        (scanMatrixProduct L P) (scanMatrixProduct L Q) := by
  induction L with
  | zero => simp only [scanMatrixProduct,criticalColumnTensor_one]
  | succ L ih => simp only [scanMatrixProduct,ih,criticalColumnTensor_mul]

end CornerActualScan
end IsingInAField
