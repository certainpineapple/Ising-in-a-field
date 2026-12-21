import IsingInAField.CriticalInterfacePowerApproximation
import IsingInAField.CriticalPrefixHilbertSplit

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private noncomputable def criticalInterfaceDyadicCenter (b : ℕ) : ℝ :=
  (3/2)*(2 : ℝ)^b

def criticalInterfaceDyadicBlock {m : ℕ} (i : Fin m) : ℕ := Nat.log 2 (i.val+1)

private noncomputable def criticalInterfaceDyadicLeft (m k d : ℕ) :
    Matrix (Fin m) (Fin (k*d)) ℝ :=
  let e := (finProdFinEquiv : Fin k × Fin d ≃ Fin (k*d)).symm
  Matrix.of fun i r =>
    let b := (e r).1.val
    let j := (e r).2.val
    if criticalInterfaceDyadicBlock i = b then
      (criticalInterfaceDyadicCenter b-((i.val:ℝ)+1))^j
    else 0

private noncomputable def criticalInterfaceDyadicRight (n k d : ℕ) :
    Matrix (Fin (k*d)) (Fin n) ℝ :=
  let e := (finProdFinEquiv : Fin k × Fin d ≃ Fin (k*d)).symm
  Matrix.of fun r j =>
    (1/Real.pi) * ((criticalInterfaceDyadicCenter (e r).1.val+j.val)⁻¹)^((e r).2.val+1)

/-- Dyadic approximation to a rectangular interface, with all rows
beyond the retained dyadic blocks set to zero. -/
noncomputable def criticalInterfaceDyadic (m n k d : ℕ) : Matrix (Fin m) (Fin n) ℝ :=
  criticalInterfaceDyadicLeft m k d * criticalInterfaceDyadicRight n k d

theorem criticalInterfaceDyadic_power_rank (m n k d p : ℕ) :
    (Matrix.of fun i j => (criticalInterfaceDyadic m n k d i j)^p).rank ≤ (k*d)^p :=
  critical_entrywise_pow_rank _ _ p

theorem criticalInterfaceDyadic_zero {m n k d : ℕ} (i : Fin m) (j : Fin n)
    (hi : k ≤ criticalInterfaceDyadicBlock i) :
    criticalInterfaceDyadic m n k d i j = 0 := by
  rw [criticalInterfaceDyadic,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro r _
  have hh : criticalInterfaceDyadicBlock i ≠
      (((finProdFinEquiv : Fin k × Fin d ≃ Fin (k*d)).symm) r).1.val := by
    have := (((finProdFinEquiv : Fin k × Fin d ≃ Fin (k*d)).symm) r).1.isLt
    omega
  simp only [criticalInterfaceDyadicLeft,Matrix.of_apply,if_neg hh,zero_mul]

theorem criticalInterfaceDyadic_entry {m n k d : ℕ} (i : Fin m) (j : Fin n)
    (hi : criticalInterfaceDyadicBlock i < k) :
    |criticalInterfaceHilbert m n i j-criticalInterfaceDyadic m n k d i j| ≤
      (1/2 : ℝ)^d * criticalInterfaceHilbert m n i j := by
  classical
  let b : Fin k := ⟨criticalInterfaceDyadicBlock i,hi⟩
  let a : ℝ := (2 : ℝ)^b.val
  let c := criticalInterfaceDyadicCenter b.val
  let x (i : Fin m) : ℝ := i.val+1
  let y (j : Fin n) : ℝ := j.val
  have ha : 0 < a := by unfold a; positivity
  have hx : 0 < x i+y j := by unfold x y; positivity
  have hc : c = (3/2)*a := rfl
  have hA : a ≤ x i := by
    change (2 : ℝ)^Nat.log 2 (i.val+1) ≤ (i.val : ℝ)+1
    exact_mod_cast Nat.pow_log_le_self 2 (show i.val+1 ≠ 0 by omega)
  have hB : x i ≤ 2*a := by
    have h := Nat.lt_pow_succ_log_self (b := 2) (by decide) (i.val+1)
    rw [pow_succ'] at h
    change (i.val : ℝ)+1 ≤ 2*(2 : ℝ)^Nat.log 2 (i.val+1)
    exact_mod_cast h.le
  have hcj : 0 < c+y j := by rw [hc]; unfold y; positivity
  have hratio : |c-x i| ≤ (1/2)*(c+y j) := by
    rw [abs_le,hc]
    have hj : 0 ≤ y j := by unfold y; positivity
    generalize a = aa at *
    generalize x i = xx at *
    generalize y j = yy at *
    constructor <;> linarith only [hA,hB,ha,hj]
  have hM : criticalInterfaceDyadic m n k d i j = criticalInterfaceRectangleApproximation x y c d i j := by
    rw [criticalInterfaceDyadic,Matrix.mul_apply,criticalInterfaceRectangleApproximation,Matrix.mul_apply]
    rw [← (finProdFinEquiv : Fin k × Fin d ≃ Fin (k*d)).sum_comp, Fintype.sum_prod_type,Finset.sum_eq_single b]
    · apply Finset.sum_congr rfl
      intro t _
      simp only [criticalInterfaceDyadicLeft,criticalInterfaceDyadicRight,Equiv.symm_apply_apply,
        Matrix.of_apply,if_pos (show criticalInterfaceDyadicBlock i = b.val from rfl)]
      rfl
    · intro s _ hs
      have he : criticalInterfaceDyadicBlock i ≠ s.val := fun h => hs (Fin.ext h.symm)
      simp only [criticalInterfaceDyadicLeft,Equiv.symm_apply_apply,Matrix.of_apply,if_neg he,zero_mul,Finset.sum_const_zero]
    · simp
  rw [hM]
  simp only [criticalInterfaceHilbert,Matrix.of_apply]
  have hh : (i.val : ℝ)+j.val+1=x i+y j := by unfold x y; ring
  rw [hh]
  exact criticalInterfaceRectangleApproximation_entry x y c d i j hx hcj hratio

end CornerActualScan
end IsingInAField
