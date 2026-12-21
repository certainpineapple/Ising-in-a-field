import IsingInAField.CriticalCliffordVolume
import Mathlib.Data.Nat.Choose.Basic

open Matrix

namespace IsingInAField
namespace CornerActualScan

private theorem critical_clifford_move {A : Type*} [Ring A] [Algebra ℂ A]
    (x : A) (v : List A) (h : ∀ y ∈ v, x*y = -(y*x)) :
    x*v.prod = (-1 : ℂ)^v.length • (v.prod*x) := by
  induction v with
  | nil => simp
  | cons y v ih =>
    simp only [List.prod_cons,List.length_cons]
    rw [← mul_assoc,h y (by simp),neg_mul,mul_assoc,
      ih (fun a ha => h a (List.mem_cons_of_mem y ha)),mul_smul_comm,
      ← neg_smul,pow_succ',neg_mul,one_mul,mul_assoc]

/-- Separating the two Majorana flavors produces one minus sign for
each pair of distinct rows, as in the Gaussian projector expansion. -/
theorem critical_clifford_group_pairs {ι A : Type*} [Ring A] [Algebra ℂ A]
    (a b : ι → A) (v : List ι) (hv : v.Nodup)
    (h : ∀ i j, i ≠ j → b i*a j = -(a j*b i)) :
    (v.map (fun i => a i*b i)).prod =
      (-1 : ℂ)^(v.length.choose 2) • ((v.map a).prod * (v.map b).prod) := by
  induction v with
  | nil => simp
  | cons i v ih =>
    have hnd := List.nodup_cons.mp hv
    have hm : b i * (v.map a).prod =
        (-1 : ℂ)^v.length • ((v.map a).prod * b i) := by
      rw [← List.length_map a]
      apply critical_clifford_move
      intro y hy
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
      exact h i j (fun hij => hnd.1 (hij.symm ▸ hj))
    simp only [List.map_cons,List.prod_cons,List.length_cons]
    rw [ih hnd.2,mul_smul_comm,mul_assoc (a i) (b i),
      ← mul_assoc (b i),hm,smul_mul_assoc,mul_smul_comm,smul_smul,
      ← pow_add]
    have hc : v.length.choose 2+v.length = (v.length+1).choose 2 := by
      rw [show (2 : ℕ) = 1+1 by rfl, Nat.choose_succ_succ',Nat.choose_one_right,add_comm]
    rw [hc]
    simp only [mul_assoc]

end CornerActualScan
end IsingInAField
