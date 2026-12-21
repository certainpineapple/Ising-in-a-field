import IsingInAField.CriticalRotatedMajorana
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

private theorem clifford_word_swap_across {ι R : Type*} [Ring R]
    (f : ι → R) (p : ι) (w : List ι)
    (h : ∀ q ∈ w, f p * f q = -(f q * f p)) :
    f p * (w.map f).prod = (-1 : ℤ)^w.length • ((w.map f).prod * f p) := by
  induction w with
  | nil => simp
  | cons q w ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons]
    rw [← mul_assoc, h q List.mem_cons_self,neg_mul,mul_assoc,
      ih (fun a ha => h a (List.mem_cons_of_mem q ha)),mul_smul_comm,mul_assoc]
    simp only [pow_succ',neg_mul,one_mul,neg_zsmul]

private theorem clifford_word_swap_middle {ι R : Type*} [Ring R]
    (f : ι → R) (a b : ι) (m : List ι)
    (hab : f b * f a = -(f a * f b))
    (ha : ∀ c ∈ m, f a * f c = -(f c * f a))
    (hb : ∀ c ∈ m, f b * f c = -(f c * f b)) :
    f b * (m.map f).prod * f a = -(f a * (m.map f).prod * f b) := by
  let W := (m.map f).prod
  let k := (-1 : ℤ)^m.length
  change f b * W * f a = -(f a * W * f b)
  calc
    _ = k • ((W * f b) * f a) := by rw [show f b * W = k • (W*f b) from
      clifford_word_swap_across f b m hb,smul_mul_assoc]
    _ = -(k • ((W * f a) * f b)) := by
      rw [mul_assoc W (f b),hab,mul_neg,smul_neg,mul_assoc W (f a)]
    _ = _ := by
      rw [← smul_mul_assoc,← (show f a * W = k • (W*f a) from clifford_word_swap_across f a m ha)]

private theorem clifford_word_map_swap_ordered {ι R : Type*} [DecidableEq ι] [Ring R]
    (f : ι → R) (a b : ι) (hab : a ≠ b) (l m r : List ι)
    (hn : (l ++ a :: (m ++ b :: r)).Nodup)
    (h : ∀ a b : ι, a ≠ b → f a * f b = -(f b * f a)) :
    ((l ++ a :: (m ++ b :: r)).map (fun i => f (Equiv.swap a b i))).prod =
      -((l ++ a :: (m ++ b :: r)).map f).prod := by
  have hl (c : ι) (hc : c ∈ l) : c ≠ a ∧ c ≠ b := by
    have hh := List.disjoint_of_nodup_append hn hc
    exact ⟨fun he => hh (by simp [he]),fun he => hh (by simp [he])⟩
  have hrest := List.nodup_cons.mp (List.nodup_append.mp hn).2.1
  have hm (c : ι) (hc : c ∈ m) : c ≠ a ∧ c ≠ b :=
    ⟨fun he => hrest.1 (by simp [← he,hc]),
      fun he => (List.disjoint_of_nodup_append hrest.2 hc) (by simp [he])⟩
  have htail := List.nodup_cons.mp (List.nodup_append.mp hrest.2).2.1
  have hr (c : ι) (hc : c ∈ r) : c ≠ a ∧ c ≠ b :=
    ⟨fun he => hrest.1 (by simp [← he,hc]),fun he => htail.1 (he ▸ hc)⟩
  have hmapeq (w : List ι) (hw : ∀ c ∈ w, c ≠ a ∧ c ≠ b) :
      w.map (fun i => f (Equiv.swap a b i)) = w.map f := by
    apply List.map_congr_left
    intro c hc
    rw [Equiv.swap_apply_of_ne_of_ne (hw c hc).1 (hw c hc).2]
  simp only [List.map_append,List.map_cons,Equiv.swap_apply_left,Equiv.swap_apply_right,
    hmapeq l hl,hmapeq m hm,hmapeq r hr,List.prod_append,List.prod_cons]
  have hmid := clifford_word_swap_middle f a b m (h b a hab.symm)
    (fun q hq => h a q (hm q hq).1.symm) (fun q hq => h b q (hm q hq).2.symm)
  calc
    _ = (l.map f).prod * (f b * (m.map f).prod * f a) * (r.map f).prod := by
      simp only [mul_assoc]
    _ = -((l.map f).prod * (f a * (m.map f).prod * f b) * (r.map f).prod) := by
      rw [hmid,mul_neg,neg_mul]
    _ = _ := by simp only [mul_assoc]

private theorem clifford_word_map_swap {ι R : Type*} [DecidableEq ι] [Ring R]
    (f : ι → R) (a b : ι) (hab : a ≠ b) (w : List ι) (hn : w.Nodup)
    (ha : a ∈ w) (hb : b ∈ w)
    (h : ∀ a b : ι, a ≠ b → f a * f b = -(f b * f a)) :
    (w.map (fun i => f (Equiv.swap a b i))).prod = -(w.map f).prod := by
  obtain ⟨l,r,he⟩ := List.append_of_mem ha
  rw [he,List.mem_append,List.mem_cons] at hb
  rcases hb with hb | hb | hb
  · obtain ⟨l,m,hm⟩ := List.append_of_mem hb
    rw [he,hm,List.append_assoc] at hn ⊢
    rw [Equiv.swap_comm a b]
    exact clifford_word_map_swap_ordered f b a hab.symm _ _ _ hn h
  · exact False.elim (hab hb.symm)
  · obtain ⟨m,r,hm⟩ := List.append_of_mem hb
    rw [he,hm] at hn ⊢
    exact clifford_word_map_swap_ordered f a b hab _ _ _ hn h

/-- Reordering a full word of pairwise anticommuting operators gives the
sign of the permutation. -/
theorem clifford_ordered_product_perm {n : ℕ} {R : Type*} [Ring R]
    (f : Fin n → R) (h : ∀ i j, i ≠ j → f i * f j = -(f j * f i)) (σ : Equiv.Perm (Fin n)) :
    (List.ofFn (fun j => f (σ j))).prod = Equiv.Perm.sign σ • (List.ofFn f).prod := by
  induction σ using Equiv.Perm.swap_induction_on' with
  | one => simp
  | mul_swap π a b hab ih =>
    have hp := clifford_word_map_swap (fun j => f (π j)) a b hab (List.finRange n)
      (List.nodup_finRange n) (by simp) (by simp)
      (fun i j hij => h _ _ (fun he => hij (π.injective he)))
    simp only [List.ofFn_eq_map,Equiv.Perm.mul_apply] at ih ⊢
    rw [hp,ih,map_mul,Equiv.Perm.sign_swap hab,mul_comm (Equiv.Perm.sign π),MulAction.mul_smul]
    simp [Units.smul_def]

end CornerActualScan
end IsingInAField
