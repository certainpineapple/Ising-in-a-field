import IsingInAField.CriticalCliffordVolume

open Matrix

namespace IsingInAField
namespace CornerActualScan

private def clifford_shuffleSign : ℕ → ℤ
  | 0 => 1
  | n+1 => clifford_shuffleSign n * (-1)^n

private theorem clifford_left_swap_product {ι R : Type*} [Ring R] (f : ι → R)
    (B : R) (w : List ι) (h : ∀ k ∈ w, B * f k = -(f k * B)) :
    B * (w.map f).prod = (-1 : ℤ)^w.length • ((w.map f).prod * B) := by
  induction w with
  | nil => simp
  | cons k w ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons]
    rw [← mul_assoc,h _ List.mem_cons_self,neg_mul,mul_assoc,
      ih (fun j hj => h j (List.mem_cons_of_mem k hj)),mul_smul_comm,mul_assoc]
    simp only [pow_succ',neg_mul,one_mul,neg_zsmul]

private theorem clifford_group_interleaved {ι R : Type*} [Ring R] (A B : ι → R)
    (h : ∀ j k, B j * A k = -(A k * B j)) (w : List ι) :
    (w.map (fun j => A j * B j)).prod =
      clifford_shuffleSign w.length • ((w.map A).prod * (w.map B).prod) := by
  induction w with
  | nil => simp [clifford_shuffleSign]
  | cons j w ih =>
    simp only [List.map_cons,List.prod_cons,List.length_cons,clifford_shuffleSign]
    rw [ih,mul_smul_comm, mul_assoc (A j),← mul_assoc (B j),
      clifford_left_swap_product A (B j) w (fun k _ => h j k),
      smul_mul_assoc,mul_smul_comm,smul_smul]
    congr 1
    simp only [mul_assoc]

private theorem clifford_product_smul {ι ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (A : ι → Matrix ρ ρ ℂ) (c : ℂ) (w : List ι) :
    (w.map (fun j => c • A j)).prod = c^w.length • (w.map A).prod := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [List.map_cons,List.prod_cons,ih,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      List.length_cons,pow_succ',List.map_cons,List.prod_cons]

/-- The full sign product is the original spin parity whenever the
product of the two orthogonal rotation determinants is +1. -/
theorem criticalRotatedSign_product_eq_parity {L : ℕ}
    (U V : Matrix (Fin L) (Fin L) ℝ) (hU : U * U.transpose = 1) (hV : V * V.transpose = 1)
    (hd : U.det * V.det = 1) :
    (List.ofFn (criticalRotatedSign U V)).prod = criticalSpinParity L := by
  let a (i : Fin L) := criticalRotatedMajorana U V (i,false)
  let b (i : Fin L) := criticalRotatedMajorana U V (i,true)
  let A (i : Fin L) := criticalMajorana (i,false)
  let B (i : Fin L) := criticalMajorana (i,true)
  let l := List.finRange L
  have hv (i j : Fin L) : b i * a j = -(a j * b i) :=
    criticalRotatedMajorana_swap U V hU hV _ _ (by simp)
  have hB (i j : Fin L) : B i * A j = -(A j * B i) := criticalMajorana_swap (by simp)
  have ha : (l.map a).prod = (U.det : ℂ) • (l.map A).prod := by
    simpa only [List.ofFn_eq_map,a,A,l,criticalRotatedMajorana,Bool.false_eq_true,if_false] using
      criticalRotatedMajorana_ordered_product L U hU false
  have hb : (l.map b).prod = (V.det : ℂ) • (l.map B).prod := by
    simpa only [List.ofFn_eq_map,b,B,l,criticalRotatedMajorana,if_true] using
      criticalRotatedMajorana_ordered_product L V hV true
  have hdet : (U.det : ℂ) * (V.det : ℂ) = 1 := by exact_mod_cast hd
  rw [List.ofFn_eq_map]
  change (l.map (fun j => -Complex.I • (a j * b j))).prod = _
  have he : (l.map (fun j => -Complex.I • (a j * b j))).prod =
      (l.map (fun j => -Complex.I • (A j * B j))).prod := by
    rw [clifford_product_smul,clifford_product_smul,clifford_group_interleaved a b hv,
      clifford_group_interleaved A B hB,ha,hb,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,hdet,one_smul]
  rw [he]
  have hz (i : Fin L) : -Complex.I • (A i*B i) = (criticalZSite i).map Complex.ofRealHom :=
    criticalMajorana_eq_ZSite i
  simp_rw [hz]
  have hdiag (i : Fin L) : (criticalZSite i).map Complex.ofRealHom =
      diagonal (fun s : Bits L => (chainSpin (s i) : ℂ)) := by
    ext s t
    by_cases h : s=t <;> simp [criticalZSite,Matrix.diagonal_apply,h]
  simp_rw [hdiag]
  have hprod (w : List (Fin L)) :
      (w.map (fun i => diagonal (fun s : Bits L => (chainSpin (s i) : ℂ)))).prod =
        diagonal (fun s : Bits L => (w.map (fun i => (chainSpin (s i) : ℂ))).prod) := by
    induction w with
    | nil => simp [Matrix.diagonal_one]
    | cons j w ih =>
      simp only [List.map_cons,List.prod_cons,ih,Matrix.diagonal_mul_diagonal]
  rw [hprod]
  ext s t
  change diagonal (fun a : Bits L => (l.map (fun i => (chainSpin (a i) : ℂ))).prod) s t =
    ∏ i : Fin L, diagonal (fun q => (chainSpin q : ℂ)) (s i) (t i)
  by_cases hs : s = t
  · subst t
    simp only [Matrix.diagonal_apply_eq,l,← List.ofFn_eq_map]
    exact List.prod_ofFn
  · obtain ⟨i,hi⟩ : ∃ i, s i ≠ t i := not_forall.mp (fun eq => hs (funext eq))
    rw [Matrix.diagonal_apply_ne _ hs]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.diagonal_apply_ne _ hi)

end CornerActualScan
end IsingInAField
