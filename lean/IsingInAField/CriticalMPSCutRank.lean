import IsingInAField.CriticalParitySectorRank
import IsingInAField.CornerScanProduct

open Matrix
open scoped BigOperators

namespace IsingInAField
namespace CornerActualScan

/-- The rank of a finite sum of separable tensors is at most the number
of retained virtual-index configurations. -/
theorem criticalMPS_rank_of_separated_sum {X Y B : Type*}
    [Fintype X] [Fintype Y] [Fintype B]
    (f : B → X → ℂ) (g : B → Y → ℂ) :
    (Matrix.of fun x y => ∑ b, f b x * g b y).rank ≤ Fintype.card B := by
  classical
  let P : Matrix X B ℂ := Matrix.of fun x b => f b x
  let Q : Matrix B Y ℂ := Matrix.of g
  change (P*Q).rank ≤ _
  exact (Matrix.rank_mul_le_left P Q).trans P.rank_le_card_width

/-- One virtual index per block of a closed transfer word. -/
theorem criticalMPS_cyclic_trace {B : Type*} [Fintype B] [DecidableEq B]
    (n : ℕ) (M : Fin (n+1) → Matrix B B ℂ) :
    Matrix.trace (scanMatrixProduct (n+1) M) =
      ∑ p : Fin (n+1) → B,
        (∏ t : Fin n, M t.castSucc (p t.castSucc) (p t.succ)) *
          M (Fin.last n) (p (Fin.last n)) (p 0) := by
  classical
  let W (p : Fin (n+2) → B) := ∏ t : Fin (n+1), M t (p t.castSucc) (p t.succ)
  have htrace : Matrix.trace (scanMatrixProduct (n+1) M) =
      ∑ p : Fin (n+2) → B, if p (Fin.last (n+1)) = p 0 then W p else 0 := by
    simp only [Matrix.trace, Matrix.diag_apply]
    simp_rw [scanMatrixProduct_eq_whole_path_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    rw [Finset.sum_eq_single (p 0)]
    · by_cases h : p (Fin.last (n+1)) = p 0 <;> simp [h,W]
    · intro x _ hx
      simp [Ne.symm hx]
    · simp
  rw [htrace, ← (Fin.snocEquiv (fun _ : Fin (n+2) => B)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  change (∑ b : B, if Fin.snoc (α := fun _ => B) p b (Fin.last (n+1)) = Fin.snoc (α := fun _ => B) p b 0
    then W (Fin.snoc (α := fun _ => B) p b) else 0) = _
  simp only [Fin.snoc_last, show (0 : Fin (n+2)) = (0 : Fin (n+1)).castSucc from rfl,
    Fin.snoc_castSucc]
  rw [Finset.sum_eq_single (p 0)]
  · simp only [if_true,W,Fin.prod_univ_castSucc,Fin.snoc_castSucc,Fin.snoc_last,
      Fin.succ_castSucc, Fin.succ_last]
    try congr
  · intro b _ h
    simp [h]
  · simp

/-- Each block is on precisely one side of the cut. Summing all retained
cycle bonds bounds the coefficient rank by the auxiliary dimension to the
number of blocks, for any side assignment. -/
theorem criticalMPS_block_trace_rank {B X Y : Type*}
    [Fintype B] [DecidableEq B] [Fintype X] [Fintype Y]
    (n : ℕ) (onLeft : Fin (n+1) → Bool)
    (U : Fin (n+1) → X → Matrix B B ℂ)
    (V : Fin (n+1) → Y → Matrix B B ℂ) :
    (Matrix.of fun x y => Matrix.trace (scanMatrixProduct (n+1) fun t =>
      if onLeft t then U t x else V t y)).rank ≤ (Fintype.card B)^(n+1) := by
  classical
  let next : Fin (n+1) → Fin (n+1) := Fin.lastCases 0 Fin.succ
  let left := Finset.univ.filter (fun t => onLeft t = true)
  let right := Finset.univ.filter (fun t => ¬ onLeft t = true)
  let f (p : Fin (n+1) → B) (x : X) := ∏ t ∈ left, U t x (p t) (p (next t))
  let g (p : Fin (n+1) → B) (y : Y) := ∏ t ∈ right, V t y (p t) (p (next t))
  have hf :
      (Matrix.of fun x y => Matrix.trace (scanMatrixProduct (n+1) fun t =>
        if onLeft t then U t x else V t y)) = Matrix.of fun x y => ∑ p, f p x * g p y := by
    ext x y
    simp only [Matrix.of_apply,criticalMPS_cyclic_trace]
    apply Finset.sum_congr rfl
    intro p _
    let w (t : Fin (n+1)) := (if onLeft t then U t x else V t y) (p t) (p (next t))
    have hw : (∏ t, w t) = f p x * g p y := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun t => onLeft t = true) w]
      congr 1
      · apply Finset.prod_congr rfl
        intro t ht
        simp only [left,Finset.mem_filter,Finset.mem_univ,true_and] at ht
        simp [w,ht]
      · apply Finset.prod_congr rfl
        intro t ht
        simp only [right,Finset.mem_filter,Finset.mem_univ,true_and] at ht
        simp [w,ht]
    rw [Fin.prod_univ_castSucc] at hw
    simpa only [w,next,Fin.lastCases_castSucc,Fin.lastCases_last] using hw
  rw [hf]
  simpa using criticalMPS_rank_of_separated_sum f g

end CornerActualScan
end IsingInAField
