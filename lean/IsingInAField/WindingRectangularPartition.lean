import IsingInAField.WindingPeriodicRows

open scoped BigOperators Matrix

namespace IsingInAField

private def windingNextRow {n : ℕ} (r : Fin n) : Fin n :=
  ⟨(r.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt)⟩

private def windingPathHeadTail (m : ℕ) (A : Type*) :
    (Fin (m+1) → A) ≃ A × (Fin m → A) where
  toFun p := (p 0, fun i => p i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv p := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  right_inv p := by
    apply Prod.ext
    · simp
    · funext i
      simp

private def windingOpenRow {A : Type*} {m : ℕ} (a b : A)
    (p : Fin m → A) (r : ℕ) : A :=
  if r = 0 then a else if h : 0 < r ∧ r ≤ m then p ⟨r-1, by omega⟩ else b

private theorem windingOpenRow_zero {A : Type*} {m : ℕ} (a b : A)
    (p : Fin m → A) : windingOpenRow a b p 0 = a := by
  simp [windingOpenRow]

private theorem windingOpenRow_tail {A : Type*} {m : ℕ} (a b : A)
    (p : Fin (m+1) → A) (r : ℕ) :
    windingOpenRow a b p (r+1) = windingOpenRow (p 0) b (fun i : Fin m => p i.succ) r := by
  rcases r.eq_zero_or_pos with rfl | hr
  · simp [windingOpenRow]
  · by_cases h : r ≤ m
    · rw [windingOpenRow, if_neg (by omega), dif_pos (by omega),
        windingOpenRow, if_neg hr.ne', dif_pos ⟨hr,h⟩]
      apply congrArg p
      apply Fin.ext
      change r+1-1 = r-1+1
      omega
    · rw [windingOpenRow, if_neg (by omega), dif_neg (by omega),
        windingOpenRow, if_neg hr.ne', dif_neg (by omega)]

private theorem windingOpenRow_eq_closed {A : Type*} {m : ℕ} (p : Fin (m+1) → A)
    (r : Fin (m+1)) :
    windingOpenRow (p 0) (p 0) (fun i : Fin m => p i.succ) r.val = p r := by
  rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨i,rfl⟩
  · exact windingOpenRow_zero _ _ _
  · rw [windingOpenRow, if_neg (by simp), dif_pos (by have := i.isLt; simp; omega)]
    apply congrArg p
    exact Fin.ext (by simp)

private theorem windingOpenRow_succ_eq_closed {A : Type*} {m : ℕ} (p : Fin (m+1) → A)
    (r : Fin (m+1)) :
    windingOpenRow (p 0) (p 0) (fun i : Fin m => p i.succ) (r.val+1) =
      p (windingNextRow r) := by
  by_cases hr : r.val+1 < m+1
  · have he : (windingNextRow r).val = r.val+1 := Nat.mod_eq_of_lt hr
    rw [← he, windingOpenRow_eq_closed]
  · have hlast : r.val+1 = m+1 := by have := r.isLt; omega
    have hz : windingNextRow r = 0 := Fin.ext (by
      change (r.val+1) % (m+1) = 0
      rw [hlast, Nat.mod_self])
    rw [hlast,hz]
    simp [windingOpenRow]

private def windingPathWeight {R : Type*} [Monoid R] {A : Type*}
    (L : Matrix A A R) :
    (m : ℕ) → A → A →
      (Fin m → A) → R
  | 0, a, b, _ => L a b
  | m+1, a, b, p => L a (p 0) * windingPathWeight L m (p 0) b (fun j => p j.succ)

/-- Matrix powers sum products along all paths with the prescribed endpoints
and freely chosen intermediate rows. -/
private theorem windingPow_eq_path_sum {R : Type*} [Semiring R] {A : Type*} [Fintype A] [DecidableEq A]
    (L : Matrix A A R)
    (m : ℕ) (a b : A) :
    (L^(m+1)) a b = ∑ p : Fin m → A, windingPathWeight L m a b p := by
  classical
  induction m generalizing a with
  | zero =>
    rw [zero_add, pow_one]
    simp [windingPathWeight, Fintype.sum_unique]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    symm
    apply Fintype.sum_equiv (windingPathHeadTail m A)
    intro p
    rfl


private theorem windingPathWeight_eq_prod {A : Type*} {m : ℕ}
    (M : Matrix A A ℝ) (a b : A) (p : Fin m → A) :
    windingPathWeight M m a b p = ∏ r : Fin (m+1),
      M (windingOpenRow a b p r.val) (windingOpenRow a b p (r.val+1)) := by
  induction m generalizing a with
  | zero => simp [windingPathWeight, Fin.prod_univ_one, windingOpenRow]
  | succ m ih =>
    rw [windingPathWeight, Fin.prod_univ_succ, ih]
    simp only [Fin.val_zero, windingOpenRow_zero, windingOpenRow_tail, Fin.val_succ]

theorem winding_trace_eq_cyclic_rows {A : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix A A ℝ) (m : ℕ) :
    Matrix.trace (M^(m+1)) =
      ∑ p : Fin (m+1) → A, ∏ r : Fin (m+1), M (p r) (p (windingNextRow r)) := by
  classical
  unfold Matrix.trace
  simp_rw [Matrix.diag_apply, windingPow_eq_path_sum]
  rw [← Fintype.sum_prod_type']
  symm
  apply Fintype.sum_equiv (windingPathHeadTail m A)
  intro p
  simp [windingPathHeadTail, windingPathWeight_eq_prod,
    windingOpenRow_eq_closed, windingOpenRow_succ_eq_closed]

/-- The reduced partition sum over periodic rectangular spin configurations.
Each row encodes the width-many spins as bits. Each consecutive row pair
contributes the vertical broken bonds, and the destination row contributes
its horizontal periodic broken bonds and its negative spins. -/
noncomputable def windingReducedPeriodicPartition (w m : ℕ) : ℝ :=
  ∑ p : Fin (m+1) → Fin (2^w),
    ∏ r : Fin (m+1),
      (1/2)^windingRowDist w (p r) (p (windingNextRow r)) *
      (1/2)^windingRowDist w (p (windingNextRow r)) (windingRowRotate w (p (windingNextRow r))) *
      (31/32)^windingRowWeight w (p (windingNextRow r))

theorem windingReducedPeriodicPartition_eq_trace (w m : ℕ) :
    windingReducedPeriodicPartition w m = Matrix.trace ((windingReducedMatrix w)^(m+1)) := by
  rw [winding_trace_eq_cyclic_rows]
  rfl

theorem windingObstructionPeriodicPressure_eq_partition (w m : ℕ) (reference : ℝ) :
    windingObstructionPeriodicPressure w (m+1) reference =
      reference + Real.log (windingReducedPeriodicPartition w m) / (w*(m+1) : ℕ) := by
  rw [windingReducedPeriodicPartition_eq_trace]
  rfl

end IsingInAField
