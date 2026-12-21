import IsingInAField.CornerConeGraph
import Mathlib.Analysis.Analytic.Constructions

open scoped BigOperators Matrix

namespace IsingInAField
namespace CornerActualScan

private def coneCyclePathHeadTail (m : ℕ) (A : Type*) :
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

private def coneCycleOpenRow {A : Type*} {m : ℕ} (a b : A)
    (p : Fin m → A) (r : ℕ) : A :=
  if r = 0 then a else if h : 0 < r ∧ r ≤ m then p ⟨r-1, by omega⟩ else b

private theorem coneCycleOpenRow_zero {A : Type*} {m : ℕ} (a b : A)
    (p : Fin m → A) : coneCycleOpenRow a b p 0 = a := by
  simp [coneCycleOpenRow]

private theorem coneCycleOpenRow_tail {A : Type*} {m : ℕ} (a b : A)
    (p : Fin (m+1) → A) (r : ℕ) :
    coneCycleOpenRow a b p (r+1) = coneCycleOpenRow (p 0) b (fun i : Fin m => p i.succ) r := by
  rcases r.eq_zero_or_pos with rfl | hr
  · simp [coneCycleOpenRow]
  · by_cases h : r ≤ m
    · rw [coneCycleOpenRow, if_neg (by omega), dif_pos (by omega),
        coneCycleOpenRow, if_neg hr.ne', dif_pos ⟨hr,h⟩]
      apply congrArg p
      apply Fin.ext
      change r+1-1 = r-1+1
      omega
    · rw [coneCycleOpenRow, if_neg (by omega), dif_neg (by omega),
        coneCycleOpenRow, if_neg hr.ne', dif_neg (by omega)]

private theorem coneCycleOpenRow_eq_closed {A : Type*} {m : ℕ} (p : Fin (m+1) → A)
    (r : Fin (m+1)) :
    coneCycleOpenRow (p 0) (p 0) (fun i : Fin m => p i.succ) r.val = p r := by
  rcases Fin.eq_zero_or_eq_succ r with rfl | ⟨i,rfl⟩
  · exact coneCycleOpenRow_zero _ _ _
  · rw [coneCycleOpenRow, if_neg (by simp), dif_pos (by have := i.isLt; simp; omega)]
    apply congrArg p
    exact Fin.ext (by simp)

private theorem coneCycleOpenRow_succ_eq_closed {A : Type*} {m : ℕ} (p : Fin (m+1) → A)
    (r : Fin (m+1)) :
    coneCycleOpenRow (p 0) (p 0) (fun i : Fin m => p i.succ) (r.val+1) =
      p (coneNext r) := by
  by_cases hr : r.val+1 < m+1
  · have he : (coneNext r).val = r.val+1 := Nat.mod_eq_of_lt hr
    rw [← he, coneCycleOpenRow_eq_closed]
  · have hlast : r.val+1 = m+1 := by have := r.isLt; omega
    have hz : coneNext r = 0 := Fin.ext (by
      change (r.val+1) % (m+1) = 0
      rw [hlast, Nat.mod_self])
    rw [hlast,hz]
    simp [coneCycleOpenRow]

private def coneCyclePathWeight {R : Type*} [Monoid R] {A : Type*}
    (L : Matrix A A R) :
    (m : ℕ) → A → A →
      (Fin m → A) → R
  | 0, a, b, _ => L a b
  | m+1, a, b, p => L a (p 0) * coneCyclePathWeight L m (p 0) b (fun j => p j.succ)

/-- Matrix powers sum products along all paths with the prescribed endpoints
and freely chosen intermediate rows. -/
private theorem coneCyclePow_eq_path_sum {R : Type*} [Semiring R] {A : Type*} [Fintype A] [DecidableEq A]
    (L : Matrix A A R)
    (m : ℕ) (a b : A) :
    (L^(m+1)) a b = ∑ p : Fin m → A, coneCyclePathWeight L m a b p := by
  classical
  induction m generalizing a with
  | zero =>
    rw [zero_add, pow_one]
    simp [coneCyclePathWeight, Fintype.sum_unique]
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih, Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    symm
    apply Fintype.sum_equiv (coneCyclePathHeadTail m A)
    intro p
    rfl


private theorem coneCyclePathWeight_eq_prod {R : Type*} [CommSemiring R] {A : Type*} {m : ℕ}
    (M : Matrix A A R) (a b : A) (p : Fin m → A) :
    coneCyclePathWeight M m a b p = ∏ r : Fin (m+1),
      M (coneCycleOpenRow a b p r.val) (coneCycleOpenRow a b p (r.val+1)) := by
  induction m generalizing a with
  | zero => simp [coneCyclePathWeight, Fin.prod_univ_one, coneCycleOpenRow]
  | succ m ih =>
    rw [coneCyclePathWeight, Fin.prod_univ_succ, ih]
    simp only [Fin.val_zero, coneCycleOpenRow_zero, coneCycleOpenRow_tail, Fin.val_succ]

theorem coneCycle_trace_eq_cyclic_rows {R : Type*} [CommSemiring R] {A : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix A A R) (m : ℕ) :
    Matrix.trace (M^(m+1)) =
      ∑ p : Fin (m+1) → A, ∏ r : Fin (m+1), M (p r) (p (coneNext r)) := by
  classical
  unfold Matrix.trace
  simp_rw [Matrix.diag_apply, coneCyclePow_eq_path_sum]
  rw [← Fintype.sum_prod_type']
  symm
  apply Fintype.sum_equiv (coneCyclePathHeadTail m A)
  intro p
  simp [coneCyclePathHeadTail, coneCyclePathWeight_eq_prod,
    coneCycleOpenRow_eq_closed, coneCycleOpenRow_succ_eq_closed]

/-- Moving the cut across one rectangular factor preserves the trace of
each positive power of the alternating product. -/
private theorem coneTrace_mul_swap {R ι τ : Type*} [CommSemiring R]
    [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    (P : Matrix ι τ R) (Q : Matrix τ ι R) (m : ℕ) :
    Matrix.trace ((P * Q)^(m+1)) = Matrix.trace ((Q * P)^(m+1)) := by
  have hinter (j : ℕ) : (P * Q)^j * P = P * (Q * P)^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      simp only [pow_succ]
      calc
        ((P * Q)^j * (P * Q)) * P = ((P * Q)^j * P) * (Q * P) := by
          simp only [Matrix.mul_assoc]
        _ = P * ((Q * P)^j * (Q * P)) := by rw [ih, Matrix.mul_assoc]
  rw [pow_succ, ← Matrix.mul_assoc, hinter, Matrix.mul_assoc, Matrix.trace_mul_comm,
    Matrix.mul_assoc, ← pow_succ]

open Matrix in
private theorem coneCycle_configuration_matrix {R ι τ : Type*} [CommSemiring R]
    [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    (bottom left : τ → ι) (weight : τ → R) (B : Matrix ι ι R) (m : ℕ) :
    let C : Matrix ι ι R := Matrix.of fun a b => ∑ σ,
      (if bottom σ = a then 1 else 0) * (if left σ = b then 1 else 0) * weight σ
    let K : Matrix τ τ R := Matrix.of fun σ σ' => weight σ * B (left σ) (bottom σ')
    trace ((C * B)^(m+1)) = trace (K^(m+1)) := by
  classical
  let C : Matrix ι ι R := Matrix.of fun a b => ∑ σ,
    (if bottom σ = a then 1 else 0) * (if left σ = b then 1 else 0) * weight σ
  let K : Matrix τ τ R := Matrix.of fun σ σ' => weight σ * B (left σ) (bottom σ')
  let P : Matrix ι τ R := Matrix.of fun a σ => if bottom σ = a then 1 else 0
  let Q : Matrix τ ι R := Matrix.of fun σ b => weight σ * B (left σ) b
  change trace ((C * B)^(m+1)) = trace (K^(m+1))
  have hPQ : C * B = P * Q := by
    ext a b
    simp only [Matrix.mul_apply, C, P, Q, Matrix.of_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro σ _
    rw [Finset.sum_eq_single (left σ)]
    · simp [mul_assoc]
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have hQP : Q * P = K := by
    ext σ σ'
    simp only [Matrix.mul_apply, Q, P, K, Matrix.of_apply]
    rw [Finset.sum_eq_single (bottom σ')]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  rw [hPQ,coneTrace_mul_swap,hQP]

/-- The physical bare corner with complex-valued, site-specific activities. -/
noncomputable def coneBareCorner (N : ℕ) (q : ℝ) (x : V (N+1) → ℂ) :
    Matrix (Bits (N+1)) (Bits (N+1)) ℂ :=
  (cornerMatrix (Nat.succ_pos N) (cornerPlusExteriorSite (q : ℂ))
    (fun _ _ => cornerSpinBond (q : ℂ))).map (MvPolynomial.eval x)

private theorem coneBareCorner_eq_sum (N : ℕ) (q : ℝ) (x : V (N+1) → ℂ)
    (a b : Bits (N+1)) :
    coneBareCorner N q x a b =
      ∑ σ : V (N+1) → Bool,
        (if (fun i => σ (i,0)) = a then 1 else (0 : ℂ)) *
        (if (fun i => σ (0,i)) = b then 1 else 0) * coneLocalWeight q x σ := by
  classical
  have heval (v : V (N+1)) (s : Bool) :
      MvPolynomial.eval x
        (CornerSeparated.siteActivity v (cornerPlusExteriorSite (q : ℂ) v s) s) =
        cornerPlusExteriorSite (q : ℂ) v s * (if s then x v else 1) := by
    cases s <;> simp [CornerSeparated.siteActivity,bitOccupation]
  unfold coneBareCorner cornerMatrix CornerPhysical.cornerMinor coneLocalWeight
  simp only [Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
    MvPolynomial.eval_C, map_prod, heval, id_eq, funext_iff, mul_assoc]
  rfl

private noncomputable def coneBasis (N : ℕ) (q : ℝ) :
    Matrix (Bits (N+1)) (Bits (N+1)) ℂ :=
  (cornerBasisMatrix (N+1) q (Real.sqrt (1-q^2))).map Complex.ofRealHom

private noncomputable def coneSeam (N : ℕ) (q : ℝ) :
    Matrix (Bits (N+1)) (Bits (N+1)) ℂ :=
  Matrix.of fun a b => ∏ i, cornerSpinBond (q : ℂ) (a i) (b i)

private theorem coneBasis_overlap (N : ℕ) (q : ℝ) (hq : q^2 ≤ 1) :
    (coneBasis N q).transpose * coneBasis N q = coneSeam N q := by
  let W := cornerBasisMatrix (N+1) q (Real.sqrt (1-q^2))
  change Complex.ofRealHom.mapMatrix W.transpose * Complex.ofRealHom.mapMatrix W = _
  rw [← map_mul]
  ext a b
  change (↑((W.transpose * W) a b) : ℂ) = _
  rw [corner_basis_overlap (N+1) q hq a b]
  simp only [coneSeam, Matrix.of_apply, Complex.ofReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  by_cases h : a i = b i <;> simp [cornerSpinBond,h]

/-- The graded corner with site-specific complex activities. -/
noncomputable def coneCornerMatrix (N : ℕ) (q : ℝ) (x : V (N+1) → ℂ) :
    Matrix (Bits (N+1)) (Bits (N+1)) ℂ :=
  coneBasis N q * coneBareCorner N q x * (coneBasis N q).transpose

/-- The manuscript's (Z_{N,ell}), with side length (N+1) and
(ell=m+1) in the Lean indexing. -/
noncomputable def coneZ (N m : ℕ) (q : ℝ) (x : ℂ) : ℂ :=
  Matrix.trace ((coneCornerMatrix N q (fun _ => x))^(m+1))

set_option maxHeartbeats 2000000 in
/-- The trace is precisely the normalized multigraph partition sum on the
cyclically glued physical corners. -/
theorem coneZ_eq_coneActivityPartition (N m : ℕ) (q : ℝ) (hq : q^2 ≤ 1) (x : ℂ) :
    coneZ N m q x = coneActivityPartition N m q (fun _ => x) := by
  classical
  let C := coneBareCorner N q (fun _ => x)
  let W := coneBasis N q
  let B := coneSeam N q
  let K : Matrix (V (N+1) → Bool) (V (N+1) → Bool) ℂ :=
    Matrix.of fun σ σ' => coneLocalWeight q (fun _ => x) σ *
      ∏ i : Fin (N+1), cornerSpinBond (q : ℂ) (σ (0,i)) (σ' (i,0))
  have hC : C = Matrix.of (fun a b => ∑ σ : V (N+1) → Bool,
    (if (fun i => σ (i,0)) = a then 1 else (0 : ℂ)) *
    (if (fun i => σ (0,i)) = b then 1 else 0) * coneLocalWeight q (fun _ => x) σ) := by
    ext a b
    exact coneBareCorner_eq_sum N q _ a b
  calc
    coneZ N m q x = Matrix.trace ((W * (C * W.transpose))^(m+1)) := by
      unfold coneZ coneCornerMatrix
      rw [Matrix.mul_assoc]
    _ = Matrix.trace (((C * W.transpose) * W)^(m+1)) :=
      coneTrace_mul_swap W (C * W.transpose) m
    _ = Matrix.trace ((C * B)^(m+1)) := by
      rw [Matrix.mul_assoc]
      change _ = Matrix.trace ((C * coneSeam N q)^(m+1))
      rw [show W.transpose * W = coneSeam N q from coneBasis_overlap N q hq]
    _ = Matrix.trace (K^(m+1)) := by
      rw [hC]
      exact coneCycle_configuration_matrix (ι := Bits (N+1)) (τ := V (N+1) → Bool)
        (fun σ i => σ (i,0)) (fun σ i => σ (0,i)) (coneLocalWeight q (fun _ => x)) B m
    _ = coneActivityPartition N m q (fun _ => x) := by
      rw [coneCycle_trace_eq_cyclic_rows,coneActivityPartition_eq_sheet_sum]
      rfl

theorem coneZ_ne_zero (N m : ℕ) (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (x : ℂ) (hx : ‖x‖ < 1) : coneZ N m q x ≠ 0 := by
  rw [coneZ_eq_coneActivityPartition N m q (by nlinarith)]
  exact coneActivityPartition_ne_zero N m q hq hq' _ (fun _ => hx)

/-- Normalized power trace (T_{N,ell}). -/
noncomputable def coneT (N m : ℕ) (q : ℝ) (x : ℂ) : ℂ :=
  coneZ N m q x / coneZ N 0 q x ^ (m+1)

theorem coneT_ne_zero (N m : ℕ) (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (x : ℂ) (hx : ‖x‖ < 1) : coneT N m q x ≠ 0 :=
  div_ne_zero (coneZ_ne_zero N m q hq hq' x hx)
    (pow_ne_zero _ (coneZ_ne_zero N 0 q hq hq' x hx))

/-- The ratio is the trace of the normalized matrix taken to its indicated
power, including the manuscript's denominator equal to the one-sheet trace. -/
theorem coneT_eq_trace_normalized (N m : ℕ) (q : ℝ) (x : ℂ) :
    coneT N m q x =
      Matrix.trace (((coneZ N 0 q x)⁻¹ • coneCornerMatrix N q (fun _ => x))^(m+1)) := by
  rw [smul_pow, Matrix.trace_smul, smul_eq_mul, inv_pow, mul_comm]
  rfl

theorem coneZ_analyticAt (N m : ℕ) (q : ℝ) (hq : q^2 ≤ 1) (x : ℂ) :
    AnalyticAt ℂ (coneZ N m q) x := by
  rw [show coneZ N m q = (fun z => coneActivityPartition N m q (fun _ => z)) from
    funext (coneZ_eq_coneActivityPartition N m q hq)]
  unfold coneActivityPartition indexedActivityPartition
  apply Finset.analyticAt_sum
  intro S _
  apply AnalyticAt.mul analyticAt_const
  apply Finset.analyticAt_prod
  intro v _
  cases v with
  | none => exact analyticAt_const
  | some v => exact analyticAt_id

theorem coneT_analyticAt (N m : ℕ) (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (x : ℂ) (hx : ‖x‖ < 1) : AnalyticAt ℂ (coneT N m q) x := by
  have hq'' : q^2 ≤ 1 := by nlinarith
  exact (coneZ_analyticAt N m q hq'' x).div ((coneZ_analyticAt N 0 q hq'' x).pow _)
    (pow_ne_zero _ (coneZ_ne_zero N 0 q hq hq' x hx))

/-- Closed seam contraction with separate activities in every sheet.
This permits a single marked activity without altering any edge weights. -/
noncomputable def coneMarkedTrace (N m : ℕ) (q : ℝ) (x : ConeSite N m → ℂ) : ℂ :=
  ∑ a : Fin (m+1) → Bits (N+1), ∏ d : Fin (m+1),
    (coneBareCorner N q (fun v => x (d,v)) * coneSeam N q) (a d) (a (coneNext d))

private theorem coneBareCorner_mul_seam (N : ℕ) (q : ℝ) (x : V (N+1) → ℂ)
    (a b : Bits (N+1)) :
    (coneBareCorner N q x * coneSeam N q) a b =
      ∑ σ : V (N+1) → Bool, (if (fun i => σ (i,0)) = a then 1 else 0) *
        (coneLocalWeight q x σ * coneSeam N q (fun i => σ (0,i)) b) := by
  classical
  simp only [Matrix.mul_apply, coneBareCorner_eq_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.sum_eq_single (fun i => σ (0,i))]
  · simp [mul_assoc]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

set_option maxHeartbeats 2000000 in
theorem coneMarkedTrace_eq_coneActivityPartition (N m : ℕ) (q : ℝ)
    (x : ConeSite N m → ℂ) :
    coneMarkedTrace N m q x = coneActivityPartition N m q x := by
  classical
  unfold coneMarkedTrace
  simp_rw [coneBareCorner_mul_seam]
  simp_rw [Fintype.prod_sum]
  rw [Finset.sum_comm, coneActivityPartition_eq_sheet_sum]
  apply Finset.sum_congr rfl
  intro σ _
  let a₀ : Fin (m+1) → Bits (N+1) := fun d i => σ d (i,0)
  rw [Finset.sum_eq_single a₀]
  · simp [a₀,coneSeam]
  · intro a _ ha
    obtain ⟨d, hd⟩ : ∃ d, a₀ d ≠ a d := by
      by_contra! h
      exact ha (funext h).symm
    apply Finset.prod_eq_zero (Finset.mem_univ d)
    simp [show (fun i => σ d (i,0)) ≠ a d from hd]
  · simp

theorem coneMarkedTrace_eq_coneZ (N m : ℕ) (q : ℝ) (hq : q^2 ≤ 1) (x : ℂ) :
    coneMarkedTrace N m q (fun _ => x) = coneZ N m q x := by
  rw [coneMarkedTrace_eq_coneActivityPartition, coneZ_eq_coneActivityPartition N m q hq]

end CornerActualScan
end IsingInAField
