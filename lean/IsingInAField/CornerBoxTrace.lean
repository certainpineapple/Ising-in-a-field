import IsingInAField.CornerRealGradeAsymptotic
import IsingInAField.PinnedLatticeBoltzmann
import IsingInAField.TranslationClassLogContribution
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.NoncommRing

namespace IsingInAField
namespace CornerActualScan

open Matrix

/-- Move the outside tensor factor around the trace so that each pair of
tensor factors sits on the seam between consecutive corners. -/
theorem corner_trace_four_seams {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W C : Matrix ι ι ℝ) :
    trace ((W * C * W.transpose)^4) = trace ((C * (W.transpose * W))^4) := by
  let B := W.transpose * W
  calc
    trace ((W * C * W.transpose)^4) =
        trace (W * (C * B * C * B * C * B * C * W.transpose)) := by
      congr 1
      dsimp [B]
      noncomm_ring
    _ = trace ((C * B * C * B * C * B * C * W.transpose) * W) :=
      trace_mul_comm _ _
    _ = trace ((C * B)^4) := by
      congr 1
      dsimp [B]
      noncomm_ring

open scoped BigOperators

/-- The overlap of the two tensor factors gives precisely one open-seam
bond per boundary site. -/
theorem corner_basis_overlap (N : ℕ) (q : ℝ) (hq : q ^ 2 ≤ 1) (a b : Bits N) :
    ((cornerBasisMatrix N q (Real.sqrt (1-q^2))).transpose *
      cornerBasisMatrix N q (Real.sqrt (1-q^2))) a b =
      ∏ i, cornerSpinBond q (a i) (b i) := by
  classical
  simp only [Matrix.mul_apply, Matrix.transpose_apply, cornerBasisMatrix, Matrix.of_apply,
    ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (s : Bool) =>
    (if s then if a i then Real.sqrt (1-q^2) else 0 else if a i then q else 1) *
    (if s then if b i then Real.sqrt (1-q^2) else 0 else if b i then q else 1))]
  apply Finset.prod_congr rfl
  intro i _
  cases ha : a i <;> cases hb : b i <;>
    simp [ha,hb,cornerSpinBond,Fintype.sum_bool, ← pow_two, Real.sq_sqrt (sub_nonneg.mpr hq)]

/-- Rotate the top-right corner counterclockwise about the center of the
(2N) by (2N) box, in lattice coordinates starting at zero. -/
def cornerBoxVertex (N : ℕ) (d : Fin 4) (v : V N) : LatticeVertex :=
  if d = 0 then ((N : ℤ) + v.1.val, (N : ℤ) + v.2.val)
  else if d = 1 then ((N : ℤ) - 1 - v.2.val, (N : ℤ) + v.1.val)
  else if d = 2 then ((N : ℤ) - 1 - v.1.val, (N : ℤ) - 1 - v.2.val)
  else ((N : ℤ) + v.2.val, (N : ℤ) - 1 - v.1.val)

/-- The left edge of each rotated corner meets the bottom edge of the
next corner. Corresponding sites are joined by one nearest-neighbor bond. -/
theorem cornerBoxVertex_seam {N : ℕ} (d : Fin 4) (i : Fin N) (hN : 0 < N) :
    let a := cornerBoxVertex N d (⟨0,hN⟩,i)
    let b := cornerBoxVertex N (d+1) (i,⟨0,hN⟩)
    rightEdge a = (a,b) ∨ rightEdge b = (b,a) ∨
      upEdge a = (a,b) ∨ upEdge b = (b,a) := by
  fin_cases d <;> simp [cornerBoxVertex, rightEdge, upEdge, show (3 : Fin 4) + 1 = 0 by decide]

/-- Each site in the four corners has a distinct lattice address. -/
theorem cornerBoxVertex_injective (N : ℕ) :
    Function.Injective (fun z : Fin 4 × V N => cornerBoxVertex N z.1 z.2) := by
  rintro ⟨d,x,y⟩ ⟨e,u,v⟩ h
  have hx : (x.val : ℤ) < N := by exact_mod_cast x.isLt
  have hy : (y.val : ℤ) < N := by exact_mod_cast y.isLt
  have hu : (u.val : ℤ) < N := by exact_mod_cast u.isLt
  have hv : (v.val : ℤ) < N := by exact_mod_cast v.isLt
  fin_cases d <;> fin_cases e <;>
    simp [cornerBoxVertex, Prod.mk.injEq] at h ⊢ <;>
    omega

/-- The four disjoint rotated corners exhaust the common square-lattice
box with side length (2N). -/
theorem cornerBoxVertex_image (N : ℕ) :
    Finset.univ.image (fun z : Fin 4 × V N => cornerBoxVertex N z.1 z.2) =
      squareBox (2 * (N : ℤ)) := by
  classical
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    obtain ⟨⟨d,x,y⟩,_,rfl⟩ := Finset.mem_image.mp hz
    have hx : (x.val : ℤ) < N := by exact_mod_cast x.isLt
    have hy : (y.val : ℤ) < N := by exact_mod_cast y.isLt
    rw [mem_squareBox_iff]
    fin_cases d <;> simp [cornerBoxVertex] <;> omega
  · rw [Finset.card_image_of_injective _ (cornerBoxVertex_injective N)]
    have hcard : (2 * (N : ℤ) - 1 + 1 - 0).toNat = 2 * N := by omega
    simp only [squareBox, Finset.card_product, Int.card_Icc, hcard, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin]
    exact le_of_eq (by ring)

/-- The trace contracts the four corners cyclically, with one seam
matrix between each consecutive pair. -/
theorem corner_trace_four_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W C : Matrix ι ι ℝ) :
    let B := W.transpose * W
    trace ((W * C * W.transpose)^4) =
      ∑ a₀, ∑ a₃, ∑ a₂, ∑ a₁,
        (C * B) a₀ a₁ * (C * B) a₁ a₂ * (C * B) a₂ a₃ * (C * B) a₃ a₀ := by
  dsimp only
  rw [corner_trace_four_seams]
  let M := C * (W.transpose * W)
  change trace (M ^ 4) = ∑ a₀, ∑ a₃, ∑ a₂, ∑ a₁,
    M a₀ a₁ * M a₁ a₂ * M a₂ a₃ * M a₃ a₀
  simp_rw [pow_succ, pow_zero, one_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_mul]

/-- Real specialization commutes with applying the two tensor factors. -/
theorem cornerRealGradedMatrix_factor (N : ℕ) (q x : ℝ) :
    let W := cornerBasisMatrix (N+1) q (Real.sqrt (1-q^2))
    let A := cornerMatrix (Nat.succ_pos N) (cornerPlusExteriorSite q) (fun _ _ => cornerSpinBond q)
    cornerRealGradedMatrix N q x = W * A.map (MvPolynomial.eval (fun _ => x)) * W.transpose := by
  classical
  let W := cornerBasisMatrix (N+1) q (Real.sqrt (1-q^2))
  let A := cornerMatrix (Nat.succ_pos N) (cornerPlusExteriorSite q) (fun _ _ => cornerSpinBond q)
  let χ : MvPolynomial (V (N+1)) ℝ →+* ℝ := MvPolynomial.eval (fun _ => x)
  have hχ : (Polynomial.evalRingHom x).comp (cornerUniformActivityHom (N+1)) = χ := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [χ,cornerUniformActivityHom]
    · intro v
      simp [χ,cornerUniformActivityHom]
  have hC (B : Matrix (Bits (N+1)) (Bits (N+1)) ℝ) :
      χ.mapMatrix (B.map MvPolynomial.C) = B := by
    apply Matrix.ext
    intro i j
    exact MvPolynomial.eval_C _
  have hmatrix : cornerRealGradedMatrix N q x = W * A.map χ * Wᵀ := by
    change (((W.map MvPolynomial.C * A * Wᵀ.map MvPolynomial.C).map (cornerUniformActivityHom (N+1))).map
      (Polynomial.evalRingHom x)) = _
    rw [Matrix.map_map]
    have hfun :
        ((Polynomial.evalRingHom x : Polynomial ℝ → ℝ) ∘ cornerUniformActivityHom (N+1)) =
          (χ : MvPolynomial (V (N+1)) ℝ → ℝ) :=
      congrArg (fun f : MvPolynomial (V (N+1)) ℝ →+* ℝ => (f : MvPolynomial (V (N+1)) ℝ → ℝ)) hχ
    rw [hfun]
    change χ.mapMatrix (W.map MvPolynomial.C * A * Wᵀ.map MvPolynomial.C) = _
    rw [map_mul,map_mul,hC,hC]
    rfl
  exact hmatrix

/-- The actual graded corner trace uses the physical corner entries and
one spin bond per site across each seam. -/
theorem cornerRealGradedMatrix_trace_seams (N : ℕ) (q x : ℝ) (hq : q^2 ≤ 1) :
    let C := (cornerMatrix (Nat.succ_pos N) (cornerPlusExteriorSite q)
      (fun _ _ => cornerSpinBond q)).map (MvPolynomial.eval (fun _ => x))
    let B : Matrix (Bits (N+1)) (Bits (N+1)) ℝ :=
      Matrix.of fun a b => ∏ i, cornerSpinBond q (a i) (b i)
    trace ((cornerRealGradedMatrix N q x)^4) = trace ((C * B)^4) := by
  dsimp only
  rw [cornerRealGradedMatrix_factor, corner_trace_four_seams]
  have hB : (cornerBasisMatrix (N+1) q (Real.sqrt (1-q^2))).transpose *
      cornerBasisMatrix (N+1) q (Real.sqrt (1-q^2)) =
      (Matrix.of fun (a b : Bits (N+1)) => ∏ i, cornerSpinBond q (a i) (b i)) := by
    ext a b
    exact corner_basis_overlap (N+1) q hq a b
  rw [hB]

/-- The weight of a spin configuration inside one corner, including
the bonds to the fixed plus spins on its outer sides. -/
noncomputable def cornerBoxLocalWeight {N : ℕ} (q x : ℝ) (σ : V N → Bool) : ℝ :=
  (∏ e ∈ CornerPhysical.edges N, cornerSpinBond q (σ e.1) (σ e.2)) *
    ∏ v : V N, cornerPlusExteriorSite q v (σ v) * (if σ v then x else 1)

/-- Expand the actual corner entry into local configurations selected
by its bottom and left seam data. -/
theorem cornerBoxLocalWeight_sum {N : ℕ} (hN : 0 < N) (q x : ℝ) (a b : Bits N) :
    ((cornerMatrix hN (cornerPlusExteriorSite q) (fun _ _ => cornerSpinBond q)).map
      (MvPolynomial.eval (fun _ => x))) a b =
      ∑ σ : V N → Bool,
        (if (fun i => σ (i,⟨0,hN⟩)) = a then 1 else (0 : ℝ)) *
        (if (fun i => σ (⟨0,hN⟩,i)) = b then 1 else 0) *
        cornerBoxLocalWeight q x σ := by
  classical
  have heval (v : V N) (s : Bool) :
      MvPolynomial.eval (fun _ => x)
        (CornerSeparated.siteActivity v (cornerPlusExteriorSite q v s) s) =
        cornerPlusExteriorSite q v s * (if s then x else 1) := by
    cases s <;> simp [CornerSeparated.siteActivity,bitOccupation]
  unfold cornerMatrix CornerPhysical.cornerMinor cornerBoxLocalWeight
  simp only [Matrix.map_apply, Matrix.of_apply, map_sum, map_mul,
    MvPolynomial.eval_C, map_prod, heval, id_eq, funext_iff, mul_assoc]
  rfl

/-- A rectangular matrix product can be cut at either end of the
alternating cycle inside the trace. -/
private theorem trace_mul_pow_four_swap {ι τ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    (P : Matrix ι τ ℝ) (Q : Matrix τ ι ℝ) :
    trace ((P * Q)^4) = trace ((Q * P)^4) := by
  let M : Matrix τ ι ℝ := Q * P * Q * P * Q * P * Q
  have hP : (P * Q)^4 = P * M := by
    simp [M,pow_succ,Matrix.mul_assoc]
  have hQ : (Q * P)^4 = M * P := by
    simp [M,pow_succ,Matrix.mul_assoc]
  rw [hP,hQ,trace_mul_comm]

/-- Expand the trace over whole corner configurations, with no independent
copies of the spins at the bottom-left vertices. -/
theorem corner_cycle_configuration_matrix {ι τ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    (bottom left : τ → ι) (weight : τ → ℝ) (B : Matrix ι ι ℝ) :
    let C : Matrix ι ι ℝ := Matrix.of fun a b => ∑ σ,
      (if bottom σ = a then 1 else 0) * (if left σ = b then 1 else 0) * weight σ
    let K : Matrix τ τ ℝ := Matrix.of fun σ σ' => weight σ * B (left σ) (bottom σ')
    trace ((C * B)^4) = trace (K^4) := by
  classical
  let C : Matrix ι ι ℝ := Matrix.of fun a b => ∑ σ,
    (if bottom σ = a then 1 else 0) * (if left σ = b then 1 else 0) * weight σ
  let K : Matrix τ τ ℝ := Matrix.of fun σ σ' => weight σ * B (left σ) (bottom σ')
  let P : Matrix ι τ ℝ := Matrix.of fun a σ => if bottom σ = a then 1 else 0
  let Q : Matrix τ ι ℝ := Matrix.of fun σ b => weight σ * B (left σ) b
  change trace ((C * B)^4) = trace (K^4)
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
  rw [hPQ,trace_mul_pow_four_swap,hQP]

/-- The corners in the cyclic trace are indexed by physical configurations.
Its transition weight includes the complete seam between two corners. -/
noncomputable def cornerBoxTransition (N : ℕ) (q x : ℝ) :
    Matrix (V (N+1) → Bool) (V (N+1) → Bool) ℝ :=
  Matrix.of fun σ τ => cornerBoxLocalWeight q x σ *
    ∏ i : Fin (N+1), cornerSpinBond q (σ (0,i)) (τ (i,0))

set_option maxHeartbeats 2000000 in
theorem cornerRealGradedMatrix_trace_configurations (N : ℕ) (q x : ℝ) (hq : q^2 ≤ 1) :
    trace ((cornerRealGradedMatrix N q x)^4) = trace ((cornerBoxTransition N q x)^4) := by
  classical
  rw [cornerRealGradedMatrix_trace_seams N q x hq]
  let C : Matrix (Bits (N+1)) (Bits (N+1)) ℝ := Matrix.of fun a b =>
    ∑ σ : V (N+1) → Bool, (if (fun i => σ (i,0)) = a then 1 else 0) *
      (if (fun i => σ (0,i)) = b then 1 else 0) * cornerBoxLocalWeight q x σ
  have hC : (cornerMatrix (Nat.succ_pos N) (cornerPlusExteriorSite q)
      (fun _ _ => cornerSpinBond q)).map (MvPolynomial.eval (fun _ => x)) = C := by
    ext a b
    exact cornerBoxLocalWeight_sum (Nat.succ_pos N) q x a b
  rw [hC]
  exact corner_cycle_configuration_matrix (ι := Bits (N+1)) (τ := V (N+1) → Bool)
    (fun σ i => σ (i,0)) (fun σ i => σ (0,i))
    (cornerBoxLocalWeight q x) (Matrix.of fun a b => ∏ i, cornerSpinBond q (a i) (b i))

/-- The site bijection packages the rotation geometry for reindexing
spin configurations and site products. -/
noncomputable def cornerBoxVertexEquiv (N : ℕ) :
    Fin 4 × V N ≃ ↥(squareBox (2 * (N : ℤ))) :=
  Equiv.ofBijective
    (fun z => ⟨cornerBoxVertex N z.1 z.2, by
      rw [← cornerBoxVertex_image N]
      exact Finset.mem_image.mpr ⟨z, Finset.mem_univ z, rfl⟩⟩) <| by
    constructor
    · intro a b hab
      exact cornerBoxVertex_injective N (congrArg Subtype.val hab)
    · rintro ⟨v,hv⟩
      rw [← cornerBoxVertex_image N] at hv
      obtain ⟨z,_,hz⟩ := Finset.mem_image.mp hv
      exact ⟨z,Subtype.ext hz⟩

/-- Occupied lattice sites of a four-corner configuration. -/
noncomputable def cornerBoxMinus (N : ℕ) (σ : Fin 4 → V N → Bool) : Finset LatticeVertex :=
  (Finset.univ.filter fun z : Fin 4 × V N => σ z.1 z.2 = true).image
    (fun z => cornerBoxVertex N z.1 z.2)

theorem cornerBoxVertex_mem_minus (N : ℕ) (σ : Fin 4 → V N → Bool) (d : Fin 4) (v : V N) :
    cornerBoxVertex N d v ∈ cornerBoxMinus N σ ↔ σ d v = true := by
  constructor
  · intro h
    obtain ⟨z,hz,hz'⟩ := Finset.mem_image.mp h
    have he : z = (d,v) := cornerBoxVertex_injective N hz'
    subst z
    exact (Finset.mem_filter.mp hz).2
  · intro h
    exact Finset.mem_image.mpr ⟨(d,v), Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

theorem cornerBoxMinus_subset (N : ℕ) (σ : Fin 4 → V N → Bool) :
    cornerBoxMinus N σ ⊆ squareBox (2 * (N : ℤ)) := by
  rw [← cornerBoxVertex_image N]
  exact Finset.image_subset_image (Finset.filter_subset _ _)

/-- Spin configurations on the rotated corners are equivalent to the
minus-spin subsets in the square activity partition sum. -/
noncomputable def cornerBoxMinusEquiv (N : ℕ) :
    (Fin 4 → V N → Bool) ≃ ↥((squareBox (2 * (N : ℤ))).powerset) where
  toFun σ := ⟨cornerBoxMinus N σ, Finset.mem_powerset.mpr (cornerBoxMinus_subset N σ)⟩
  invFun S d v := decide (cornerBoxVertex N d v ∈ S.val)
  left_inv σ := by
    funext d v
    change decide (cornerBoxVertex N d v ∈ cornerBoxMinus N σ) = σ d v
    cases h : σ d v <;> simp [cornerBoxVertex_mem_minus,h]
  right_inv S := by
    apply Subtype.ext
    apply Finset.ext
    intro w
    constructor
    · intro hw
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
      exact of_decide_eq_true (Finset.mem_filter.mp hz).2
    · intro hw
      have hbox := (Finset.mem_powerset.mp S.property) hw
      have hbox' : w ∈ Finset.univ.image (fun z : Fin 4 × V N => cornerBoxVertex N z.1 z.2) :=
        (cornerBoxVertex_image N).symm ▸ hbox
      obtain ⟨⟨d,v⟩,_,rfl⟩ := Finset.mem_image.mp hbox'
      exact (cornerBoxVertex_mem_minus N _ d v).mpr (decide_eq_true hw)

private def cornerCycleEquiv (τ : Type*) : (Fin 4 → τ) ≃ τ × τ × τ × τ where
  toFun σ := (σ 0,σ 3,σ 2,σ 1)
  invFun a := ![a.1,a.2.2.2,a.2.2.1,a.2.1]
  left_inv σ := by funext i; fin_cases i <;> rfl
  right_inv a := by rcases a with ⟨a,b,c,d⟩; rfl

/-- Express the fourfold trace as an ordinary sum over assignments to the
four disjoint corners. -/
theorem corner_trace_four_cycle {τ : Type*} [Fintype τ] [DecidableEq τ]
    (K : Matrix τ τ ℝ) :
    trace (K^4) = ∑ σ : Fin 4 → τ, ∏ d : Fin 4, K (σ d) (σ (d+1)) := by
  classical
  rw [Fintype.sum_equiv (cornerCycleEquiv τ) _ (fun a : τ × τ × τ × τ =>
    K a.1 a.2.2.2 * K a.2.2.2 a.2.2.1 * K a.2.2.1 a.2.1 * K a.2.1 a.1) (by
      intro σ
      rw [Fin.prod_univ_four]
      rfl)]
  simp_rw [pow_succ, pow_zero, one_mul, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Finset.sum_mul, Fintype.sum_prod_type]

end CornerActualScan
end IsingInAField
