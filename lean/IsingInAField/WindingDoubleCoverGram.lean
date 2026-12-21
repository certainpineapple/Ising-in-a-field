import IsingInAField.WindingDoubleCoverSelection
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Real.StarOrdered

open scoped Matrix

namespace IsingInAField

variable {V E : Type*}

private theorem windingCover_xor_exchange (a b t u : Bool) :
    ((t ^^ a) ^^ (u ^^ b)) = ((t ^^ u) ^^ (a ^^ b)) := by
  cases a <;> cases b <;> cases t <;> cases u <;> rfl

/-- Compatible labels are closed under pointwise addition in F₂. The
witness for the sum is the pointwise product of the two signed spins. -/
theorem windingCoverSelectionEvent_xor (src dst : E → V) (d : V → Bool) (F : Finset E)
    (a b : E → Bool) (ha : windingCoverSelectionEvent src dst d a F)
    (hb : windingCoverSelectionEvent src dst d b F) :
    windingCoverSelectionEvent src dst d (fun e => a e ^^ b e) F := by
  classical
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  refine ⟨fun x => u x ^^ v x, ?_⟩
  intro e he
  have heu := hu e he
  have hev := hv e he
  by_cases hi : windingCoverInternalEdge src dst d e
  · simp only [windingCoverEdgeConstraint, dif_pos hi] at heu hev ⊢
    rw [heu, hev]
    exact windingCover_xor_exchange _ _ _ _
  · simp [windingCoverEdgeConstraint, hi]

/-- Two twist labels are equivalent when their difference is compatible on
the selected edges. The classes are cosets of the compatible labels. -/
def windingCoverTwistSetoid (src dst : E → V) (d : V → Bool) (F : Finset E) :
    Setoid (E → Bool) where
  r a b := windingCoverSelectionEvent src dst d (fun e => a e ^^ b e) F
  iseqv := by
    constructor
    · intro a
      have hz : (fun e => a e ^^ a e) = (fun _ => false) := by
        funext e
        cases a e <;> rfl
      rw [hz]
      exact windingCoverSelectionEvent_of_global src dst (fun _ => false)
        ⟨fun _ => false, fun _ => rfl⟩ d F
    · intro a b hab
      change windingCoverSelectionEvent src dst d (fun e => a e ^^ b e) F at hab
      simpa only [Bool.xor_comm] using hab
    · intro a b c hab hbc
      have hcancel : (fun e => (a e ^^ b e) ^^ (b e ^^ c e)) = (fun e => a e ^^ c e) := by
        funext e
        cases a e <;> cases b e <;> cases c e <;> rfl
      change windingCoverSelectionEvent src dst d (fun e => a e ^^ c e) F
      rw [← hcancel]
      exact windingCoverSelectionEvent_xor src dst d F _ _ hab hbc

private theorem windingCover_classFeatures_inner {C : Type*} [Fintype C] [DecidableEq C]
    (x y : C) (c : ℝ) (hc : 0 ≤ c) :
    (∑ q : C, (if q = x then Real.sqrt c else 0) *
        (if q = y then Real.sqrt c else 0)) = if x = y then c else 0 := by
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ x)]
  · by_cases hxy : x = y <;> simp [hxy, Real.mul_self_sqrt hc]
  · intro q _ hq
    simp [hq]

variable [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

private abbrev WindingSelection (V E : Type*) := (V → Bool) × Finset E

private abbrev WindingSelectionClass (src dst : E → V) (p : WindingSelection V E) :=
  Quotient (windingCoverTwistSetoid src dst p.1 p.2)

private theorem windingCoverRatio_as_sum (src dst : E → V) (K : E → ℝ) (h : V → ℝ)
    (twist : E → Bool) :
    windingCoverRatio src dst K h twist = by
      classical
      exact ∑ p : WindingSelection V E,
        if windingCoverSelectionEvent src dst p.1 twist p.2 then
          windingCoverSelectionProbabilityMass src dst K h p.1 p.2 else 0 := by
  classical
  rw [windingCoverRatio_eq_selectionProbability, windingCoverSelectionProbability_eq_sum]
  have hpowerset : (Finset.univ : Finset E).powerset = Finset.univ := by
    ext F
    simp
  rw [hpowerset, ← Fintype.sum_prod_type']

/-- The double-cover ratio kernel is the Gram matrix of weighted class
indicators. Each selection contributes an indicator that two labels lie in
the same coset of the compatible twists. -/
theorem windingCoverRatio_posSemidef (src dst : E → V) (K : E → ℝ)
    (hK : ∀ e, 0 ≤ K e) (h : V → ℝ) :
    (Matrix.of fun a b : E → Bool =>
      windingCoverRatio src dst K h (fun e => a e ^^ b e)).PosSemidef := by
  classical
  let C := WindingSelectionClass src dst
  letI (p : WindingSelection V E) : Fintype (C p) := Fintype.ofFinite _
  let classOf (p : WindingSelection V E) (a : E → Bool) : C p := Quotient.mk _ a
  let G : Matrix (Sigma C) (E → Bool) ℝ := Matrix.of fun p a =>
    if p.2 = classOf p.1 a then Real.sqrt (windingCoverSelectionProbabilityMass src dst K h p.1.1 p.1.2) else 0
  have hgram : (Matrix.of fun a b : E → Bool =>
      windingCoverRatio src dst K h (fun e => a e ^^ b e)) = Gᴴ * G := by
    ext a b
    rw [Matrix.of_apply, windingCoverRatio_as_sum, Matrix.mul_apply, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro p _
    simp only [Matrix.conjTranspose_apply, star_trivial, G, Matrix.of_apply]
    rw [windingCover_classFeatures_inner]
    · have hclass : classOf p a = classOf p b ↔
          windingCoverSelectionEvent src dst p.1 (fun e => a e ^^ b e) p.2 :=
        Quotient.eq
      simp only [hclass]
    · exact windingCoverSelectionProbabilityMass_nonneg src dst K hK h p.1 p.2
  rw [hgram]
  exact Matrix.posSemidef_conjTranspose_mul_self G

end IsingInAField
