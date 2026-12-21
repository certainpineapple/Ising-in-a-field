import IsingInAField.CornerBoxTrace
import IsingInAField.LeeYangFinite

open scoped BigOperators Matrix

namespace IsingInAField
namespace CornerActualScan

/-- Physical sites in the cyclically glued corners. The additional none
vertex represents the fixed plus exterior and carries zero activity. -/
abbrev ConeSite (N m : ℕ) := Fin (m+1) × V (N+1)

def coneNext {m : ℕ} (d : Fin (m+1)) : Fin (m+1) :=
  ⟨(d.val+1) % (m+1), Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- Distinct edge IDs retain multiplicity, even when their endpoints agree.
Exterior slots that do not lie on the outer boundary have weight one. -/
abbrev ConeBond (N m : ℕ) :=
  (Fin (m+1) × ↥(CornerPhysical.edges (N+1))) ⊕
    (Fin (m+1) × Fin (N+1)) ⊕ (ConeSite N m × Bool)

def coneSource {N m : ℕ} : ConeBond N m → Option (ConeSite N m)
  | .inl (d,e) => some (d,e.val.1)
  | .inr (.inl (d,i)) => some (d,(0,i))
  | .inr (.inr (v,_)) => some v

def coneTarget {N m : ℕ} : ConeBond N m → Option (ConeSite N m)
  | .inl (d,e) => some (d,e.val.2)
  | .inr (.inl (d,i)) => some (coneNext d,(i,0))
  | .inr (.inr _) => none

def coneBondActivity {N m : ℕ} (q : ℝ) : ConeBond N m → ℝ
  | .inl _ => q
  | .inr (.inl _) => q
  | .inr (.inr (v,s)) => if (if s then v.2.1.val else v.2.2.val) + 1 = N+1 then q else 1

def coneRegion (N m : ℕ) : Finset (Option (ConeSite N m)) :=
  Finset.univ.filter (· ≠ none)

/-- The normalized multivariate activity sum of the cyclically glued graph. -/
noncomputable def coneActivityPartition (N m : ℕ) (q : ℝ) (x : ConeSite N m → ℂ) : ℂ :=
  indexedActivityPartition (Finset.univ : Finset (ConeBond N m)) coneSource coneTarget
    (fun e => (coneBondActivity q e : ℂ)) (coneRegion N m) (Option.elim · 0 x)

theorem coneActivityPartition_ne_zero (N m : ℕ) (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (x : ConeSite N m → ℂ) (hx : ∀ v, ‖x v‖ < 1) :
    coneActivityPartition N m q x ≠ 0 := by
  classical
  apply indexedDiskStable_finite _ _ _ (coneBondActivity q)
  · rintro (e | e | ⟨v,s⟩) _
    · exact ⟨hq,hq'⟩
    · exact ⟨hq,hq'⟩
    · dsimp only [coneBondActivity]
      by_cases h : (if s then v.2.1.val else v.2.2.val) + 1 = N+1
      · rw [if_pos h]; exact ⟨hq,hq'⟩
      · rw [if_neg h]; exact ⟨zero_le_one,le_rfl⟩
  · intro v _
    cases v with
    | none => simp
    | some v => exact hx v

/-- Multivariate spin sum, before the physical bond product is regrouped
into separate corner weights and seam weights. -/
theorem coneActivityPartition_eq_spin_sum (N m : ℕ) (q : ℝ) (x : ConeSite N m → ℂ) :
    coneActivityPartition N m q x =
      ∑ σ : ConeSite N m → Bool,
        (∏ e : ConeBond N m,
          cornerSpinBond (coneBondActivity q e : ℂ)
            ((coneSource e).elim false σ) ((coneTarget e).elim false σ)) *
        ∏ v : ConeSite N m, if σ v then x v else 1 := by
  classical
  let support (σ : ConeSite N m → Bool) :=
    (Finset.univ.filter fun v => σ v = true).image some
  have hsome (σ : ConeSite N m → Bool) (v : ConeSite N m) :
      some v ∈ support σ ↔ σ v = true := by
    simp [support]
  have hnone (σ : ConeSite N m → Bool) : none ∉ support σ := by
    simp [support]
  let equiv : (ConeSite N m → Bool) ≃ ↥((coneRegion N m).powerset) :=
    { toFun := fun σ => ⟨support σ, Finset.mem_powerset.mpr <| by
        intro v hv
        cases v with
        | none => exact (hnone σ hv).elim
        | some v => simp [coneRegion]⟩
      invFun := fun S v => decide (some v ∈ S.val)
      left_inv := by
        intro σ
        funext v
        change decide (some v ∈ support σ) = σ v
        cases h : σ v <;> simp [hsome,h]
      right_inv := by
        intro S
        apply Subtype.ext
        apply Finset.ext
        intro v
        change v ∈ support (fun w => decide (some w ∈ S.val)) ↔ v ∈ S.val
        cases v with
        | none =>
          have h : none ∉ S.val := fun hp => by
            have hv := (Finset.mem_powerset.mp S.property) hp
            simpa [coneRegion] using hv
          simp [hnone,h]
        | some v => simp [hsome] }
  unfold coneActivityPartition indexedActivityPartition
  rw [← Finset.sum_coe_sort]
  symm
  apply Fintype.sum_equiv equiv
  intro σ
  change _ = indexedBoundaryWeight Finset.univ coneSource coneTarget
    (fun e : ConeBond N m => (coneBondActivity q e : ℂ)) (support σ) *
      ∏ v ∈ support σ, v.elim 0 x
  congr 1
  · unfold indexedBoundaryWeight indexedCutEdges
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro e _
    have hm (o : Option (ConeSite N m)) : o ∈ support σ ↔ o.elim false σ = true := by
      cases o <;> simp [hnone,hsome]
    cases ha : (coneSource e).elim false σ <;>
      cases hb : (coneTarget e).elim false σ <;> simp [hm,ha,hb,cornerSpinBond]
  · unfold support
    rw [Finset.prod_image, Finset.prod_filter]
    · rfl
    · intro a _ b _ h
      exact Option.some.inj h

/-- Spin weight of a single corner, retaining its individual activities. -/
noncomputable def coneLocalWeight {N : ℕ} (q : ℂ) (x : V (N+1) → ℂ)
    (σ : V (N+1) → Bool) : ℂ :=
  (∏ e ∈ CornerPhysical.edges (N+1), cornerSpinBond q (σ e.1) (σ e.2)) *
    (∏ v : V (N+1), cornerPlusExteriorSite q v (σ v) * (if σ v then x v else 1))

/-- Each term splits into the physical corner weights and the bonds to the
next sheet. A seam self-loop contributes one by equality of both spins. -/
theorem coneActivityPartition_eq_sheet_sum (N m : ℕ) (q : ℝ) (x : ConeSite N m → ℂ) :
    coneActivityPartition N m q x =
      ∑ σ : Fin (m+1) → V (N+1) → Bool, ∏ d : Fin (m+1),
        coneLocalWeight q (fun v => x (d,v)) (σ d) *
          ∏ i : Fin (N+1), cornerSpinBond (q : ℂ) (σ d (0,i)) (σ (coneNext d) (i,0)) := by
  classical
  rw [coneActivityPartition_eq_spin_sum]
  apply Fintype.sum_equiv (Equiv.curry _ _ _)
  intro σ
  have hi (d : Fin (m+1)) :
      (∏ e : ↥(CornerPhysical.edges (N+1)), cornerSpinBond (q : ℂ) (σ (d,e.val.1)) (σ (d,e.val.2))) =
      ∏ e ∈ CornerPhysical.edges (N+1), cornerSpinBond (q : ℂ) (σ (d,e.1)) (σ (d,e.2)) :=
    Finset.prod_coe_sort (CornerPhysical.edges (N+1))
      (fun e : V (N+1) × V (N+1) => cornerSpinBond (q : ℂ) (σ (d,e.1)) (σ (d,e.2)))
  have he (b : Bool) (P : Prop) [Decidable P] :
      cornerSpinBond ((if P then q else 1 : ℝ) : ℂ) b false =
        if P then cornerSpinBond (q : ℂ) b false else 1 := by
    by_cases h : P <;> cases b <;> simp [h,cornerSpinBond]
  simp only [Fintype.prod_sum_type,Fintype.prod_prod_type,coneSource,coneTarget,coneBondActivity,
    Option.elim, Fintype.prod_bool, Equiv.curry_apply, Function.curry, hi, coneLocalWeight, cornerPlusExteriorSite,
    Finset.prod_mul_distrib, if_true, Bool.false_eq_true, if_false, he]
  ring

end CornerActualScan
end IsingInAField
