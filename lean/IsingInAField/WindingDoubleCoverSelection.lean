import IsingInAField.WindingDoubleCoverFactorization
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Positivity

namespace IsingInAField

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

abbrev WindingDisagreementSpin (d : V → Bool) :=
  {v // windingCoverSector d true v} → Bool

/-- This edge lies in the induced disagreement subgraph. -/
def windingCoverInternalEdge (src dst : E → V) (d : V → Bool) (e : E) : Prop :=
  windingCoverSector d true (src e) ∧ windingCoverSector d true (dst e)

private instance (src dst : E → V) (d : V → Bool) :
    DecidablePred (windingCoverInternalEdge src dst d) := by
  intro e
  change Decidable (d (src e) = true ∧ d (dst e) = true)
  infer_instance

/-- The signed constraint on this edge, used only inside the disagreement
subgraph. Edges outside that subgraph have zero selection activity. -/
def windingCoverEdgeConstraint (src dst : E → V) (d : V → Bool)
    (twist : E → Bool) (s : WindingDisagreementSpin d) (e : E) : Prop :=
  if he : windingCoverInternalEdge src dst d e then
    s ⟨src e, he.1⟩ = (twist e ^^ s ⟨dst e, he.2⟩)
  else True

private instance (src dst : E → V) (d : V → Bool) (twist : E → Bool)
    (s : WindingDisagreementSpin d) (e : E) :
    Decidable (windingCoverEdgeConstraint src dst d twist s e) := by
  unfold windingCoverEdgeConstraint
  split <;> infer_instance

/-- Compatibility of a selected edge set with the given twist on the
disagreement subgraph. -/
def windingCoverSelectionEvent (src dst : E → V) (d : V → Bool)
    (twist : E → Bool) (F : Finset E) : Prop :=
  ∃ s : WindingDisagreementSpin d, ∀ e ∈ F, windingCoverEdgeConstraint src dst d twist s e

private theorem windingCover_xor_transport (x y u v t : Bool) (h : u = (t ^^ v)) :
    x = y ↔ (u ^^ x) = (t ^^ (v ^^ y)) := by
  subst u
  cases x <;> cases y <;> cases v <;> cases t <;> decide

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem windingCover_constraint_transport (src dst : E → V) (d : V → Bool)
    (twist : E → Bool) (u s : WindingDisagreementSpin d) (e : E)
    (hu : windingCoverEdgeConstraint src dst d twist u e) :
    windingCoverEdgeConstraint src dst d (fun _ => false) s e ↔
      windingCoverEdgeConstraint src dst d twist (fun v => u v ^^ s v) e := by
  by_cases he : windingCoverInternalEdge src dst d e
  · simp only [windingCoverEdgeConstraint, he, dite_true, Bool.false_xor] at hu ⊢
    exact windingCover_xor_transport _ _ _ _ _ hu
  · simp [windingCoverEdgeConstraint, he]

private def windingCoverSpinXorEquiv {d : V → Bool} (u : WindingDisagreementSpin d) :
    Equiv.Perm (WindingDisagreementSpin d) where
  toFun s v := u v ^^ s v
  invFun s v := u v ^^ s v
  left_inv s := by
    funext v
    change (u v ^^ (u v ^^ s v)) = s v
    cases u v <;> cases s v <;> rfl
  right_inv s := by
    funext v
    change (u v ^^ (u v ^^ s v)) = s v
    cases u v <;> cases s v <;> rfl

/-- Number of spin assignments satisfying the selected constraints, as a real
sum of indicators. -/
noncomputable def windingCoverConstraintCount (src dst : E → V) (d : V → Bool)
    (twist : E → Bool) (F : Finset E) : ℝ := by
  classical
  exact ∑ s : WindingDisagreementSpin d,
    if ∀ e ∈ F, windingCoverEdgeConstraint src dst d twist s e then 1 else 0

/-- Any satisfying spin assignment transports all the untwisted solutions
bijectively to the signed solutions. An incompatible system has count zero. -/
theorem windingCoverConstraintCount_eq_indicator (src dst : E → V) (d : V → Bool)
    (twist : E → Bool) (F : Finset E) :
    windingCoverConstraintCount src dst d twist F = by
      classical
      exact if windingCoverSelectionEvent src dst d twist F then
        windingCoverConstraintCount src dst d (fun _ => false) F else 0 := by
  classical
  by_cases event : windingCoverSelectionEvent src dst d twist F
  · rw [if_pos event]
    obtain ⟨u, hu⟩ := event
    unfold windingCoverConstraintCount
    symm
    refine Fintype.sum_equiv (windingCoverSpinXorEquiv u) _ _ ?_
    intro s
    have heq :
        (∀ e ∈ F, windingCoverEdgeConstraint src dst d (fun _ => false) s e) ↔
          ∀ e ∈ F, windingCoverEdgeConstraint src dst d twist (fun v => u v ^^ s v) e := by
      constructor
      · intro h e he
        exact (windingCover_constraint_transport src dst d twist u s e (hu e he)).1 (h e he)
      · intro h e he
        exact (windingCover_constraint_transport src dst d twist u s e (hu e he)).2 (h e he)
    change (if ∀ e ∈ F, windingCoverEdgeConstraint src dst d (fun _ => false) s e
        then (1 : ℝ) else 0) =
      if ∀ e ∈ F, windingCoverEdgeConstraint src dst d twist (fun v => u v ^^ s v) e
        then 1 else 0
    simp only [heq]
  · rw [if_neg event]
    unfold windingCoverConstraintCount
    apply Finset.sum_eq_zero
    intro s _
    have hs : ¬ ∀ e ∈ F, windingCoverEdgeConstraint src dst d twist s e :=
      fun h => event ⟨s, h⟩
    simp [hs]

/-- The per-edge factor independent of the spin and of the twist. -/
noncomputable def windingCoverSelectionBaseline (src dst : E → V) (K : E → ℝ)
    (d : V → Bool) (e : E) : ℝ :=
  if windingCoverInternalEdge src dst d e then Real.exp (-2 * K e) else 1

/-- Activity for selecting an edge. Outside the induced subgraph it vanishes. -/
noncomputable def windingCoverSelectionActivity (src dst : E → V) (K : E → ℝ)
    (d : V → Bool) (e : E) : ℝ :=
  if windingCoverInternalEdge src dst d e then Real.exp (4 * K e) - 1 else 0

omit [DecidableEq V] [DecidableEq E] in
private theorem windingCover_sectorWeight_expansion (src dst : E → V) (K : E → ℝ)
    (h : V → ℝ) (twist : E → Bool) (d : V → Bool) (s : WindingDisagreementSpin d) :
    Real.exp (windingCoverSectorEnergy src dst K h twist d true s) =
      (∏ e : E, windingCoverSelectionBaseline src dst K d e) *
        ∏ e : E, (windingCoverSelectionActivity src dst K d e *
          (if windingCoverEdgeConstraint src dst d twist s e then 1 else 0) + 1) := by
  classical
  unfold windingCoverSectorEnergy
  simp only [ite_true, dite_eq_ite, ite_self, Finset.sum_const_zero, add_zero, Real.exp_sum,
    ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro e _
  by_cases he : windingCoverSector d true (src e) ∧ windingCoverSector d true (dst e)
  · have hi : windingCoverInternalEdge src dst d e := he
    simpa only [windingCoverSelectionBaseline, windingCoverSelectionActivity,
      windingCoverEdgeConstraint, dif_pos he, dif_pos hi, if_pos hi, add_comm] using
      windingCoverBond_signExpansion (K e) (twist e) (s ⟨src e, he.1⟩) (s ⟨dst e, he.2⟩)
  · have hi : ¬ windingCoverInternalEdge src dst d e := he
    simp [windingCoverSelectionBaseline, windingCoverSelectionActivity, hi, he]

/-- The signed sector sum after expanding the selected edges. -/
theorem windingCoverDisagreementPartition_eq_selections (src dst : E → V) (K : E → ℝ)
    (h : V → ℝ) (twist : E → Bool) (d : V → Bool) :
    windingCoverSectorPartition src dst K h twist d true =
      ∑ F ∈ (Finset.univ : Finset E).powerset,
        (∏ e : E, windingCoverSelectionBaseline src dst K d e) *
          (∏ e ∈ F, windingCoverSelectionActivity src dst K d e) *
          windingCoverConstraintCount src dst d twist F := by
  classical
  unfold windingCoverSectorPartition windingCoverConstraintCount
  simp_rw [windingCover_sectorWeight_expansion, Finset.prod_add, Finset.prod_const_one,
    mul_one, Finset.prod_mul_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro F _
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.prod_ite_zero]
  simp only [Finset.prod_const_one, mul_assoc]

omit [DecidableEq E] in
/-- The agreement sector is insensitive to the cover labels. -/
private theorem windingCoverAgreementPartition_independent (src dst : E → V) (K : E → ℝ)
    (h : V → ℝ) (twist : E → Bool) (d : V → Bool) :
    windingCoverSectorPartition src dst K h twist d false =
      windingCoverSectorPartition src dst K h (fun _ => false) d false := by
  simp [windingCoverSectorPartition, windingCoverSectorEnergy]

/-- The unnormalized common mass of a disagreement set and selected edges.
The assignment count is taken with zero twist. -/
noncomputable def windingCoverSelectionMass (src dst : E → V) (K : E → ℝ)
    (h : V → ℝ) (d : V → Bool) (F : Finset E) : ℝ :=
  ((∏ e : E, windingCoverSelectionBaseline src dst K d e) *
    (∏ e ∈ F, windingCoverSelectionActivity src dst K d e) *
    windingCoverConstraintCount src dst d (fun _ => false) F) *
      windingCoverSectorPartition src dst K h (fun _ => false) d false

/-- For any cover, the same mass is restricted to the cover's compatibility
event on the selected edges. -/
theorem windingCoverPartition_eq_selectionMass (src dst : E → V) (K : E → ℝ)
    (h : V → ℝ) (twist : E → Bool) :
    windingCoverPartition src dst K h twist = by
      classical
      exact ∑ d : V → Bool, ∑ F ∈ (Finset.univ : Finset E).powerset,
        if windingCoverSelectionEvent src dst d twist F then
          windingCoverSelectionMass src dst K h d F else 0 := by
  classical
  rw [windingCoverPartition_eq_sum_disagreements]
  apply Finset.sum_congr rfl
  intro d _
  rw [windingCoverDisagreementPartition_eq_selections,
    windingCoverAgreementPartition_independent, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro F _
  rw [windingCoverConstraintCount_eq_indicator]
  by_cases he : windingCoverSelectionEvent src dst d twist F <;>
    simp [he, windingCoverSelectionMass]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem windingCoverSelectionEvent_zero (src dst : E → V) (d : V → Bool)
    (F : Finset E) : windingCoverSelectionEvent src dst d (fun _ => false) F := by
  refine ⟨fun _ => false, fun e _ => ?_⟩
  simp [windingCoverEdgeConstraint]

/-- The common mass sums to the square of the base partition function. -/
theorem windingCoverSelectionMass_sum (src dst : E → V) (K : E → ℝ) (h : V → ℝ) :
    (∑ d : V → Bool, ∑ F ∈ (Finset.univ : Finset E).powerset,
      windingCoverSelectionMass src dst K h d F) = (windingBasePartition src dst K h)^2 := by
  rw [← windingCoverPartition_untwisted, windingCoverPartition_eq_selectionMass]
  simp only [windingCoverSelectionEvent_zero, if_true]

/-- Normalized partition ratio of the twisted double cover. -/
noncomputable def windingCoverRatio (src dst : E → V) (K : E → ℝ) (h : V → ℝ)
    (twist : E → Bool) : ℝ :=
  windingCoverPartition src dst K h twist / (windingBasePartition src dst K h)^2

/-- Finite probability of the concrete selected-edge event under the common
mass normalized by the base partition square. -/
noncomputable def windingCoverSelectionProbability (src dst : E → V) (K : E → ℝ) (h : V → ℝ)
    (twist : E → Bool) : ℝ := by
  classical
  exact (∑ d : V → Bool, ∑ F ∈ (Finset.univ : Finset E).powerset,
    if windingCoverSelectionEvent src dst d twist F then windingCoverSelectionMass src dst K h d F
    else 0) / (windingBasePartition src dst K h)^2

theorem windingCoverRatio_eq_selectionProbability (src dst : E → V) (K : E → ℝ) (h : V → ℝ)
    (twist : E → Bool) :
    windingCoverRatio src dst K h twist = windingCoverSelectionProbability src dst K h twist := by
  unfold windingCoverRatio windingCoverSelectionProbability
  rw [windingCoverPartition_eq_selectionMass]

omit [DecidableEq E] in
theorem windingBasePartition_pos (src dst : E → V) (K : E → ℝ) (h : V → ℝ) :
    0 < windingBasePartition src dst K h := by
  unfold windingBasePartition
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => false, Finset.mem_univ _⟩

omit [DecidableEq E] in
private theorem windingCoverPartition_pos (src dst : E → V) (K : E → ℝ) (h : V → ℝ)
    (twist : E → Bool) : 0 < windingCoverPartition src dst K h twist := by
  unfold windingCoverPartition
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨(fun _ => false, fun _ => false), Finset.mem_univ _⟩

omit [DecidableEq E] in
private theorem windingCoverSectorPartition_pos (src dst : E → V) (K : E → ℝ) (h : V → ℝ)
    (d : V → Bool) (twist : E → Bool) (disagree : Bool) :
    0 < windingCoverSectorPartition src dst K h twist d disagree := by
  unfold windingCoverSectorPartition
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => false, Finset.mem_univ _⟩

private theorem windingCoverConstraintCount_nonneg (src dst : E → V) (d : V → Bool)
    (twist : E → Bool) (F : Finset E) : 0 ≤ windingCoverConstraintCount src dst d twist F := by
  unfold windingCoverConstraintCount
  apply Finset.sum_nonneg
  intro s _
  split <;> norm_num

private theorem windingCoverConstraintCount_zeroTwist_pos (src dst : E → V) (d : V → Bool)
    (F : Finset E) : 0 < windingCoverConstraintCount src dst d (fun _ => false) F := by
  unfold windingCoverConstraintCount
  refine Finset.sum_pos' (fun s _ => ?_) ⟨fun _ => false, Finset.mem_univ _, ?_⟩
  · split <;> norm_num
  · simp [windingCoverEdgeConstraint]

theorem windingCoverSelectionMass_nonneg (src dst : E → V) (K : E → ℝ)
    (hK : ∀ e, 0 ≤ K e) (h : V → ℝ) (d : V → Bool) (F : Finset E) :
    0 ≤ windingCoverSelectionMass src dst K h d F := by
  unfold windingCoverSelectionMass
  refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) (windingCoverConstraintCount_nonneg _ _ _ _ _))
    (windingCoverSectorPartition_pos _ _ _ _ _ _ _).le
  · apply Finset.prod_nonneg
    intro e _
    unfold windingCoverSelectionBaseline
    split
    · exact (Real.exp_pos _).le
    · norm_num
  · apply Finset.prod_nonneg
    intro e _
    unfold windingCoverSelectionActivity
    split
    · exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (by norm_num) (hK e)))
    · exact le_rfl

private theorem windingCoverSelectionMass_pos (src dst : E → V) (K : E → ℝ)
    (hK : ∀ e, 0 < K e) (h : V → ℝ) (d : V → Bool) (F : Finset E)
    (hF : ∀ e ∈ F, windingCoverInternalEdge src dst d e) :
    0 < windingCoverSelectionMass src dst K h d F := by
  unfold windingCoverSelectionMass
  refine mul_pos (mul_pos (mul_pos ?_ ?_) (windingCoverConstraintCount_zeroTwist_pos _ _ _ _))
    (windingCoverSectorPartition_pos _ _ _ _ _ _ _)
  · apply Finset.prod_pos
    intro e _
    unfold windingCoverSelectionBaseline
    split
    · exact Real.exp_pos _
    · norm_num
  · apply Finset.prod_pos
    intro e he
    rw [windingCoverSelectionActivity, if_pos (hF e he)]
    apply sub_pos.mpr
    rw [← Real.exp_zero, Real.exp_lt_exp]
    exact mul_pos (by norm_num) (hK e)

theorem windingCoverRatio_pos_le_one (src dst : E → V) (K : E → ℝ)
    (hK : ∀ e, 0 ≤ K e) (h : V → ℝ) (twist : E → Bool) :
    0 < windingCoverRatio src dst K h twist ∧ windingCoverRatio src dst K h twist ≤ 1 := by
  have hbase := pow_pos (windingBasePartition_pos src dst K h) 2
  constructor
  · exact div_pos (windingCoverPartition_pos src dst K h twist) hbase
  · rw [windingCoverRatio_eq_selectionProbability]
    unfold windingCoverSelectionProbability
    apply (div_le_one hbase).2
    rw [← windingCoverSelectionMass_sum]
    apply Finset.sum_le_sum
    intro d _
    apply Finset.sum_le_sum
    intro F _
    split
    · exact le_rfl
    · exact windingCoverSelectionMass_nonneg src dst K hK h d F

/-- A twist on the base graph is compatible if one spin assignment satisfies
its signed constraints on all base edges. -/
def windingCoverGloballyCompatible (src dst : E → V) (twist : E → Bool) : Prop :=
  ∃ s : V → Bool, ∀ e : E, s (src e) = (twist e ^^ s (dst e))

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem windingCoverSelectionEvent_of_global (src dst : E → V) (twist : E → Bool)
    (hc : windingCoverGloballyCompatible src dst twist) (d : V → Bool) (F : Finset E) :
    windingCoverSelectionEvent src dst d twist F := by
  obtain ⟨s, hs⟩ := hc
  refine ⟨fun v => s v.val, ?_⟩
  intro e _
  unfold windingCoverEdgeConstraint
  split
  · exact hs e
  · trivial

omit [Fintype V] [DecidableEq V] [DecidableEq E] in
private theorem windingCoverSelectionEvent_full (src dst : E → V) (twist : E → Bool) :
    windingCoverSelectionEvent src dst (fun _ => true) twist Finset.univ ↔
      windingCoverGloballyCompatible src dst twist := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨fun v => s ⟨v, by simp [windingCoverSector]⟩, ?_⟩
    intro e
    simpa [windingCoverEdgeConstraint, windingCoverInternalEdge, windingCoverSector] using
      hs e (Finset.mem_univ e)
  · intro hc
    exact windingCoverSelectionEvent_of_global src dst twist hc _ _

theorem windingCoverRatio_eq_one_of_global (src dst : E → V) (K : E → ℝ) (h : V → ℝ)
    (twist : E → Bool) (hc : windingCoverGloballyCompatible src dst twist) :
    windingCoverRatio src dst K h twist = 1 := by
  rw [windingCoverRatio_eq_selectionProbability]
  unfold windingCoverSelectionProbability
  simp only [windingCoverSelectionEvent_of_global src dst twist hc, if_true,
    windingCoverSelectionMass_sum]
  exact div_self (pow_pos (windingBasePartition_pos src dst K h) 2).ne'

/-- Strictly positive couplings put positive mass on selecting every edge
when all sites disagree, so an incompatible global twist strictly lowers the
cover partition ratio. -/
theorem windingCoverRatio_eq_one_iff_global (src dst : E → V) (K : E → ℝ)
    (hK : ∀ e, 0 < K e) (h : V → ℝ) (twist : E → Bool) :
    windingCoverRatio src dst K h twist = 1 ↔ windingCoverGloballyCompatible src dst twist := by
  classical
  constructor
  · intro heq
    by_contra hn
    rw [windingCoverRatio_eq_selectionProbability] at heq
    unfold windingCoverSelectionProbability at heq
    have hbase := pow_pos (windingBasePartition_pos src dst K h) 2
    have hn' : ¬ windingCoverSelectionEvent src dst (fun _ => true) twist Finset.univ :=
      fun he => hn ((windingCoverSelectionEvent_full src dst twist).1 he)
    have hmass := windingCoverSelectionMass_pos src dst K hK h (fun _ => true) Finset.univ
      (fun e _ => by simp [windingCoverInternalEdge, windingCoverSector])
    have hle (d : V → Bool) (F : Finset E) :
        (if windingCoverSelectionEvent src dst d twist F then
          windingCoverSelectionMass src dst K h d F else 0) ≤
            windingCoverSelectionMass src dst K h d F := by
      classical
      split
      · exact le_rfl
      · exact windingCoverSelectionMass_nonneg src dst K (fun e => (hK e).le) h d F
    have htotal : (∑ d : V → Bool, ∑ F ∈ (Finset.univ : Finset E).powerset,
        if windingCoverSelectionEvent src dst d twist F then windingCoverSelectionMass src dst K h d F
        else 0) < (windingBasePartition src dst K h)^2 := by
      classical
      rw [← windingCoverSelectionMass_sum]
      apply Finset.sum_lt_sum (fun d _ => Finset.sum_le_sum (fun F _ => hle d F))
      refine ⟨fun _ => true, Finset.mem_univ _, ?_⟩
      apply Finset.sum_lt_sum (fun F _ => hle _ F)
      exact ⟨Finset.univ, Finset.mem_powerset_self _, by simpa [hn'] using hmass⟩
    exact (ne_of_lt ((div_lt_one hbase).2 htotal)) heq
  · exact windingCoverRatio_eq_one_of_global src dst K h twist

/-- Probability mass of one disagreement set and one selected edge set under
the common untwisted law. -/
noncomputable def windingCoverSelectionProbabilityMass (src dst : E → V) (K : E → ℝ)
    (h : V → ℝ) (d : V → Bool) (F : Finset E) : ℝ :=
  windingCoverSelectionMass src dst K h d F / (windingBasePartition src dst K h)^2

theorem windingCoverSelectionProbabilityMass_nonneg (src dst : E → V) (K : E → ℝ)
    (hK : ∀ e, 0 ≤ K e) (h : V → ℝ) (d : V → Bool) (F : Finset E) :
    0 ≤ windingCoverSelectionProbabilityMass src dst K h d F :=
  div_nonneg (windingCoverSelectionMass_nonneg src dst K hK h d F) (sq_nonneg _)

theorem windingCoverSelectionProbabilityMass_sum (src dst : E → V) (K : E → ℝ) (h : V → ℝ) :
    (∑ d : V → Bool, ∑ F ∈ (Finset.univ : Finset E).powerset,
      windingCoverSelectionProbabilityMass src dst K h d F) = 1 := by
  unfold windingCoverSelectionProbabilityMass
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [windingCoverSelectionMass_sum]
  exact mul_inv_cancel₀ (pow_pos (windingBasePartition_pos src dst K h) 2).ne'

theorem windingCoverSelectionProbability_eq_sum (src dst : E → V) (K : E → ℝ)
    (h : V → ℝ) (twist : E → Bool) :
    windingCoverSelectionProbability src dst K h twist = by
      classical
      exact ∑ d : V → Bool, ∑ F ∈ (Finset.univ : Finset E).powerset,
        if windingCoverSelectionEvent src dst d twist F then
          windingCoverSelectionProbabilityMass src dst K h d F else 0 := by
  classical
  unfold windingCoverSelectionProbability windingCoverSelectionProbabilityMass
  simp_rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro F _
  split <;> simp

end IsingInAField
