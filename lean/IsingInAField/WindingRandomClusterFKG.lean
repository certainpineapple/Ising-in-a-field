import IsingInAField.WindingDoubleCoverSelection
import IsingInAField.WindingFiniteFKG

namespace IsingInAField

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- The unsigned spin assignments satisfying all selected constraints in the
fixed disagreement sector. -/
abbrev WindingUnsignedAssignments (src dst : E → V) (d : V → Bool) (F : Finset E) :=
  {s : WindingDisagreementSpin d //
    ∀ e ∈ F, windingCoverEdgeConstraint src dst d (fun _ => false) s e}

private def windingSpinXor {d : V → Bool}
    (a b : WindingDisagreementSpin d) : WindingDisagreementSpin d :=
  fun v => a v ^^ b v

private theorem winding_xor_cross (a b c d : Bool) (h : (a ^^ b) = (c ^^ d)) :
    (a ^^ c) = (b ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [Bool.xor]

private theorem winding_xor_left_injective (a : Bool) :
    Function.Injective (fun b : Bool => a ^^ b) := by
  intro b c h
  cases a <;> cases b <;> cases c <;> simp_all [Bool.xor]

private theorem winding_xor_right_injective (b : Bool) :
    Function.Injective (fun a : Bool => a ^^ b) := by
  intro a c h
  cases a <;> cases b <;> cases c <;> simp_all [Bool.xor]

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem winding_unsignedConstraint_xor (src dst : E → V) (d : V → Bool)
    (s t : WindingDisagreementSpin d) (e : E)
    (hs : windingCoverEdgeConstraint src dst d (fun _ => false) s e)
    (ht : windingCoverEdgeConstraint src dst d (fun _ => false) t e) :
    windingCoverEdgeConstraint src dst d (fun _ => false) (windingSpinXor s t) e := by
  classical
  by_cases hi : windingCoverInternalEdge src dst d e
  · simp only [windingCoverEdgeConstraint, dif_pos hi, Bool.false_xor] at hs ht ⊢
    exact congrArg₂ (· ^^ ·) hs ht
  · simp [windingCoverEdgeConstraint, hi]

omit [DecidableEq V] [Fintype E] in
/-- Translating each nonempty xor fibre into the assignments for the union
gives an injection from assignments on two edge sets into assignments on
their intersection and union. -/
private theorem winding_unsignedAssignments_card (src dst : E → V) (d : V → Bool)
    (F G : Finset E) :
    Nat.card (WindingUnsignedAssignments src dst d F × WindingUnsignedAssignments src dst d G) ≤
      Nat.card (WindingUnsignedAssignments src dst d (F ∩ G) ×
        WindingUnsignedAssignments src dst d (F ∪ G)) := by
  classical
  let P := WindingUnsignedAssignments src dst d F × WindingUnsignedAssignments src dst d G
  let xorOf (p : P) : WindingDisagreementSpin d := windingSpinXor p.1.val p.2.val
  let Image := {q : WindingDisagreementSpin d // ∃ p : P, xorOf p = q}
  let image (p : P) : Image := ⟨xorOf p, p, rfl⟩
  let ref (q : Image) : P := Classical.choose q.property
  have href (q : Image) : xorOf (ref q) = q.val := Classical.choose_spec q.property
  let first (p : P) : WindingUnsignedAssignments src dst d (F ∩ G) :=
    ⟨xorOf p, fun e he => winding_unsignedConstraint_xor src dst d p.1.val p.2.val e
      (p.1.property e (Finset.mem_inter.mp he).1) (p.2.property e (Finset.mem_inter.mp he).2)⟩
  let delta (p : P) : WindingDisagreementSpin d := windingSpinXor (ref (image p)).1.val p.1.val
  have hdelta (p : P) : delta p = windingSpinXor (ref (image p)).2.val p.2.val := by
    funext v
    exact winding_xor_cross _ _ _ _ (congrFun (href (image p)) v)
  let second (p : P) : WindingUnsignedAssignments src dst d (F ∪ G) :=
    ⟨delta p, fun e he => by
      rcases Finset.mem_union.mp he with he | he
      · exact winding_unsignedConstraint_xor src dst d (ref (image p)).1.val p.1.val e
          ((ref (image p)).1.property e he) (p.1.property e he)
      · rw [hdelta]
        exact winding_unsignedConstraint_xor src dst d (ref (image p)).2.val p.2.val e
          ((ref (image p)).2.property e he) (p.2.property e he)⟩
  let encode (p : P) := (first p, second p)
  apply Nat.card_le_card_of_injective encode
  intro p q hpq
  have hxor : xorOf p = xorOf q := congrArg (fun out => out.1.val) hpq
  have himage : image p = image q := Subtype.ext hxor
  have hs : p.1.val = q.1.val := by
    funext v
    have hδ := congrFun (congrArg (fun out => out.2.val) hpq) v
    change ((ref (image p)).1.val v ^^ p.1.val v) =
      ((ref (image q)).1.val v ^^ q.1.val v) at hδ
    rw [himage] at hδ
    exact winding_xor_left_injective _ hδ
  apply Prod.ext (Subtype.ext hs)
  apply Subtype.ext
  funext v
  have hq := congrFun hxor v
  change (p.1.val v ^^ p.2.val v) = (q.1.val v ^^ q.2.val v) at hq
  rw [hs] at hq
  exact winding_xor_left_injective _ hq

private theorem windingCoverConstraintCount_eq_card (src dst : E → V) (d : V → Bool)
    (F : Finset E) :
    windingCoverConstraintCount src dst d (fun _ => false) F =
      (Nat.card (WindingUnsignedAssignments src dst d F) : ℝ) := by
  classical
  letI : Fintype (WindingUnsignedAssignments src dst d F) := Fintype.ofFinite _
  unfold windingCoverConstraintCount
  rw [Finset.sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The unsigned constraint count is log-supermodular in selected edges. -/
theorem windingCoverConstraintCount_logSupermodular (src dst : E → V) (d : V → Bool)
    (F G : Finset E) :
    windingCoverConstraintCount src dst d (fun _ => false) F *
        windingCoverConstraintCount src dst d (fun _ => false) G ≤
      windingCoverConstraintCount src dst d (fun _ => false) (F ∩ G) *
        windingCoverConstraintCount src dst d (fun _ => false) (F ∪ G) := by
  simp only [windingCoverConstraintCount_eq_card]
  have h := winding_unsignedAssignments_card src dst d F G
  simp only [Nat.card_prod] at h
  exact_mod_cast h

/-- The conditional random-cluster weight on selected edges, with component
weight two represented by the unsigned spin assignment count. -/
noncomputable def windingRandomClusterWeight (src dst : E → V) (K : E → ℝ)
    (d : V → Bool) (F : Finset E) : ℝ :=
  (∏ e ∈ F, windingCoverSelectionActivity src dst K d e) *
    windingCoverConstraintCount src dst d (fun _ => false) F

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem windingCoverSelectionActivity_nonneg (src dst : E → V) (K : E → ℝ)
    (hK : ∀ e, 0 ≤ K e) (d : V → Bool) (e : E) :
    0 ≤ windingCoverSelectionActivity src dst K d e := by
  unfold windingCoverSelectionActivity
  split
  · exact sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (by norm_num) (hK e)))
  · exact le_rfl

theorem windingRandomClusterWeight_nonneg (src dst : E → V) (K : E → ℝ)
    (hK : ∀ e, 0 ≤ K e) (d : V → Bool) : 0 ≤ windingRandomClusterWeight src dst K d := by
  intro F
  unfold windingRandomClusterWeight
  rw [windingCoverConstraintCount_eq_card]
  exact mul_nonneg (Finset.prod_nonneg fun e _ => windingCoverSelectionActivity_nonneg _ _ _ hK _ e)
    (Nat.cast_nonneg _)

theorem windingRandomClusterWeight_logSupermodular (src dst : E → V) (K : E → ℝ)
    (hK : ∀ e, 0 ≤ K e) (d : V → Bool) (F G : Finset E) :
    windingRandomClusterWeight src dst K d F * windingRandomClusterWeight src dst K d G ≤
      windingRandomClusterWeight src dst K d (F ∩ G) *
        windingRandomClusterWeight src dst K d (F ∪ G) := by
  let P (A : Finset E) := ∏ e ∈ A, windingCoverSelectionActivity src dst K d e
  let N (A : Finset E) := windingCoverConstraintCount src dst d (fun _ => false) A
  have hp (A : Finset E) : 0 ≤ P A :=
    Finset.prod_nonneg fun e _ => windingCoverSelectionActivity_nonneg _ _ _ hK _ e
  have hprod : P (F ∪ G) * P (F ∩ G) = P F * P G := Finset.prod_union_inter
  change (P F * N F) * (P G * N G) ≤ (P (F ∩ G) * N (F ∩ G)) * (P (F ∪ G) * N (F ∪ G))
  calc
    _ = (P F * P G) * (N F * N G) := by ring
    _ ≤ (P F * P G) * (N (F ∩ G) * N (F ∪ G)) :=
      mul_le_mul_of_nonneg_left (windingCoverConstraintCount_logSupermodular src dst d F G)
        (mul_nonneg (hp F) (hp G))
    _ = _ := by rw [← hprod]; ring

/-- The common selection mass at fixed disagreement set is proportional to
the random-cluster weight by a factor independent of the selected edges. -/
theorem windingCoverSelectionMass_eq_randomClusterFactor (src dst : E → V) (K : E → ℝ)
    (h : V → ℝ) (d : V → Bool) (F : Finset E) :
    windingCoverSelectionMass src dst K h d F =
      ((∏ e : E, windingCoverSelectionBaseline src dst K d e) *
        windingCoverSectorPartition src dst K h (fun _ => false) d false) *
      windingRandomClusterWeight src dst K d F := by
  unfold windingCoverSelectionMass windingRandomClusterWeight
  ring

theorem windingRandomClusterWeight_sum_pos (src dst : E → V) (K : E → ℝ)
    (hK : ∀ e, 0 ≤ K e) (d : V → Bool) :
    0 < ∑ F, windingRandomClusterWeight src dst K d F := by
  apply Finset.sum_pos' (fun F _ => windingRandomClusterWeight_nonneg src dst K hK d F)
  refine ⟨∅, Finset.mem_univ _, ?_⟩
  simp only [windingRandomClusterWeight, Finset.prod_empty, one_mul, windingCoverConstraintCount_eq_card]
  letI : Nonempty (WindingUnsignedAssignments src dst d ∅) :=
    ⟨⟨fun _ => false, by simp⟩⟩
  exact_mod_cast (Nat.card_pos (α := WindingUnsignedAssignments src dst d ∅))

/-- At fixed disagreement set, the random-cluster selected-edge weights
satisfy positive association. -/
theorem windingRandomClusterWeight_fkg (src dst : E → V) (K : E → ℝ)
    (hK : ∀ e, 0 ≤ K e) (d : V → Bool) (f g : Finset E → ℝ) (hf : Monotone f) (hg : Monotone g) :
    (∑ F, windingRandomClusterWeight src dst K d F * f F) *
        (∑ F, windingRandomClusterWeight src dst K d F * g F) ≤
      (∑ F, windingRandomClusterWeight src dst K d F) *
        (∑ F, windingRandomClusterWeight src dst K d F * (f F * g F)) :=
  windingWeightedFKG _ _ _ (windingRandomClusterWeight_nonneg src dst K hK d)
    (windingRandomClusterWeight_logSupermodular src dst K hK d) hf hg

/-- Normalized positive association at fixed disagreement set for decreasing
selected-edge observables. -/
theorem windingRandomClusterMean_fkg_antitone (src dst : E → V) (K : E → ℝ)
    (hK : ∀ e, 0 ≤ K e) (d : V → Bool) (f g : Finset E → ℝ) (hf : Antitone f) (hg : Antitone g) :
    windingWeightedMean (windingRandomClusterWeight src dst K d) f *
        windingWeightedMean (windingRandomClusterWeight src dst K d) g ≤
      windingWeightedMean (windingRandomClusterWeight src dst K d) (fun F => f F * g F) :=
  windingWeightedMean_fkg_antitone _ _ _
    (windingRandomClusterWeight_nonneg src dst K hK d)
    (windingRandomClusterWeight_sum_pos src dst K hK d)
    (windingRandomClusterWeight_logSupermodular src dst K hK d) hf hg

end IsingInAField
