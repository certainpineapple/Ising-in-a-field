import IsingInAField.WindingRandomClusterFKG

namespace IsingInAField

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- A selected edge set is supported in a disagreement domain when both
ends of each selected edge lie in that domain. -/
def windingCoverSelectionSupported (src dst : E → V) (d : V → Bool) (F : Finset E) : Prop :=
  ∀ e ∈ F, windingCoverInternalEdge src dst d e

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem windingCoverSelectionSupported_mono (src dst : E → V) {d D : V → Bool}
    (hle : d ≤ D) (F : Finset E) :
    windingCoverSelectionSupported src dst d F → windingCoverSelectionSupported src dst D F := by
  intro h e he
  obtain ⟨hsrc, hdst⟩ := h e he
  change d (src e) = true at hsrc
  change d (dst e) = true at hdst
  have extend (v : V) (hv : d v = true) : D v = true := by
    have hb := hle v
    rw [hv] at hb
    exact le_antisymm (by cases D v <;> decide) hb
  exact ⟨extend _ hsrc, extend _ hdst⟩

private abbrev WindingAgreementSpin (d : V → Bool) :=
  {v // windingCoverSector d false v} → Bool

/-- The count of unconstrained spins outside the disagreement domain. -/
noncomputable def windingOutsideSpinCount (d : V → Bool) : ℝ :=
  ∑ _ : WindingAgreementSpin d, 1

private theorem windingOutsideSpinCount_pos (d : V → Bool) : 0 < windingOutsideSpinCount d := by
  unfold windingOutsideSpinCount
  exact Finset.sum_pos (fun _ _ => zero_lt_one) ⟨fun _ => false, Finset.mem_univ _⟩

/-- Unsigned constraint count with spins on the whole base graph. -/
noncomputable def windingFullConstraintCount (src dst : E → V) (F : Finset E) : ℝ :=
  ∑ s : V → Bool, if ∀ e ∈ F, s (src e) = s (dst e) then 1 else 0

/-- Passing from the induced domain to all base vertices adds independent
spins outside the domain when the selected edges are supported inside. -/
theorem windingFullConstraintCount_eq (src dst : E → V) (d : V → Bool) (F : Finset E)
    (hs : windingCoverSelectionSupported src dst d F) :
    windingFullConstraintCount src dst F =
      windingCoverConstraintCount src dst d (fun _ => false) F * windingOutsideSpinCount d := by
  unfold windingFullConstraintCount windingCoverConstraintCount windingOutsideSpinCount
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, mul_one]
  rw [← Fintype.sum_prod_type']
  let split : (V → Bool) ≃ WindingDisagreementSpin d × WindingAgreementSpin d :=
    Equiv.piEquivPiSubtypeProd (fun v => d v = true) (fun _ => Bool)
  refine Fintype.sum_equiv split _ _ ?_
  intro s
  have hp : (∀ e ∈ F, s (src e) = s (dst e)) ↔
      ∀ e ∈ F, windingCoverEdgeConstraint src dst d (fun _ => false) (fun v => s v.val) e := by
    constructor
    · intro he e heF
      simpa only [windingCoverEdgeConstraint, dif_pos (hs e heF), Bool.false_xor] using he e heF
    · intro he e heF
      simpa only [windingCoverEdgeConstraint, dif_pos (hs e heF), Bool.false_xor] using he e heF
  change (if ∀ e ∈ F, s (src e) = s (dst e) then (1 : ℝ) else 0) =
    if ∀ e ∈ F, windingCoverEdgeConstraint src dst d (fun _ => false) (fun v => s v.val) e
      then 1 else 0
  simp only [hp]

/-- Full-vertex selected-edge weight restricted to the active domain. -/
noncomputable def windingRestrictedFullWeight (src dst : E → V) (K : E → ℝ)
    (d : V → Bool) (F : Finset E) : ℝ := by
  classical
  exact if windingCoverSelectionSupported src dst d F then
    (∏ e ∈ F, (Real.exp (4 * K e) - 1)) * windingFullConstraintCount src dst F
  else 0

theorem windingRestrictedFullWeight_eq_scale (src dst : E → V) (K : E → ℝ)
    (d : V → Bool) (F : Finset E) :
    windingRestrictedFullWeight src dst K d F =
      windingOutsideSpinCount d * windingRandomClusterWeight src dst K d F := by
  classical
  unfold windingRestrictedFullWeight windingRandomClusterWeight
  by_cases hf : windingCoverSelectionSupported src dst d F
  · rw [if_pos hf, windingFullConstraintCount_eq src dst d F hf]
    have hprod : (∏ e ∈ F, windingCoverSelectionActivity src dst K d e) =
        ∏ e ∈ F, (Real.exp (4 * K e) - 1) := by
      apply Finset.prod_congr rfl
      intro e he
      simp only [windingCoverSelectionActivity, if_pos (hf e he)]
    rw [hprod]
    ring
  · rw [if_neg hf]
    have hx : ∃ e ∈ F, ¬ windingCoverInternalEdge src dst d e := by
      simpa only [windingCoverSelectionSupported, not_forall, exists_prop] using hf
    obtain ⟨e, he, hnot⟩ := hx
    have hprod : (∏ x ∈ F, windingCoverSelectionActivity src dst K d x) = 0 := by
      apply Finset.prod_eq_zero he
      simp only [windingCoverSelectionActivity, if_neg hnot]
    simp [hprod]

private noncomputable def windingDomainClosedIndicator (src dst : E → V) (d : V → Bool)
    (F : Finset E) : ℝ := by
  classical
  exact if windingCoverSelectionSupported src dst d F then 1 else 0

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem windingDomainClosedIndicator_antitone (src dst : E → V) (d : V → Bool) :
    Antitone (windingDomainClosedIndicator src dst d) := by
  classical
  intro F G hFG
  unfold windingDomainClosedIndicator
  by_cases hG : windingCoverSelectionSupported src dst d G
  · have hF : windingCoverSelectionSupported src dst d F :=
      fun e he => hG e (hFG he)
    simp [hG, hF]
  · simp [hG]
    split <;> norm_num

/-- Restricting the larger domain to configurations with no selected
new edge recovers the smaller domain's full-vertex weight. -/
theorem windingRestrictedFullWeight_condition (src dst : E → V) (K : E → ℝ)
    {d D : V → Bool} (hle : d ≤ D) (F : Finset E) :
    windingRestrictedFullWeight src dst K D F * windingDomainClosedIndicator src dst d F =
      windingRestrictedFullWeight src dst K d F := by
  classical
  unfold windingRestrictedFullWeight windingDomainClosedIndicator
  by_cases hf : windingCoverSelectionSupported src dst d F
  · simp [hf, windingCoverSelectionSupported_mono src dst hle F hf]
  · simp [hf]

omit [DecidableEq E] in
private theorem windingWeightedMean_scale (w f : Finset E → ℝ) (c : ℝ) (hc : c ≠ 0) :
    windingWeightedMean (fun F => c * w F) f = windingWeightedMean w f := by
  unfold windingWeightedMean
  simp only [mul_assoc, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc

/-- The random-cluster law is stochastically increasing with the disagreement
domain. In this orientation the expectation of every antitone observable in
the larger domain is at most its expectation in the smaller one. -/
theorem windingRandomClusterMean_antitone_domain (src dst : E → V) (K : E → ℝ)
    (hK : ∀ e, 0 ≤ K e) {d D : V → Bool} (hle : d ≤ D)
    (f : Finset E → ℝ) (hf : Antitone f) :
    windingWeightedMean (windingRandomClusterWeight src dst K D) f ≤
      windingWeightedMean (windingRandomClusterWeight src dst K d) f := by
  let w := windingRandomClusterWeight src dst K D
  let a := windingRandomClusterWeight src dst K d
  let I := windingDomainClosedIndicator src dst d
  have hcD := windingOutsideSpinCount_pos D
  have hcd := windingOutsideSpinCount_pos d
  have hw := windingRandomClusterWeight_sum_pos src dst K hK D
  have ha := windingRandomClusterWeight_sum_pos src dst K hK d
  have hrestrict (F : Finset E) :
      w F * I F = (windingOutsideSpinCount d / windingOutsideSpinCount D) * a F := by
    have h := windingRestrictedFullWeight_condition src dst K hle F
    simp only [windingRestrictedFullWeight_eq_scale] at h
    change w F * I F = _
    field_simp [hcD.ne']
    simpa only [w, a, I, mul_assoc, mul_comm, mul_left_comm] using h
  have hi := windingRandomClusterWeight_fkg src dst K hK D (fun F => -f F) (fun F => -I F)
    (fun _ _ hab => neg_le_neg (hf hab))
    (fun _ _ hab => neg_le_neg (windingDomainClosedIndicator_antitone src dst d hab))
  change (∑ F, w F * -f F) * (∑ F, w F * -I F) ≤
    (∑ F, w F) * ∑ F, w F * (-f F * -I F) at hi
  have hneg (g : Finset E → ℝ) : (∑ F, w F * -g F) = -(∑ F, w F * g F) := by
    simp only [mul_neg, Finset.sum_neg_distrib]
  have hpair : (∑ F, w F * (-f F * -I F)) = ∑ F, w F * (f F * I F) := by
    simp only [neg_mul_neg]
  rw [hneg f, hneg I, neg_mul_neg, hpair] at hi
  have hm (F : Finset E) : w F * (f F * I F) =
      (windingOutsideSpinCount d / windingOutsideSpinCount D) * (a F * f F) := by
    calc
      _ = (w F * I F) * f F := by ring
      _ = _ := by rw [hrestrict]; ring
  simp only [hrestrict, hm, ← Finset.mul_sum] at hi
  have hc : 0 < windingOutsideSpinCount d / windingOutsideSpinCount D := div_pos hcd hcD
  have hfinal :
      (∑ F, w F * f F) * (∑ F, a F) ≤ (∑ F, a F * f F) * ∑ F, w F := by
    apply (mul_le_mul_left hc).1
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hi
  exact (div_le_div_iff₀ hw ha).2 hfinal

theorem windingRandomClusterWeight_zero_of_unsupported (src dst : E → V) (K : E → ℝ)
    (d : V → Bool) (F : Finset E) (hf : ¬ windingCoverSelectionSupported src dst d F) :
    windingRandomClusterWeight src dst K d F = 0 := by
  have hz : windingRestrictedFullWeight src dst K d F = 0 := by
    simp [windingRestrictedFullWeight, hf]
  rw [windingRestrictedFullWeight_eq_scale] at hz
  exact (mul_eq_zero.mp hz).resolve_left (windingOutsideSpinCount_pos d).ne'

end IsingInAField
