import IsingInAField.WindingRandomClusterDomain
import IsingInAField.WindingDoubleCoverGram

namespace IsingInAField

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- Unnormalized marginal mass of the disagreement set in the common
selection law. -/
noncomputable def windingCoverDisagreementMass (src dst : E → V) (K : E → ℝ)
    (h : V → ℝ) (d : V → Bool) : ℝ :=
  ∑ F : Finset E, windingCoverSelectionMass src dst K h d F

omit [DecidableEq E] in
private theorem windingPowersetUniv :
    (Finset.univ : Finset E).powerset = Finset.univ := by
  ext F
  simp

theorem windingCoverDisagreementMass_eq_sectors (src dst : E → V) (K : E → ℝ)
    (h : V → ℝ) (d : V → Bool) :
    windingCoverDisagreementMass src dst K h d =
      windingCoverSectorPartition src dst K h (fun _ => false) d true *
        windingCoverSectorPartition src dst K h (fun _ => false) d false := by
  unfold windingCoverDisagreementMass
  rw [windingCoverDisagreementPartition_eq_selections, Finset.sum_mul, windingPowersetUniv]
  rfl

theorem windingCoverDisagreementMass_nonneg (src dst : E → V) (K : E → ℝ)
    (hK : ∀ e, 0 ≤ K e) (h : V → ℝ) : 0 ≤ windingCoverDisagreementMass src dst K h := by
  intro d
  unfold windingCoverDisagreementMass
  exact Finset.sum_nonneg fun F _ => windingCoverSelectionMass_nonneg src dst K hK h d F

theorem windingCoverDisagreementMass_sum (src dst : E → V) (K : E → ℝ) (h : V → ℝ) :
    (∑ d, windingCoverDisagreementMass src dst K h d) = (windingBasePartition src dst K h)^2 := by
  unfold windingCoverDisagreementMass
  simpa only [windingPowersetUniv] using windingCoverSelectionMass_sum src dst K h

/-- Expectation of an edge observable under the common law after forgetting
the disagreement set. -/
noncomputable def windingCoverMixedMean (src dst : E → V) (K : E → ℝ) (h : V → ℝ)
    (f : Finset E → ℝ) : ℝ :=
  (∑ d : V → Bool, ∑ F : Finset E, windingCoverSelectionMass src dst K h d F * f F) /
    (windingBasePartition src dst K h)^2

/-- The actual joint-law expectation is the marginal expectation of the
fixed-domain random-cluster conditional expectation. -/
theorem windingCoverMixedMean_eq_iterated (src dst : E → V) (K : E → ℝ)
    (hK : ∀ e, 0 ≤ K e) (h : V → ℝ) (f : Finset E → ℝ) :
    windingCoverMixedMean src dst K h f =
      windingWeightedMean (windingCoverDisagreementMass src dst K h)
        (fun d => windingWeightedMean (windingRandomClusterWeight src dst K d) f) := by
  unfold windingCoverMixedMean windingWeightedMean
  rw [windingCoverDisagreementMass_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  unfold windingCoverDisagreementMass
  simp only [windingCoverSelectionMass_eq_randomClusterFactor, mul_assoc, ← Finset.mul_sum]
  field_simp [(windingRandomClusterWeight_sum_pos src dst K hK d).ne']

private theorem windingWeightedMean_mono_observable {A : Type*} [Fintype A] (w f g : A → ℝ)
    (hw : 0 ≤ w) (hm : 0 ≤ ∑ x, w x) (hle : f ≤ g) :
    windingWeightedMean w f ≤ windingWeightedMean w g := by
  unfold windingWeightedMean
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hle x) (hw x)) hm

/-- The finite covariance decomposition for decreasing selected-edge
observables. The remaining lattice condition is on the disagreement-set
marginal, while all conditional associations come from the actual edge law. -/
theorem windingCoverMixedMean_fkg_of_disagreement_logSupermodular
    (src dst : E → V) (K : E → ℝ) (hK : ∀ e, 0 ≤ K e) (h : V → ℝ)
    (hmod : ∀ d D, windingCoverDisagreementMass src dst K h d *
        windingCoverDisagreementMass src dst K h D ≤
      windingCoverDisagreementMass src dst K h (d ⊓ D) *
        windingCoverDisagreementMass src dst K h (d ⊔ D))
    (f g : Finset E → ℝ) (hf : Antitone f) (hg : Antitone g) :
    windingCoverMixedMean src dst K h f * windingCoverMixedMean src dst K h g ≤
      windingCoverMixedMean src dst K h (fun F => f F * g F) := by
  let m := windingCoverDisagreementMass src dst K h
  let cond (f : Finset E → ℝ) (d : V → Bool) :=
    windingWeightedMean (windingRandomClusterWeight src dst K d) f
  have hm := windingCoverDisagreementMass_nonneg src dst K hK h
  have htotal : 0 < ∑ d, m d := by
    change 0 < ∑ d, windingCoverDisagreementMass src dst K h d
    rw [windingCoverDisagreementMass_sum]
    exact pow_pos (windingBasePartition_pos src dst K h) 2
  simp_rw [windingCoverMixedMean_eq_iterated src dst K hK h]
  change windingWeightedMean m (cond f) * windingWeightedMean m (cond g) ≤
    windingWeightedMean m (cond (fun F => f F * g F))
  calc
    _ ≤ windingWeightedMean m (fun d => cond f d * cond g d) :=
      windingWeightedMean_fkg_antitone _ _ _ hm htotal hmod
        (fun _ _ hle => windingRandomClusterMean_antitone_domain src dst K hK hle f hf)
        (fun _ _ hle => windingRandomClusterMean_antitone_domain src dst K hK hle g hg)
    _ ≤ _ := windingWeightedMean_mono_observable _ _ _ hm htotal.le
      (fun d => windingRandomClusterMean_fkg_antitone src dst K hK d f g hf hg)

/-- Compatibility of the selected edges as a subgraph of the base graph,
with all vertices available for the spin assignment. -/
def windingCoverGlobalSelectedEvent (src dst : E → V) (twist : E → Bool) (F : Finset E) : Prop :=
  ∃ s : V → Bool, ∀ e ∈ F, s (src e) = (twist e ^^ s (dst e))

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem windingCoverSelectionEvent_iff_globalSelected_of_supported
    (src dst : E → V) (d : V → Bool) (twist : E → Bool) (F : Finset E)
    (hs : windingCoverSelectionSupported src dst d F) :
    windingCoverSelectionEvent src dst d twist F ↔ windingCoverGlobalSelectedEvent src dst twist F := by
  constructor
  · rintro ⟨s, hc⟩
    let t (v : V) : Bool := if hv : d v = true then s ⟨v, hv⟩ else false
    refine ⟨t, fun e he => ?_⟩
    have he' := hs e he
    have hu : d (src e) = true := he'.1
    have hv : d (dst e) = true := he'.2
    simpa only [t, dif_pos hu, dif_pos hv, windingCoverEdgeConstraint, dif_pos he'] using hc e he
  · rintro ⟨s, hc⟩
    refine ⟨fun v => s v.val, fun e he => ?_⟩
    simpa only [windingCoverEdgeConstraint, dif_pos (hs e he)] using hc e he

/-- The decreasing indicator of global compatibility on the selected edges. -/
noncomputable def windingCoverGlobalSelectedIndicator (src dst : E → V)
    (twist : E → Bool) (F : Finset E) : ℝ := by
  classical
  exact if windingCoverGlobalSelectedEvent src dst twist F then 1 else 0

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem windingCoverGlobalSelectedIndicator_antitone (src dst : E → V)
    (twist : E → Bool) : Antitone (windingCoverGlobalSelectedIndicator src dst twist) := by
  classical
  intro F G hFG
  unfold windingCoverGlobalSelectedIndicator
  by_cases hG : windingCoverGlobalSelectedEvent src dst twist G
  · obtain ⟨s, hs⟩ := hG
    have hF : windingCoverGlobalSelectedEvent src dst twist F :=
      ⟨s, fun e he => hs e (hFG he)⟩
    simp [hF, show windingCoverGlobalSelectedEvent src dst twist G from ⟨s, hs⟩]
  · simp [hG]
    split <;> norm_num

theorem windingCoverRatio_eq_globalSelectedMean (src dst : E → V) (K : E → ℝ) (h : V → ℝ)
    (twist : E → Bool) :
    windingCoverRatio src dst K h twist =
      windingCoverMixedMean src dst K h (windingCoverGlobalSelectedIndicator src dst twist) := by
  classical
  unfold windingCoverRatio windingCoverMixedMean
  rw [windingCoverPartition_eq_selectionMass, windingPowersetUniv]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro F _
  by_cases hs : windingCoverSelectionSupported src dst d F
  · have he := windingCoverSelectionEvent_iff_globalSelected_of_supported src dst d twist F hs
    simp only [he, windingCoverGlobalSelectedIndicator]
    split <;> simp
  · rw [windingCoverSelectionMass_eq_randomClusterFactor,
      windingRandomClusterWeight_zero_of_unsupported src dst K d F hs, mul_zero, zero_mul]
    split <;> rfl

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
private theorem windingCoverGlobalSelectedIndicator_mul_le (src dst : E → V)
    (a b : E → Bool) (F : Finset E) :
    windingCoverGlobalSelectedIndicator src dst a F * windingCoverGlobalSelectedIndicator src dst b F ≤
      windingCoverGlobalSelectedIndicator src dst (fun e => a e ^^ b e) F := by
  classical
  let d : V → Bool := fun _ => true
  have hs : windingCoverSelectionSupported src dst d F := by
    intro e _
    simp [d, windingCoverInternalEdge, windingCoverSector]
  by_cases ha : windingCoverGlobalSelectedEvent src dst a F <;>
    by_cases hb : windingCoverGlobalSelectedEvent src dst b F
  · have hc := windingCoverSelectionEvent_xor src dst d F a b
      ((windingCoverSelectionEvent_iff_globalSelected_of_supported src dst d a F hs).2 ha)
      ((windingCoverSelectionEvent_iff_globalSelected_of_supported src dst d b F hs).2 hb)
    have hc' := (windingCoverSelectionEvent_iff_globalSelected_of_supported _ _ d _ F hs).1 hc
    simp [windingCoverGlobalSelectedIndicator, ha, hb, hc']
  all_goals
    simp [windingCoverGlobalSelectedIndicator, ha, hb]
    split <;> norm_num

/-- The original cover product inequality, conditional only on the
disagreement marginal's lattice condition. -/
theorem windingCoverRatio_mul_le_xor_of_disagreement_logSupermodular
    (src dst : E → V) (K : E → ℝ) (hK : ∀ e, 0 ≤ K e) (h : V → ℝ)
    (hmod : ∀ d D, windingCoverDisagreementMass src dst K h d *
        windingCoverDisagreementMass src dst K h D ≤
      windingCoverDisagreementMass src dst K h (d ⊓ D) *
        windingCoverDisagreementMass src dst K h (d ⊔ D))
    (a b : E → Bool) :
    windingCoverRatio src dst K h a * windingCoverRatio src dst K h b ≤
      windingCoverRatio src dst K h (fun e => a e ^^ b e) := by
  simp only [windingCoverRatio_eq_globalSelectedMean]
  refine le_trans (windingCoverMixedMean_fkg_of_disagreement_logSupermodular src dst K hK h hmod
    _ _ (windingCoverGlobalSelectedIndicator_antitone src dst a)
    (windingCoverGlobalSelectedIndicator_antitone src dst b)) ?_
  unfold windingCoverMixedMean
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  apply Finset.sum_le_sum
  intro d _
  apply Finset.sum_le_sum
  intro F _
  exact mul_le_mul_of_nonneg_left (windingCoverGlobalSelectedIndicator_mul_le src dst a b F)
    (windingCoverSelectionMass_nonneg src dst K hK h d F)

end IsingInAField
