import IsingInAField.WindingCoverMixture
import IsingInAField.WindingFiniteGKS

namespace IsingInAField

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

private def windingCoverCharacters (src dst : E → V) : E ⊕ V → WindingSpinCharacter V
  | .inl e => (WindingSpinCharacter.spin (src e)).mul (WindingSpinCharacter.spin (dst e))
  | .inr v => WindingSpinCharacter.spin v

private def windingMaskedCoupling (src dst : E → V) (K : E → ℝ) (H : V → ℝ)
    (d : V → Bool) : E ⊕ V → ℝ
  | .inl e => if d (src e) = true ∧ d (dst e) = true then 2 * K e else 0
  | .inr v => H v

/-- Full-vertex partition with fixed fields and only the bonds induced by
the chosen vertex set active. -/
noncomputable def windingMaskedPartition (src dst : E → V) (K : E → ℝ) (H : V → ℝ)
    (d : V → Bool) : ℝ :=
  windingCharacterPartition (windingCoverCharacters src dst) (windingMaskedCoupling src dst K H d)

private theorem windingMaskedPartition_logSupermodular (src dst : E → V) (K : E → ℝ)
    (H : V → ℝ) (hK : ∀ e, 0 ≤ K e) (hH : ∀ v, 0 ≤ H v) (d D : V → Bool) :
    windingMaskedPartition src dst K H d * windingMaskedPartition src dst K H D ≤
      windingMaskedPartition src dst K H (d ⊓ D) *
        windingMaskedPartition src dst K H (d ⊔ D) := by
  let a := windingCoverCharacters src dst
  let J := windingMaskedCoupling src dst K H (d ⊓ D)
  let U (i : E ⊕ V) := windingMaskedCoupling src dst K H d i - J i
  let T (i : E ⊕ V) := windingMaskedCoupling src dst K H D i - J i
  have hJ : ∀ i, 0 ≤ J i := by
    intro i
    cases i with
    | inl e =>
      simp only [J, windingMaskedCoupling]
      split
      · exact mul_nonneg (by norm_num) (hK e)
      · exact le_rfl
    | inr v => exact hH v
  have hU : ∀ i, 0 ≤ U i := by
    intro i
    cases i with
    | inl e =>
      unfold U J windingMaskedCoupling
      cases hs : d (src e) <;> cases ht : d (dst e) <;>
        cases hS : D (src e) <;> cases hT : D (dst e) <;>
        simp [Pi.inf_apply, hs, ht, hS, hT, mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hK e)]
    | inr v => simp [U, J, windingMaskedCoupling]
  have hT : ∀ i, 0 ≤ T i := by
    intro i
    cases i with
    | inl e =>
      unfold T J windingMaskedCoupling
      cases hs : d (src e) <;> cases ht : d (dst e) <;>
        cases hS : D (src e) <;> cases hT : D (dst e) <;>
        simp [Pi.inf_apply, hs, ht, hS, hT, mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (hK e)]
    | inr v => simp [T, J, windingMaskedCoupling]
  have hu : (fun i => J i + U i) = windingMaskedCoupling src dst K H d := by
    funext i
    simp [U]
  have ht : (fun i => J i + T i) = windingMaskedCoupling src dst K H D := by
    funext i
    simp [T]
  have hc := windingCharacterPartition_cross a J U T hJ hU hT
  rw [hu, ht] at hc
  have hmono : (fun i => J i + U i + T i) ≤ windingMaskedCoupling src dst K H (d ⊔ D) := by
    intro i
    cases i with
    | inl e =>
      change J (.inl e) + U (.inl e) + T (.inl e) ≤
        windingMaskedCoupling src dst K H (d ⊔ D) (.inl e)
      unfold U T J windingMaskedCoupling
      cases hs : d (src e) <;> cases ht : d (dst e) <;>
        cases hS : D (src e) <;> cases hT : D (dst e) <;>
        simp [Pi.inf_apply, Pi.sup_apply, hs, ht, hS, hT] <;> linarith [hK e]
    | inr v => simp [U, T, J, windingMaskedCoupling]
  have hnonneg (i : E ⊕ V) : 0 ≤ J i + U i + T i := add_nonneg (add_nonneg (hJ i) (hU i)) (hT i)
  exact hc.trans (mul_le_mul_of_nonneg_left
    (windingCharacterPartition_mono a hnonneg hmono) (windingCharacterPartition_pos a J).le)

private def windingSectorBit (d : V → Bool) (disagree : Bool) (v : V) : Bool :=
  if disagree then d v else !d v

omit [Fintype V] [DecidableEq V] in
private theorem windingSectorBit_true (d : V → Bool) (disagree : Bool) (v : V) :
    windingSectorBit d disagree v = true ↔ windingCoverSector d disagree v := by
  cases disagree <;> cases hd : d v <;> simp [windingSectorBit, windingCoverSector, hd]

private def windingSectorField (h : V → ℝ) (disagree : Bool) (v : V) : ℝ :=
  if disagree then 0 else 2 * h v

/-- Partition factor of the isolated vertices outside an induced domain.
Each spin is retained with its original field. -/
noncomputable def windingOutsideFieldPartition (H : V → ℝ) (d : V → Bool) : ℝ :=
  ∏ v, if d v = true then 1 else (∑ b : Bool, Real.exp (H v * chainSpin b))

omit [DecidableEq V] in
private theorem windingOutsideFieldPartition_pos (H : V → ℝ) (d : V → Bool) :
    0 < windingOutsideFieldPartition H d := by
  unfold windingOutsideFieldPartition
  apply Finset.prod_pos
  intro v _
  split
  · exact zero_lt_one
  · exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨false, Finset.mem_univ _⟩

omit [DecidableEq V] in
private theorem windingOutsideFieldPartition_modular (H : V → ℝ) (d D : V → Bool) :
    windingOutsideFieldPartition H d * windingOutsideFieldPartition H D =
      windingOutsideFieldPartition H (d ⊓ D) * windingOutsideFieldPartition H (d ⊔ D) := by
  unfold windingOutsideFieldPartition
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  cases hd : d v <;> cases hD : D v <;> simp [Pi.inf_apply, Pi.sup_apply, hd, hD]

private theorem windingOutsideFieldPartition_eq_subtype (H : V → ℝ) (d : V → Bool)
    (disagree : Bool) :
    windingOutsideFieldPartition H (windingSectorBit d disagree) =
      ∑ t : {v // ¬ windingCoverSector d disagree v} → Bool,
        Real.exp (∑ v : {v // ¬ windingCoverSector d disagree v}, H v.val * chainSpin (t v)) := by
  classical
  simp only [Real.exp_sum]
  rw [← Fintype.prod_sum (fun (v : {v // ¬ windingCoverSector d disagree v}) (b : Bool) =>
    Real.exp (H v.val * chainSpin b))]
  unfold windingOutsideFieldPartition
  simp only [windingSectorBit_true]
  rw [show (∏ v : V, if windingCoverSector d disagree v then 1 else
      ∑ b : Bool, Real.exp (H v * chainSpin b)) =
      ∏ v : V, if ¬ windingCoverSector d disagree v then
        ∑ b : Bool, Real.exp (H v * chainSpin b) else 1 by
    apply Finset.prod_congr rfl
    intro v _
    by_cases hv : windingCoverSector d disagree v <;> simp [hv]]
  rw [← Finset.prod_filter]
  apply Finset.prod_subtype
  intro v
  simp

omit [DecidableEq E] in
theorem windingMaskedPartition_eq_induced_mul_outside
    (src dst : E → V) (K : E → ℝ) (h : V → ℝ) (d : V → Bool) (disagree : Bool) :
    windingMaskedPartition src dst K (windingSectorField h disagree) (windingSectorBit d disagree) =
      windingCoverSectorPartition src dst K h (fun _ => false) d disagree *
        windingOutsideFieldPartition (windingSectorField h disagree) (windingSectorBit d disagree) := by
  classical
  let H := windingSectorField h disagree
  let p := windingCoverSector d disagree
  let split : (V → Bool) ≃ ({v // p v} → Bool) × ({v // ¬p v} → Bool) :=
    Equiv.piEquivPiSubtypeProd p (fun _ => Bool)
  unfold windingMaskedPartition windingCharacterPartition windingCharacterMoment
    WindingSpinCharacter.one windingCoverSectorPartition
  rw [windingOutsideFieldPartition_eq_subtype, Finset.sum_mul]
  simp_rw [Finset.mul_sum, mul_one, ← Real.exp_add]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv split _ _ ?_
  intro s
  change Real.exp (windingCharacterEnergy (windingCoverCharacters src dst)
      (windingMaskedCoupling src dst K H (windingSectorBit d disagree)) s) =
    Real.exp (windingCoverSectorEnergy src dst K h (fun _ => false) d disagree (fun v => s v.val) +
      ∑ v : {v // ¬p v}, H v.val * chainSpin (s v.val))
  congr 1
  unfold windingCharacterEnergy windingCoverSectorEnergy
  rw [Fintype.sum_sum_type, add_assoc]
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    simp only [windingCoverCharacters, WindingSpinCharacter.mul, WindingSpinCharacter.spin,
      windingMaskedCoupling, windingSectorBit_true, chainSpin, Bool.false_eq_true, if_false, ite_self]
    by_cases he : windingCoverSector d disagree (src e) ∧ windingCoverSector d disagree (dst e)
    · simp [he, mul_assoc]
    · simp [he]
  · change (∑ v : V, H v * chainSpin (s v)) = _
    have hfield := Fintype.sum_subtype_add_sum_subtype p (fun v => H v * chainSpin (s v))
    rw [← hfield]
    congr 1
    have hsub := Finset.sum_subtype (p := p) (F := inferInstance) ((Finset.univ : Finset V).filter p)
      (fun v => by simp) (fun v => H v * chainSpin (s v))
    rw [← hsub, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : p v
    · cases disagree <;> simp [p, H, windingSectorField] at hv ⊢
    · have hv' : ¬ windingCoverSector d disagree v := hv
      simp [hv, hv']

omit [Fintype V] [DecidableEq V] in
private theorem windingSectorBit_inf (d D : V → Bool) (b : Bool) :
    windingSectorBit (d ⊓ D) b =
      if b then windingSectorBit d b ⊓ windingSectorBit D b
      else windingSectorBit d b ⊔ windingSectorBit D b := by
  funext v
  cases b <;> cases hd : d v <;> cases hD : D v <;>
    simp [windingSectorBit, Pi.inf_apply, Pi.sup_apply, hd, hD]

omit [Fintype V] [DecidableEq V] in
private theorem windingSectorBit_sup (d D : V → Bool) (b : Bool) :
    windingSectorBit (d ⊔ D) b =
      if b then windingSectorBit d b ⊔ windingSectorBit D b
      else windingSectorBit d b ⊓ windingSectorBit D b := by
  funext v
  cases b <;> cases hd : d v <;> cases hD : D v <;>
    simp [windingSectorBit, Pi.inf_apply, Pi.sup_apply, hd, hD]

/-- The actual induced-sector partition is log-supermodular in the chosen
disagreement set. Complementation exchanges meet and join for the agreement
sector, and isolated-vertex factors cancel multiplicatively. -/
theorem windingCoverSectorPartition_logSupermodular
    (src dst : E → V) (K : E → ℝ) (h : V → ℝ) (hK : ∀ e, 0 ≤ K e)
    (hh : ∀ v, 0 ≤ h v) (b : Bool) (d D : V → Bool) :
    windingCoverSectorPartition src dst K h (fun _ => false) d b *
        windingCoverSectorPartition src dst K h (fun _ => false) D b ≤
      windingCoverSectorPartition src dst K h (fun _ => false) (d ⊓ D) b *
        windingCoverSectorPartition src dst K h (fun _ => false) (d ⊔ D) b := by
  let H := windingSectorField h b
  let P (q : V → Bool) := windingMaskedPartition src dst K H q
  let O (q : V → Bool) := windingOutsideFieldPartition H (windingSectorBit q b)
  let Z (q : V → Bool) := windingCoverSectorPartition src dst K h (fun _ => false) q b
  have hH (v : V) : 0 ≤ H v := by
    dsimp [H, windingSectorField]
    split
    · exact le_rfl
    · exact mul_nonneg (by norm_num) (hh v)
  have hW : P (windingSectorBit d b) * P (windingSectorBit D b) ≤
      P (windingSectorBit (d ⊓ D) b) * P (windingSectorBit (d ⊔ D) b) := by
    have hmasked := windingMaskedPartition_logSupermodular src dst K H hK hH
      (windingSectorBit d b) (windingSectorBit D b)
    rw [windingSectorBit_inf, windingSectorBit_sup]
    cases b
    · simpa only [Bool.false_eq_true, if_false,
        mul_comm (P (windingSectorBit d false ⊔ windingSectorBit D false))] using hmasked
    · exact hmasked
  have hO : O d * O D = O (d ⊓ D) * O (d ⊔ D) := by
    have hmod := windingOutsideFieldPartition_modular H (windingSectorBit d b) (windingSectorBit D b)
    unfold O
    rw [windingSectorBit_inf, windingSectorBit_sup]
    cases b
    · simpa only [Bool.false_eq_true, if_false,
        mul_comm (windingOutsideFieldPartition H (windingSectorBit d false ⊔ windingSectorBit D false))]
        using hmod
    · exact hmod
  have hfactor (q : V → Bool) : P (windingSectorBit q b) = Z q * O q :=
    windingMaskedPartition_eq_induced_mul_outside src dst K h q b
  simp only [hfactor] at hW
  change Z d * Z D ≤ Z (d ⊓ D) * Z (d ⊔ D)
  have hpos : 0 < O d * O D := mul_pos (windingOutsideFieldPartition_pos _ _)
    (windingOutsideFieldPartition_pos _ _)
  apply (mul_le_mul_left hpos).mp
  calc
    _ = (Z d * O d) * (Z D * O D) := by ring
    _ ≤ (Z (d ⊓ D) * O (d ⊓ D)) * (Z (d ⊔ D) * O (d ⊔ D)) := hW
    _ = _ := by rw [hO]; ring

omit [DecidableEq E] in
private theorem windingInducedSectorPartition_pos (src dst : E → V) (K : E → ℝ)
    (h : V → ℝ) (d : V → Bool) (b : Bool) :
    0 < windingCoverSectorPartition src dst K h (fun _ => false) d b := by
  unfold windingCoverSectorPartition
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => false, Finset.mem_univ _⟩

/-- The true disagreement-set marginal of the independent replicas
satisfies the lattice condition at nonnegative bonds and fields. -/
theorem windingCoverDisagreementMass_logSupermodular
    (src dst : E → V) (K : E → ℝ) (h : V → ℝ) (hK : ∀ e, 0 ≤ K e)
    (hh : ∀ v, 0 ≤ h v) (d D : V → Bool) :
    windingCoverDisagreementMass src dst K h d * windingCoverDisagreementMass src dst K h D ≤
      windingCoverDisagreementMass src dst K h (d ⊓ D) *
        windingCoverDisagreementMass src dst K h (d ⊔ D) := by
  let Z (q : V → Bool) (b : Bool) :=
    windingCoverSectorPartition src dst K h (fun _ => false) q b
  simp only [windingCoverDisagreementMass_eq_sectors]
  change (Z d true * Z d false) * (Z D true * Z D false) ≤
    (Z (d ⊓ D) true * Z (d ⊓ D) false) * (Z (d ⊔ D) true * Z (d ⊔ D) false)
  have hl := windingCoverSectorPartition_logSupermodular src dst K h hK hh true d D
  have hr := windingCoverSectorPartition_logSupermodular src dst K h hK hh false d D
  have hp (q : V → Bool) (b : Bool) : 0 ≤ Z q b :=
    (windingInducedSectorPartition_pos src dst K h q b).le
  calc
    _ = (Z d true * Z D true) * (Z d false * Z D false) := by ring
    _ ≤ (Z (d ⊓ D) true * Z (d ⊔ D) true) *
        (Z (d ⊓ D) false * Z (d ⊔ D) false) :=
      mul_le_mul hl hr (mul_nonneg (hp d false) (hp D false))
        (mul_nonneg (hp (d ⊓ D) true) (hp (d ⊔ D) true))
    _ = _ := by ring

/-- The double-cover partition ratio is supermultiplicative under pointwise
twist addition for nonnegative bonds and fields. -/
theorem windingCoverRatio_mul_le_xor (src dst : E → V) (K : E → ℝ) (h : V → ℝ)
    (hK : ∀ e, 0 ≤ K e) (hh : ∀ v, 0 ≤ h v) (a b : E → Bool) :
    windingCoverRatio src dst K h a * windingCoverRatio src dst K h b ≤
      windingCoverRatio src dst K h (fun e => a e ^^ b e) :=
  windingCoverRatio_mul_le_xor_of_disagreement_logSupermodular src dst K hK h
    (windingCoverDisagreementMass_logSupermodular src dst K h hK hh) a b

end IsingInAField
