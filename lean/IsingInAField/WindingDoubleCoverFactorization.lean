import IsingInAField.ChainGraphExpansion
import Mathlib.Logic.Equiv.Prod
import Mathlib.Tactic.Ring

namespace IsingInAField

/-- The two lifted bonds over one edge, with a sheet exchange at the destination. -/
def windingCoverBond (K : ℝ) (twist a₀ a₁ b₀ b₁ : Bool) : ℝ :=
  K * (chainSpin a₀ * chainSpin (if twist then b₁ else b₀) +
    chainSpin a₁ * chainSpin (if twist then b₀ else b₁))

/-- Across the disagreement cut the two lifted interactions cancel. Within
the disagreement sector the interaction gets the twist sign. -/
theorem windingCoverBond_disagreement (K : ℝ) (twist a b dₐ dᵦ : Bool) :
    windingCoverBond K twist a (a ^^ dₐ) b (b ^^ dᵦ) =
      if dₐ then
        if dᵦ then 2 * K * chainSpin twist * chainSpin a * chainSpin b else 0
      else
        if dᵦ then 0 else 2 * K * chainSpin a * chainSpin b := by
  cases twist <;> cases a <;> cases b <;> cases dₐ <;> cases dᵦ <;>
    norm_num [windingCoverBond, chainSpin, Bool.xor] <;> ring

/-- A site on the disagreement set has zero field contribution. -/
theorem windingCoverSite_disagreement (h : ℝ) (a d : Bool) :
    h * (chainSpin a + chainSpin (a ^^ d)) =
      if d then 0 else 2 * h * chainSpin a := by
  cases a <;> cases d <;> norm_num [chainSpin, Bool.xor] <;> ring

/-- Signed edge expansion used on the induced disagreement subgraph. -/
theorem windingCoverBond_signExpansion (K : ℝ) (twist a b : Bool) :
    Real.exp (2 * K * chainSpin twist * chainSpin a * chainSpin b) =
      Real.exp (-2 * K) *
        (1 + (Real.exp (4 * K) - 1) * if a = (twist ^^ b) then 1 else 0) := by
  cases twist <;> cases a <;> cases b <;> norm_num [chainSpin, Bool.xor] <;>
    rw [← Real.exp_add] <;> congr 1 <;> ring

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]

/-- With two independent sheet spins, the cover energy sums over the two
lifts of each indexed bond and the two site-field terms. -/
def windingCoverEnergy (src dst : E → V) (K : E → ℝ) (h : V → ℝ)
    (twist : E → Bool) (s t : V → Bool) : ℝ :=
  (∑ e : E, windingCoverBond (K e) (twist e) (s (src e)) (t (src e)) (s (dst e)) (t (dst e))) +
    ∑ v : V, h v * (chainSpin (s v) + chainSpin (t v))

/-- The first spin and the disagreement indicator specify both sheet spins. -/
def windingCoverReplicaEquiv (V : Type*) :
    ((V → Bool) × (V → Bool)) ≃ ((V → Bool) × (V → Bool)) where
  toFun p := (fun v => p.1 v ^^ p.2 v, p.1)
  invFun p := (p.2, fun v => p.2 v ^^ p.1 v)
  left_inv p := by
    apply Prod.ext
    · rfl
    · change (fun v => p.1 v ^^ (p.1 v ^^ p.2 v)) = p.2
      funext v
      cases p.1 v <;> cases p.2 v <;> rfl
  right_inv p := by
    apply Prod.ext
    · change (fun v => p.2 v ^^ (p.2 v ^^ p.1 v)) = p.1
      funext v
      cases p.1 v <;> cases p.2 v <;> rfl
    · rfl

/-- The sectors are the vertices in the disagreement set and its complement. -/
def windingCoverSector (d : V → Bool) (disagree : Bool) (v : V) : Prop :=
  if disagree then d v = true else d v ≠ true

private instance (d : V → Bool) (disagree : Bool) :
    DecidablePred (windingCoverSector d disagree) := fun v =>
  decidable_of_iff _ (Iff.rfl : (if disagree then d v = true else d v ≠ true) ↔ _)

private abbrev sectorRestrict (d : V → Bool) (disagree : Bool) (s : V → Bool) :
    {v // windingCoverSector d disagree v} → Bool := fun v => s v.val

/-- The Ising energy on one induced sector. The spins are defined on that
sector only. Its couplings are doubled, with twist signs on disagreement
bonds, and the field survives only on agreement vertices. -/
def windingCoverSectorEnergy (src dst : E → V) (K : E → ℝ) (h : V → ℝ)
    (twist : E → Bool) (d : V → Bool) (disagree : Bool)
    (s : {v // windingCoverSector d disagree v} → Bool) : ℝ :=
  (∑ e : E,
    if he : windingCoverSector d disagree (src e) ∧ windingCoverSector d disagree (dst e) then
      2 * K e * (if disagree then chainSpin (twist e) else 1) *
        chainSpin (s ⟨src e, he.1⟩) * chainSpin (s ⟨dst e, he.2⟩)
    else 0) +
  ∑ v : V,
    if hv : windingCoverSector d disagree v then
      if disagree then 0 else 2 * h v * chainSpin (s ⟨v, hv⟩)
    else 0

omit [DecidableEq V] in
theorem windingCoverEnergy_eq_sectors (src dst : E → V) (K : E → ℝ)
    (h : V → ℝ) (twist : E → Bool) (d s : V → Bool) :
    windingCoverEnergy src dst K h twist s (fun v => s v ^^ d v) =
      windingCoverSectorEnergy src dst K h twist d true (sectorRestrict d true s) +
      windingCoverSectorEnergy src dst K h twist d false (sectorRestrict d false s) := by
  unfold windingCoverEnergy windingCoverSectorEnergy
  rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    rw [windingCoverBond_disagreement]
    cases hdₐ : d (src e) <;> cases hdᵦ : d (dst e) <;>
      simp [windingCoverSector, hdₐ, hdᵦ]
  · apply Finset.sum_congr rfl
    intro v _
    rw [windingCoverSite_disagreement]
    cases hd : d v <;> simp [windingCoverSector, hd]

/-- The partition sum of one induced sector. -/
noncomputable def windingCoverSectorPartition (src dst : E → V) (K : E → ℝ) (h : V → ℝ)
    (twist : E → Bool) (d : V → Bool) (disagree : Bool) : ℝ :=
  ∑ s : {v // windingCoverSector d disagree v} → Bool,
    Real.exp (windingCoverSectorEnergy src dst K h twist d disagree s)

/-- After fixing the disagreement set, the two induced spin sums factor. -/
theorem windingCoverDisagreementWeight (src dst : E → V) (K : E → ℝ) (h : V → ℝ)
    (twist : E → Bool) (d : V → Bool) :
    (∑ s : V → Bool, Real.exp (windingCoverEnergy src dst K h twist s (fun v => s v ^^ d v))) =
      windingCoverSectorPartition src dst K h twist d true *
        windingCoverSectorPartition src dst K h twist d false := by
  unfold windingCoverSectorPartition
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  rw [← Fintype.sum_prod_type']
  let split : (V → Bool) ≃ ({v // windingCoverSector d true v} → Bool) ×
      ({v // windingCoverSector d false v} → Bool) :=
    Equiv.piEquivPiSubtypeProd (fun v => d v = true) (fun _ => Bool)
  refine Fintype.sum_equiv split _ _ ?_
  intro s
  rw [windingCoverEnergy_eq_sectors, Real.exp_add]
  rfl

/-- The partition function for the double cover, summed over both sheets. -/
noncomputable def windingCoverPartition (src dst : E → V) (K : E → ℝ)
    (h : V → ℝ) (twist : E → Bool) : ℝ :=
  ∑ p : (V → Bool) × (V → Bool), Real.exp (windingCoverEnergy src dst K h twist p.1 p.2)

/-- The double-cover partition function is the sum of the two-sector
products over all disagreement sets. The untwisted case is the joint
weight for two independent replicas. -/
theorem windingCoverPartition_eq_sum_disagreements (src dst : E → V) (K : E → ℝ)
    (h : V → ℝ) (twist : E → Bool) :
    windingCoverPartition src dst K h twist =
      ∑ d : V → Bool, windingCoverSectorPartition src dst K h twist d true *
        windingCoverSectorPartition src dst K h twist d false := by
  unfold windingCoverPartition
  simp_rw [← windingCoverDisagreementWeight]
  rw [← Fintype.sum_prod_type']
  apply Fintype.sum_equiv (windingCoverReplicaEquiv V)
  intro p
  have hrep : (fun v => p.1 v ^^ (p.1 v ^^ p.2 v)) = p.2 := by
    funext v
    cases p.1 v <;> cases p.2 v <;> rfl
  change Real.exp (windingCoverEnergy src dst K h twist p.1 p.2) =
    Real.exp (windingCoverEnergy src dst K h twist p.1 (fun v => p.1 v ^^ (p.1 v ^^ p.2 v)))
  rw [hrep]

/-- Energy of one replica of the indexed base graph. -/
def windingBaseEnergy (src dst : E → V) (K : E → ℝ) (h : V → ℝ) (s : V → Bool) : ℝ :=
  (∑ e : E, K e * chainSpin (s (src e)) * chainSpin (s (dst e))) +
    ∑ v : V, h v * chainSpin (s v)

/-- Partition function of the base graph. -/
noncomputable def windingBasePartition (src dst : E → V) (K : E → ℝ) (h : V → ℝ) : ℝ :=
  ∑ s : V → Bool, Real.exp (windingBaseEnergy src dst K h s)

omit [DecidableEq V] in
theorem windingCoverEnergy_untwisted (src dst : E → V) (K : E → ℝ) (h : V → ℝ)
    (s t : V → Bool) :
    windingCoverEnergy src dst K h (fun _ => false) s t =
      windingBaseEnergy src dst K h s + windingBaseEnergy src dst K h t := by
  unfold windingCoverEnergy windingBaseEnergy
  rw [add_add_add_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro e _
    simp only [windingCoverBond, Bool.false_eq_true, if_false]
    ring
  · apply Finset.sum_congr rfl
    intro v _
    exact mul_add _ _ _

/-- With no sheet exchanges, the two replicas are independent. -/
theorem windingCoverPartition_untwisted (src dst : E → V) (K : E → ℝ) (h : V → ℝ) :
    windingCoverPartition src dst K h (fun _ => false) =
      (windingBasePartition src dst K h)^2 := by
  unfold windingCoverPartition windingBasePartition
  rw [pow_two, Finset.sum_mul]
  simp_rw [Finset.mul_sum, ← Real.exp_add]
  rw [← Fintype.sum_prod_type']
  simp_rw [windingCoverEnergy_untwisted]

/-- The untwisted disagreement weights sum to the independent-replica
normalization. Each factor is on the induced sector specified by its index. -/
theorem windingCoverDisagreementWeights_sum_base_sq
    (src dst : E → V) (K : E → ℝ) (h : V → ℝ) :
    (∑ d : V → Bool,
      windingCoverSectorPartition src dst K h (fun _ => false) d true *
        windingCoverSectorPartition src dst K h (fun _ => false) d false) =
      (windingBasePartition src dst K h)^2 := by
  rw [← windingCoverPartition_eq_sum_disagreements, windingCoverPartition_untwisted]

end IsingInAField
