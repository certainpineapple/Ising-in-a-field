import IsingInAField.WindingDoubleCoverFactorization
import Mathlib.Tactic.Positivity

namespace IsingInAField

/-- A real sign character of the finite spin group with pointwise xor. -/
structure WindingSpinCharacter (V : Type*) where
  eval : (V → Bool) → ℝ
  sign : ∀ s, eval s = 1 ∨ eval s = -1
  map_xor : ∀ s t, eval (fun v => s v ^^ t v) = eval s * eval t

namespace WindingSpinCharacter

variable {V I : Type*}

def one : WindingSpinCharacter V where
  eval _ := 1
  sign _ := Or.inl rfl
  map_xor _ _ := by norm_num

def spin (v : V) : WindingSpinCharacter V where
  eval s := chainSpin (s v)
  sign s := by cases s v <;> simp [chainSpin]
  map_xor s t := by
    change chainSpin (s v ^^ t v) = _
    cases s v <;> cases t v <;> norm_num [chainSpin, Bool.xor]

def mul (a b : WindingSpinCharacter V) : WindingSpinCharacter V where
  eval s := a.eval s * b.eval s
  sign s := by rcases a.sign s with ha | ha <;> rcases b.sign s with hb | hb <;> simp [ha, hb]
  map_xor s t := by rw [a.map_xor, b.map_xor]; ring

def prod (a : I → WindingSpinCharacter V) (F : Finset I) : WindingSpinCharacter V where
  eval s := ∏ i ∈ F, (a i).eval s
  sign s := by
    classical
    induction F using Finset.induction_on with
    | empty => simp
    | @insert i F hi hF =>
      rw [Finset.prod_insert hi]
      rcases (a i).sign s with ha | ha <;> rcases hF with hF | hF <;> simp [ha, hF]
  map_xor s t := by simp_rw [(a _).map_xor, Finset.prod_mul_distrib]

theorem sum_nonneg [Fintype V] [DecidableEq V] (a : WindingSpinCharacter V) :
    0 ≤ ∑ s : V → Bool, a.eval s := by
  classical
  by_cases h : ∀ s, a.eval s = 1
  · simp [h]
  · push_neg at h
    obtain ⟨t, ht⟩ := h
    let flip : Equiv.Perm (V → Bool) :=
      (show Function.Involutive (fun (s : V → Bool) i => t i ^^ s i) from by
        intro s
        funext i
        change (t i ^^ (t i ^^ s i)) = s i
        cases t i <;> cases s i <;> rfl).toPerm
    have hflip (s : V → Bool) : a.eval (flip s) = a.eval t * a.eval s := a.map_xor t s
    have he := Equiv.sum_comp flip a.eval
    simp only [hflip, ← Finset.mul_sum] at he
    have hz : (a.eval t - 1) * (∑ s, a.eval s) = 0 := by
      rw [sub_mul, one_mul, sub_eq_zero]
      exact he
    rw [(mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr ht)]

end WindingSpinCharacter

open WindingSpinCharacter

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

/-- A finite ferromagnetic Hamiltonian can be indexed by its spin characters. -/
def windingCharacterEnergy (a : I → WindingSpinCharacter V) (J : I → ℝ) (s : V → Bool) : ℝ :=
  ∑ i, J i * (a i).eval s

/-- Unnormalized moment of a spin character. -/
noncomputable def windingCharacterMoment (a : I → WindingSpinCharacter V) (J : I → ℝ)
    (b : WindingSpinCharacter V) : ℝ :=
  ∑ s, Real.exp (windingCharacterEnergy a J s) * b.eval s

omit [Fintype V] [DecidableEq V] in
private theorem winding_exp_character_mul (J : ℝ) (a : WindingSpinCharacter V) (s : V → Bool) :
    Real.exp (J * a.eval s) = Real.sinh J * a.eval s + Real.cosh J := by
  rcases a.sign s with hs | hs
  · simp only [hs, mul_one, add_comm (Real.sinh J), Real.cosh_add_sinh]
  · simpa [hs, sub_eq_add_neg, add_comm] using (Real.cosh_sub_sinh J).symm

noncomputable def windingCharacterExpansionCoeff (J : I → ℝ) (F : Finset I) : ℝ :=
  (∏ i ∈ F, Real.sinh (J i)) * ∏ i ∈ Finset.univ \ F, Real.cosh (J i)

theorem windingCharacterExpansionCoeff_nonneg (J : I → ℝ) (hJ : ∀ i, 0 ≤ J i)
    (F : Finset I) : 0 ≤ windingCharacterExpansionCoeff J F :=
  mul_nonneg (Finset.prod_nonneg fun i _ => Real.sinh_nonneg_iff.mpr (hJ i))
    (Finset.prod_nonneg fun i _ => (Real.cosh_pos (J i)).le)

omit [Fintype V] [DecidableEq V] in
theorem windingCharacterBoltzmann_expansion (a : I → WindingSpinCharacter V)
    (J : I → ℝ) (s : V → Bool) :
    Real.exp (windingCharacterEnergy a J s) =
      ∑ F ∈ (Finset.univ : Finset I).powerset,
        windingCharacterExpansionCoeff J F * (WindingSpinCharacter.prod a F).eval s := by
  unfold windingCharacterEnergy
  simp_rw [Real.exp_sum, winding_exp_character_mul, Finset.prod_add, Finset.prod_mul_distrib]
  apply Finset.sum_congr rfl
  intro F _
  unfold windingCharacterExpansionCoeff WindingSpinCharacter.prod
  ring

/-- The first Griffiths inequality for nonnegative finite character
couplings. Pair interactions and one-site fields are character instances. -/
theorem windingCharacterMoment_nonneg (a : I → WindingSpinCharacter V) (J : I → ℝ)
    (hJ : ∀ i, 0 ≤ J i) (b : WindingSpinCharacter V) :
    0 ≤ windingCharacterMoment a J b := by
  unfold windingCharacterMoment
  simp_rw [windingCharacterBoltzmann_expansion, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_nonneg
  intro F _
  simp_rw [mul_assoc, ← Finset.mul_sum]
  exact mul_nonneg (windingCharacterExpansionCoeff_nonneg J hJ F)
    (WindingSpinCharacter.sum_nonneg ((WindingSpinCharacter.prod a F).mul b))

omit [Fintype V] [DecidableEq V] [DecidableEq I] in
private theorem windingCharacterEnergy_replica (a : I → WindingSpinCharacter V)
    (J : I → ℝ) (d s : V → Bool) :
    windingCharacterEnergy a J s + windingCharacterEnergy a J (fun v => s v ^^ d v) =
      windingCharacterEnergy a (fun i => J i * (1 + (a i).eval d)) s := by
  unfold windingCharacterEnergy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [(a i).map_xor]
  ring

private theorem windingCharacterReplicaDifference_nonneg (a : I → WindingSpinCharacter V)
    (J : I → ℝ) (hJ : ∀ i, 0 ≤ J i) (b c : WindingSpinCharacter V) (d : V → Bool) :
    0 ≤ ∑ s : V → Bool,
      Real.exp (windingCharacterEnergy a J s +
        windingCharacterEnergy a J (fun v => s v ^^ d v)) *
      (b.eval s - b.eval (fun v => s v ^^ d v)) *
      (c.eval s - c.eval (fun v => s v ^^ d v)) := by
  let Jd (i : I) := J i * (1 + (a i).eval d)
  have hJd (i : I) : 0 ≤ Jd i := by
    apply mul_nonneg (hJ i)
    rcases (a i).sign d with hd | hd <;> norm_num [hd]
  have hb : 0 ≤ 1 - b.eval d := by
    rcases b.sign d with hd | hd <;> norm_num [hd]
  have hc : 0 ≤ 1 - c.eval d := by
    rcases c.sign d with hd | hd <;> norm_num [hd]
  have hpoint (s : V → Bool) :
      Real.exp (windingCharacterEnergy a J s +
        windingCharacterEnergy a J (fun v => s v ^^ d v)) *
      (b.eval s - b.eval (fun v => s v ^^ d v)) *
      (c.eval s - c.eval (fun v => s v ^^ d v)) =
        ((1 - b.eval d) * (1 - c.eval d)) *
          (Real.exp (windingCharacterEnergy a Jd s) * (b.mul c).eval s) := by
    rw [windingCharacterEnergy_replica, b.map_xor, c.map_xor]
    change _ = _ * (Real.exp (windingCharacterEnergy a Jd s) * (b.eval s * c.eval s))
    ring
  simp only [hpoint, ← Finset.mul_sum]
  exact mul_nonneg (mul_nonneg hb hc) (windingCharacterMoment_nonneg a Jd hJd (b.mul c))

/-- The second Griffiths inequality. The covariance numerator is half the
two-replica sum of differences of both characters. -/
theorem windingCharacterMoment_gks (a : I → WindingSpinCharacter V) (J : I → ℝ)
    (hJ : ∀ i, 0 ≤ J i) (b c : WindingSpinCharacter V) :
    windingCharacterMoment a J b * windingCharacterMoment a J c ≤
      windingCharacterMoment a J WindingSpinCharacter.one * windingCharacterMoment a J (b.mul c) := by
  let W (s : V → Bool) := Real.exp (windingCharacterEnergy a J s)
  let term (s t : V → Bool) :=
    Real.exp (windingCharacterEnergy a J s + windingCharacterEnergy a J t) *
      (b.eval s - b.eval t) * (c.eval s - c.eval t)
  have h0 : 0 ≤ ∑ d : V → Bool, ∑ s : V → Bool, term s (fun v => s v ^^ d v) :=
    Finset.sum_nonneg fun d _ => windingCharacterReplicaDifference_nonneg a J hJ b c d
  rw [← Fintype.sum_prod_type'] at h0
  have heq : (∑ p : (V → Bool) × (V → Bool), term p.1 p.2) =
        ∑ p : (V → Bool) × (V → Bool), term p.2 (fun v => p.2 v ^^ p.1 v) := by
    refine Fintype.sum_equiv (windingCoverReplicaEquiv V) _ _ ?_
    intro p
    have hx : (fun v => p.1 v ^^ (p.1 v ^^ p.2 v)) = p.2 := by
      funext v
      cases p.1 v <;> cases p.2 v <;> rfl
    change term p.1 p.2 = term p.1 (fun v => p.1 v ^^ (p.1 v ^^ p.2 v))
    rw [hx]
  rw [← heq, Fintype.sum_prod_type'] at h0
  have hexpand (s t : V → Bool) : term s t =
      (W s * (b.eval s * c.eval s)) * W t -
        (W s * b.eval s) * (W t * c.eval t) -
        (W s * c.eval s) * (W t * b.eval t) +
        W s * (W t * (b.eval t * c.eval t)) := by
    unfold term W
    rw [Real.exp_add]
    ring
  simp only [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul] at h0
  unfold windingCharacterMoment WindingSpinCharacter.one WindingSpinCharacter.mul
  simp only [mul_one]
  change (∑ s, W s * b.eval s) * (∑ s, W s * c.eval s) ≤
    (∑ s, W s) * ∑ s, W s * (b.eval s * c.eval s)
  nlinarith only [h0]

/-- Expanding a nonnegative increment expresses the new moment as a
linear combination of moments of product characters. -/
theorem windingCharacterMoment_add (a : I → WindingSpinCharacter V) (J U : I → ℝ)
    (b : WindingSpinCharacter V) :
    windingCharacterMoment a (fun i => J i + U i) b =
      ∑ F ∈ (Finset.univ : Finset I).powerset,
        windingCharacterExpansionCoeff U F *
          windingCharacterMoment a J ((WindingSpinCharacter.prod a F).mul b) := by
  have hadd (s : V → Bool) : windingCharacterEnergy a (fun i => J i + U i) s =
      windingCharacterEnergy a J s + windingCharacterEnergy a U s := by
    simp only [windingCharacterEnergy, add_mul, Finset.sum_add_distrib]
  unfold windingCharacterMoment
  simp_rw [hadd, Real.exp_add, windingCharacterBoltzmann_expansion a U,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro F _
  apply Finset.sum_congr rfl
  intro s _
  unfold WindingSpinCharacter.mul
  ring

/-- The partition function of the finite character Hamiltonian. -/
noncomputable def windingCharacterPartition (a : I → WindingSpinCharacter V) (J : I → ℝ) : ℝ :=
  windingCharacterMoment a J WindingSpinCharacter.one

omit [DecidableEq I] in
private theorem windingCharacterMoment_mul_one (a : I → WindingSpinCharacter V) (J : I → ℝ)
    (b : WindingSpinCharacter V) :
    windingCharacterMoment a J (b.mul WindingSpinCharacter.one) = windingCharacterMoment a J b := by
  simp [windingCharacterMoment, WindingSpinCharacter.mul, WindingSpinCharacter.one]

omit [DecidableEq I] in
theorem windingCharacterPartition_pos (a : I → WindingSpinCharacter V) (J : I → ℝ) :
    0 < windingCharacterPartition a J := by
  unfold windingCharacterPartition windingCharacterMoment WindingSpinCharacter.one
  simp only [mul_one]
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => false, Finset.mem_univ _⟩

/-- GKS gives the finite multiplicative cross inequality for two
nonnegative coupling increments above the same ferromagnetic base. -/
theorem windingCharacterPartition_cross (a : I → WindingSpinCharacter V) (J U T : I → ℝ)
    (hJ : ∀ i, 0 ≤ J i) (hU : ∀ i, 0 ≤ U i) (hT : ∀ i, 0 ≤ T i) :
    windingCharacterPartition a (fun i => J i + U i) *
        windingCharacterPartition a (fun i => J i + T i) ≤
      windingCharacterPartition a J * windingCharacterPartition a (fun i => J i + U i + T i) := by
  let Z := windingCharacterPartition a J
  let A (F : Finset I) := WindingSpinCharacter.prod a F
  let C := windingCharacterExpansionCoeff U
  let D := windingCharacterExpansionCoeff T
  have hU' : windingCharacterPartition a (fun i => J i + U i) =
      ∑ F ∈ (Finset.univ : Finset I).powerset, C F * windingCharacterMoment a J (A F) := by
    unfold windingCharacterPartition
    rw [windingCharacterMoment_add]
    simp only [windingCharacterMoment_mul_one, C, A]
  have hT' : windingCharacterPartition a (fun i => J i + T i) =
      ∑ F ∈ (Finset.univ : Finset I).powerset, D F * windingCharacterMoment a J (A F) := by
    unfold windingCharacterPartition
    rw [windingCharacterMoment_add]
    simp only [windingCharacterMoment_mul_one, D, A]
  have hUT : windingCharacterPartition a (fun i => J i + U i + T i) =
      ∑ F ∈ (Finset.univ : Finset I).powerset, ∑ G ∈ (Finset.univ : Finset I).powerset,
        D F * C G * windingCharacterMoment a J ((A G).mul (A F)) := by
    unfold windingCharacterPartition
    rw [windingCharacterMoment_add a (fun i => J i + U i) T]
    simp only [windingCharacterMoment_mul_one]
    simp_rw [windingCharacterMoment_add a J U, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro F _
    apply Finset.sum_congr rfl
    intro G _
    dsimp only [A, C, D]
    ring
  rw [hU', hT', hUT]
  rw [mul_comm (∑ F ∈ (Finset.univ : Finset I).powerset, C F * windingCharacterMoment a J (A F)),
    Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro F _
  apply Finset.sum_le_sum
  intro G _
  have hgks := windingCharacterMoment_gks a J hJ (A G) (A F)
  have hcoeff : 0 ≤ D F * C G :=
    mul_nonneg (windingCharacterExpansionCoeff_nonneg T hT F)
      (windingCharacterExpansionCoeff_nonneg U hU G)
  have hb := mul_le_mul_of_nonneg_left hgks hcoeff
  simpa only [Z, mul_assoc, mul_comm, mul_left_comm] using hb

/-- Increasing the nonnegative couplings increases the partition function. -/
theorem windingCharacterPartition_mono (a : I → WindingSpinCharacter V) {J U : I → ℝ}
    (hJ : ∀ i, 0 ≤ J i) (hle : J ≤ U) :
    windingCharacterPartition a J ≤ windingCharacterPartition a U := by
  let D (i : I) := U i - J i
  have hD (i : I) : 0 ≤ D i := sub_nonneg.mpr (hle i)
  have hUD : U = fun i => J i + D i := by
    funext i
    simp [D]
  rw [hUD]
  unfold windingCharacterPartition
  rw [windingCharacterMoment_add]
  simp only [windingCharacterMoment_mul_one]
  calc
    _ ≤ windingCharacterExpansionCoeff D ∅ * windingCharacterMoment a J WindingSpinCharacter.one := by
      apply le_mul_of_one_le_left (windingCharacterPartition_pos a J).le
      unfold windingCharacterExpansionCoeff
      simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty]
      calc
        1 = ∏ _ : I, (1 : ℝ) := by simp
        _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) (fun i _ => Real.one_le_cosh (D i))
    _ ≤ _ := by
      have hempty : (WindingSpinCharacter.prod a (∅ : Finset I)).eval =
          (WindingSpinCharacter.one : WindingSpinCharacter V).eval := by
        funext s
        simp [WindingSpinCharacter.prod, WindingSpinCharacter.one]
      have hterm : windingCharacterMoment a J (WindingSpinCharacter.prod a (∅ : Finset I)) =
          windingCharacterMoment a J WindingSpinCharacter.one := by
        unfold windingCharacterMoment
        rw [hempty]
      rw [← hterm]
      exact Finset.single_le_sum
        (fun F _ => mul_nonneg (windingCharacterExpansionCoeff_nonneg D hD F)
          (windingCharacterMoment_nonneg a J hJ _))
        (Finset.empty_mem_powerset _)

end IsingInAField
