import IsingInAField.SquareFreePressureLimit

namespace IsingInAField

private def horizontalWrap (L y : ℤ) : LatticeVertex × LatticeVertex :=
  ((L - 1, y), (0, y))

private def verticalWrap (L x : ℤ) : LatticeVertex × LatticeVertex :=
  ((x, L - 1), (x, 0))

/-- Bonds closing each row and column into a periodic cycle. -/
def squareBoxWrapEdges (L : ℤ) : Finset (LatticeVertex × LatticeVertex) :=
  (Finset.Icc 0 (L - 1)).image (horizontalWrap L) ∪
    (Finset.Icc 0 (L - 1)).image (verticalWrap L)

/-- All ordinary internal bonds, together with the periodic wrap bonds. -/
def squarePeriodicEdges (L : ℤ) : Finset (LatticeVertex × LatticeVertex) :=
  internalEdges (squareEdges (squareBox L)) (squareBox L) ∪ squareBoxWrapEdges L

theorem squareBoxWrapEdges_endpoints {L : ℤ} (hL : 2 ≤ L)
    {e : LatticeVertex × LatticeVertex} (he : e ∈ squareBoxWrapEdges L) :
    e.1 ∈ squareBox L ∧ e.2 ∈ squareBox L := by
  simp only [squareBoxWrapEdges, Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at he
  obtain ⟨y, hy, rfl⟩ | ⟨x, hx, rfl⟩ := he
  · simp only [horizontalWrap, mem_squareBox_iff]
    omega
  · simp only [verticalWrap, mem_squareBox_iff]
    omega

private theorem squareEdges_coord_mono {U : Finset LatticeVertex}
    {e : LatticeVertex × LatticeVertex} (he : e ∈ squareEdges U) :
    e.1.1 ≤ e.2.1 ∧ e.1.2 ≤ e.2.2 := by
  simp only [squareEdges, Finset.mem_union, Finset.mem_image] at he
  obtain ⟨v, _, rfl⟩ | ⟨v, _, rfl⟩ := he
  · simp [rightEdge]
  · simp [upEdge]

theorem squareBoxWrapEdges_disjoint_squareEdges (L : ℤ) (hL : 2 ≤ L) :
    Disjoint (squareBoxWrapEdges L) (squareEdges (squareBox L)) := by
  rw [Finset.disjoint_left]
  intro e he hsq
  have hm := squareEdges_coord_mono hsq
  simp only [squareBoxWrapEdges, Finset.mem_union, Finset.mem_image] at he
  obtain ⟨y, _, rfl⟩ | ⟨x, _, rfl⟩ := he
  · simp only [horizontalWrap] at hm
    omega
  · simp only [verticalWrap] at hm
    omega

theorem squareBoxWrapEdges_card (L : ℤ) (hL : 2 ≤ L) :
    (squareBoxWrapEdges L).card = 2 * L.toNat := by
  have hd : Disjoint ((Finset.Icc 0 (L - 1)).image (horizontalWrap L))
      ((Finset.Icc 0 (L - 1)).image (verticalWrap L)) := by
    rw [Finset.disjoint_left]
    intro e hx hy
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨x, _, hxy⟩ := Finset.mem_image.mp hy
    have h₁ := congrArg (fun e : LatticeVertex × LatticeVertex => e.1.1) hxy
    have h₂ := congrArg (fun e : LatticeVertex × LatticeVertex => e.2.1) hxy
    simp only [horizontalWrap, verticalWrap] at h₁ h₂
    omega
  rw [squareBoxWrapEdges, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ (fun _ _ h => congrArg (fun e => e.1.2) h),
    Finset.card_image_of_injective _ (fun _ _ h => congrArg (fun e => e.1.1) h), Int.card_Icc,
    show L - 1 + 1 - 0 = L by omega, two_mul]

theorem squarePeriodicEdges_endpoints {L : ℤ} (hL : 2 ≤ L)
    {e : LatticeVertex × LatticeVertex} (he : e ∈ squarePeriodicEdges L) :
    e.1 ∈ squareBox L ∧ e.2 ∈ squareBox L := by
  rcases Finset.mem_union.mp he with hi | hw
  · exact (Finset.mem_filter.mp hi).2
  · exact squareBoxWrapEdges_endpoints hL hw

theorem squarePeriodicEdges_card (L : ℤ) (hL : 2 ≤ L) :
    (squarePeriodicEdges L).card = 2 * L.toNat ^ 2 := by
  have hi : internalEdges (squareEdges (squareBox L)) (squareBox L) ⊆ squareEdges (squareBox L) :=
    Finset.filter_subset _ _
  rw [squarePeriodicEdges, Finset.card_union_of_disjoint
    ((squareBoxWrapEdges_disjoint_squareEdges L hL).symm.mono_left hi),
    squareBox_internalEdges_card L (by omega), squareBoxWrapEdges_card L hL]
  have hp : 0 < L.toNat := by omega
  have he : L.toNat - 1 + 1 = L.toNat := by omega
  calc
    _ = 2 * L.toNat * (L.toNat - 1 + 1) := by rw [Nat.mul_add, mul_one]
    _ = _ := by rw [he, pow_two, mul_assoc]


/-- The periodic partition function retains all wrap and internal bonds. -/
noncomputable def periodicBoundaryPartition (L : ℤ) (K H : ℝ) : ℝ :=
  ∑ S ∈ (squareBox L).powerset,
    Real.exp (squareSpinExponent (squareBox L) (squarePeriodicEdges L) S K H)

theorem periodicBoundaryPartition_pos (L : ℤ) (K H : ℝ) :
    0 < periodicBoundaryPartition L K H :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨∅, Finset.empty_mem_powerset _⟩

theorem abs_log_periodicBoundaryPartition_sub_log_free
    (L : ℤ) (hL : 2 ≤ L) (K H : ℝ) (hK : 0 ≤ K) :
    |Real.log (periodicBoundaryPartition L K H) -
      Real.log (freeBoundaryPartition (squareBox L) K H)| ≤ 2 * K * L.toNat := by
  let U := squareBox L
  let E := internalEdges (squareEdges U) U
  let f S := squareSpinExponent U (squarePeriodicEdges L) S K H
  let g S := squareSpinExponent U E S K H
  let c := 2 * K * (L.toNat : ℝ)
  have hd : Disjoint E (squareBoxWrapEdges L) :=
    (squareBoxWrapEdges_disjoint_squareEdges L hL).symm.mono_left (Finset.filter_subset _ _)
  have hdiff (S : Finset LatticeVertex) : |f S - g S| ≤ c := by
    have he : f S - g S =
        ∑ e ∈ squareBoxWrapEdges L, K * spinAt S e.1 * spinAt S e.2 := by
      dsimp [f, g, squareSpinExponent, squarePeriodicEdges, E, U]
      rw [Finset.sum_union hd]
      ring
    rw [he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp [abs_mul, abs_spinAt, abs_of_nonneg hK, nsmul_eq_mul, squareBoxWrapEdges_card L hL, c]
    ring_nf
    exact le_rfl
  have hs : U.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset _⟩
  have hfg := log_sum_exp_sub_le U.powerset hs f g c (fun S _ => by
    have := (abs_le.mp (hdiff S)).2
    linarith)
  have hgf := log_sum_exp_sub_le U.powerset hs g f c (fun S _ => by
    have := (abs_le.mp (hdiff S)).1
    linarith)
  change |Real.log (∑ S ∈ U.powerset, Real.exp (f S)) -
    Real.log (∑ S ∈ U.powerset, Real.exp (g S))| ≤ c
  exact abs_le.mpr ⟨by linarith only [hgf], hfg⟩

/-- Area-normalized real log partition function of the periodic square. -/
noncomputable def squarePeriodicRealPressure (K H : ℝ) (L : ℕ) : ℝ :=
  Real.log (periodicBoundaryPartition L K H) / (L : ℝ) ^ 2

open Filter Topology in
theorem tendsto_squarePeriodicRealPressure_sub_free (K H : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun L : ℕ => squarePeriodicRealPressure K H L -
      squareFreeRealPressure K H L) atTop (𝓝 0) := by
  apply tendsto_iff_dist_tendsto_zero.2
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (2 * K))
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with L hL
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast (show L ≠ 0 by omega)
  rw [Real.dist_eq, sub_zero, squarePeriodicRealPressure, squareFreeRealPressure, ← sub_div,
    abs_div, abs_of_nonneg (by positivity : 0 ≤ (L : ℝ) ^ 2)]
  have h := abs_log_periodicBoundaryPartition_sub_log_free (L : ℤ) (by exact_mod_cast hL) K H hK
  rw [Int.toNat_natCast] at h
  refine (div_le_div_of_nonneg_right h (by positivity)).trans_eq ?_
  field_simp
  ring

open Filter Topology in
/-- At every real field the periodic and free sequences have a common limit. -/
theorem exists_tendsto_squarePeriodicRealPressure_eq_free (K H : ℝ) (hK : 0 ≤ K) :
    ∃ p : ℝ, Tendsto (squareFreeRealPressure K H) atTop (𝓝 p) ∧
      Tendsto (squarePeriodicRealPressure K H) atTop (𝓝 p) := by
  obtain ⟨p, hp⟩ := exists_tendsto_squareFreeRealPressure K H hK
  exact ⟨p, hp, by
    simpa only [sub_add_cancel, zero_add] using
      (tendsto_squarePeriodicRealPressure_sub_free K H hK).add hp⟩
end IsingInAField
