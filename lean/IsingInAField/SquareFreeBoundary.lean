import IsingInAField.PinnedLatticeBoltzmann
import IsingInAField.SquareBoxBondCount
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic

namespace IsingInAField

noncomputable def squareSpinExponent (U : Finset LatticeVertex)
    (E : Finset (LatticeVertex × LatticeVertex)) (S : Finset LatticeVertex) (K H : ℝ) : ℝ :=
  (∑ e ∈ E, K * spinAt S e.1 * spinAt S e.2) + ∑ v ∈ U, H * spinAt S v

/-- Actual free-boundary partition function, with only bonds internal to U. -/
noncomputable def freeBoundaryPartition (U : Finset LatticeVertex) (K H : ℝ) : ℝ :=
  ∑ S ∈ U.powerset, Real.exp (squareSpinExponent U (internalEdges (squareEdges U) U) S K H)

theorem freeBoundaryPartition_pos (U : Finset LatticeVertex) (K H : ℝ) :
    0 < freeBoundaryPartition U K H :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨∅, Finset.empty_mem_powerset _⟩

theorem abs_spinAt (S : Finset LatticeVertex) (v : LatticeVertex) :
    |(spinAt S v : ℝ)| = 1 := by
  by_cases h : v ∈ S <;> simp [spinAt, h]

theorem log_sum_exp_sub_le {α : Type*} (s : Finset α) (hs : s.Nonempty)
    (f g : α → ℝ) (c : ℝ) (h : ∀ a ∈ s, f a ≤ g a + c) :
    Real.log (∑ a ∈ s, Real.exp (f a)) - Real.log (∑ a ∈ s, Real.exp (g a)) ≤ c := by
  have hp (u : α → ℝ) : 0 < ∑ a ∈ s, Real.exp (u a) :=
    Finset.sum_pos (fun _ _ => Real.exp_pos _) hs
  have hle : (∑ a ∈ s, Real.exp (f a)) ≤ (∑ a ∈ s, Real.exp (g a)) * Real.exp c := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun a ha => by rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (h a ha)
  have hh := Real.log_le_log (hp f) hle
  rw [Real.log_mul (hp g).ne' (Real.exp_ne_zero _), Real.log_exp] at hh
  linarith

private theorem abs_exterior_exponent (U S : Finset LatticeVertex) (K : ℝ) (hK : 0 ≤ K) :
    |∑ e ∈ squareEdges U \ internalEdges (squareEdges U) U, K * spinAt S e.1 * spinAt S e.2| ≤
      K * (squareEdges U \ internalEdges (squareEdges U) U).card := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp [abs_mul, abs_spinAt, abs_of_nonneg hK, nsmul_eq_mul, mul_comm]

theorem abs_log_freeBoundaryPartition_sub_log_plusBoundaryPartition
    (U : Finset LatticeVertex) (K H : ℝ) (hK : 0 ≤ K) :
    |Real.log (freeBoundaryPartition U K H) - Real.log (plusBoundaryPartition U K H)| ≤
      K * (squareEdges U \ internalEdges (squareEdges U) U).card := by
  let f S := squareSpinExponent U (internalEdges (squareEdges U) U) S K H
  let g S := squareSpinExponent U (squareEdges U) S K H
  let c := K * ((squareEdges U \ internalEdges (squareEdges U) U).card : ℝ)
  have hdiff (S : Finset LatticeVertex) : |g S - f S| ≤ c := by
    have hsub : internalEdges (squareEdges U) U ⊆ squareEdges U := Finset.filter_subset _ _
    have he := Finset.sum_sdiff hsub (f := fun e => K * spinAt S e.1 * spinAt S e.2)
    have heq : g S - f S =
        ∑ e ∈ squareEdges U \ internalEdges (squareEdges U) U, K * spinAt S e.1 * spinAt S e.2 := by
      dsimp [g, f, squareSpinExponent]
      linarith only [he]
    rw [heq]
    exact abs_exterior_exponent U S K hK
  have hs : U.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset _⟩
  have hfg := log_sum_exp_sub_le U.powerset hs f g c (fun S _ => by
    have := (abs_le.mp (hdiff S)).1
    linarith)
  have hgf := log_sum_exp_sub_le U.powerset hs g f c (fun S _ => by
    have := (abs_le.mp (hdiff S)).2
    linarith)
  change |Real.log (∑ S ∈ U.powerset, Real.exp (f S)) -
    Real.log (∑ S ∈ U.powerset, Real.exp (g S))| ≤ c
  exact abs_le.mpr ⟨by linarith only [hgf], hfg⟩

theorem abs_log_freeBoundaryPartition_sub_field
    (U : Finset LatticeVertex) (K H H' : ℝ) :
    |Real.log (freeBoundaryPartition U K H) - Real.log (freeBoundaryPartition U K H')| ≤
      (U.card : ℝ) * |H - H'| := by
  let E := internalEdges (squareEdges U) U
  let c := (U.card : ℝ) * |H - H'|
  have hdiff (A B : ℝ) (S : Finset LatticeVertex) :
      |squareSpinExponent U E S K A - squareSpinExponent U E S K B| ≤ (U.card : ℝ) * |A - B| := by
    have he : squareSpinExponent U E S K A - squareSpinExponent U E S K B =
        ∑ v ∈ U, (A - B) * spinAt S v := by
      simp only [squareSpinExponent, add_sub_add_left_eq_sub, sub_mul, Finset.sum_sub_distrib]
    rw [he]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    simp [abs_mul, abs_spinAt, nsmul_eq_mul]
  have hs : U.powerset.Nonempty := ⟨∅, Finset.empty_mem_powerset _⟩
  have hp := log_sum_exp_sub_le U.powerset hs (fun S => squareSpinExponent U E S K H)
    (fun S => squareSpinExponent U E S K H') c (fun S _ => by
      have := (abs_le.mp (hdiff H H' S)).2
      dsimp [c]
      linarith)
  have hm := log_sum_exp_sub_le U.powerset hs (fun S => squareSpinExponent U E S K H')
    (fun S => squareSpinExponent U E S K H) c (fun S _ => by
      have := (abs_le.mp (hdiff H H' S)).1
      dsimp [c]
      linarith)
  exact abs_le.mpr ⟨by change -c ≤ _; unfold freeBoundaryPartition; linarith only [hm], hp⟩


private theorem spinAt_sdiff (U S : Finset LatticeVertex) {v : LatticeVertex} (hv : v ∈ U) :
    spinAt (U \ S) v = -spinAt S v := by
  by_cases hs : v ∈ S <;> simp [spinAt, Finset.mem_sdiff, hv, hs]

/-- Complementing every spin in the region reverses the external field. -/
theorem freeBoundaryPartition_neg_field (U : Finset LatticeVertex) (K H : ℝ) :
    freeBoundaryPartition U K (-H) = freeBoundaryPartition U K H := by
  unfold freeBoundaryPartition
  refine Finset.sum_bij (fun S _ => U \ S)
    (fun _ _ => Finset.mem_powerset.mpr Finset.sdiff_subset) ?_ ?_ ?_
  · intro S hS T hT h
    have he := congrArg (fun V => U \ V) h
    simpa only [Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS),
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)] using he
  · intro T hT
    exact ⟨U \ T, Finset.mem_powerset.mpr Finset.sdiff_subset,
      Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hT)⟩
  · intro S _
    unfold squareSpinExponent
    congr 2
    · apply Finset.sum_congr rfl
      intro e he
      have h := (Finset.mem_filter.mp he).2
      rw [spinAt_sdiff U S h.1, spinAt_sdiff U S h.2]
      ring
    · apply Finset.sum_congr rfl
      intro v hv
      rw [spinAt_sdiff U S hv]
      ring

/-- The unnormalized log partition functions on a side-L square differ by at
most 4 K L. -/
theorem abs_log_freeBoundaryPartition_sub_log_plus_squareBox
    (K H : ℝ) (hK : 0 ≤ K) (L : ℕ) (hL : 0 < L) :
    |Real.log (freeBoundaryPartition (squareBox L) K H) -
      Real.log (plusBoundaryPartition (squareBox L) K H)| ≤ 4 * K * L := by
  have h := abs_log_freeBoundaryPartition_sub_log_plusBoundaryPartition (squareBox L) K H hK
  have hb : internalEdges (squareEdges (squareBox L)) (squareBox L) ⊆ squareEdges (squareBox L) :=
    Finset.filter_subset _ _
  rw [Finset.card_sdiff hb, squareBox_exteriorEdges_card _
    (by exact_mod_cast hL), Int.toNat_natCast, Nat.cast_mul, Nat.cast_ofNat] at h
  calc
    _ ≤ _ := h
    _ = _ := by ring

/-- Free-boundary finite-box log partition function normalized by area. -/
noncomputable def squareFreeRealPressure (K H : ℝ) (L : ℕ) : ℝ :=
  Real.log (freeBoundaryPartition (squareBox L) K H) / (L : ℝ) ^ 2

open Filter Topology in
theorem tendsto_squareFreeRealPressure_sub_plus (K H : ℝ) (hK : 0 ≤ K) :
    Tendsto (fun L : ℕ => squareFreeRealPressure K H L -
      Real.log (plusBoundaryPartition (squareBox L) K H) / (L : ℝ) ^ 2) atTop (𝓝 0) := by
  apply tendsto_iff_dist_tendsto_zero.2
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_
    (tendsto_const_div_atTop_nhds_zero_nat (4 * K))
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with L hL
  rw [Real.dist_eq, sub_zero, squareFreeRealPressure, ← sub_div, abs_div,
    abs_of_nonneg (by positivity : 0 ≤ (L : ℝ) ^ 2)]
  refine (div_le_div_of_nonneg_right
    (abs_log_freeBoundaryPartition_sub_log_plus_squareBox K H hK L hL) (by positivity)).trans_eq ?_
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  field_simp
  ring

end IsingInAField
