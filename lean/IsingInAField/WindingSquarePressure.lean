import IsingInAField.WindingAxialSeamPressure
import IsingInAField.SquarePeriodicBoundary

open Filter Topology

namespace IsingInAField

private def windingSquareSiteToLattice {n : ℕ} (v : WindingTorusSite n n) : LatticeVertex :=
  (v.1.val, v.2.val)

private def windingSquareBoxEquiv (n : ℕ) : WindingTorusSite n n ≃ ↥(squareBox n) where
  toFun v := ⟨windingSquareSiteToLattice v, (mem_squareBox_iff _ _).mpr (by
    change (0 ≤ (v.1.val : ℤ) ∧ (v.1.val : ℤ) < n) ∧
      (0 ≤ (v.2.val : ℤ) ∧ (v.2.val : ℤ) < n)
    exact ⟨⟨by positivity, by exact_mod_cast v.1.isLt⟩,
      ⟨by positivity, by exact_mod_cast v.2.isLt⟩⟩)⟩
  invFun v := by
    have hv := (mem_squareBox_iff _ _).mp v.prop
    exact (⟨v.val.1.toNat, by omega⟩, ⟨v.val.2.toNat, by omega⟩)
  left_inv := by intro v; rfl
  right_inv := by
    intro v
    have hv := (mem_squareBox_iff _ _).mp v.prop
    apply Subtype.ext
    change ((v.val.1.toNat : ℤ), (v.val.2.toNat : ℤ)) = v.val
    rw [Int.toNat_of_nonneg hv.1.1, Int.toNat_of_nonneg hv.2.1]

private def windingSquareEdgeToLattice {n : ℕ} (e : WindingTorusEdge n n) :
    LatticeVertex × LatticeVertex :=
  (windingSquareSiteToLattice e.1, windingSquareSiteToLattice (windingTorusDestination 0 e))

private theorem windingSquareEdgeToLattice_forms {n : ℕ} (x y : Fin n) :
    windingSquareEdgeToLattice ((x,y),false) =
      (((x.val : ℤ),(y.val : ℤ)), (if x.val+1=n then 0 else (x.val : ℤ)+1, (y.val : ℤ))) ∧
    windingSquareEdgeToLattice ((x,y),true) =
      (((x.val : ℤ),(y.val : ℤ)), ((x.val : ℤ), if y.val+1=n then 0 else (y.val : ℤ)+1)) := by
  constructor
  · change (((x.val : ℤ),(y.val : ℤ)), ((((x.val+1)%n : ℕ) : ℤ),
      (((if decide (x.val+1=n) then
        (⟨(y.val+0)%n, Nat.mod_lt _ (Nat.zero_lt_of_lt y.isLt)⟩ : Fin n)
        else y).val : ℕ) : ℤ))) = _
    by_cases hx : x.val+1=n
    · simp [hx, Nat.mod_eq_of_lt y.isLt]
    · have hlt : x.val+1<n := by have := x.isLt; omega
      simp [hx, Nat.mod_eq_of_lt hlt]
  · by_cases hy : y.val+1=n
    · change (((x.val : ℤ),(y.val : ℤ)), ((x.val : ℤ), (((y.val+1)%n : ℕ) : ℤ))) = _
      simp [hy]
    · have hlt : y.val+1<n := by have := y.isLt; omega
      change (((x.val : ℤ),(y.val : ℤ)), ((x.val : ℤ), (((y.val+1)%n : ℕ) : ℤ))) = _
      simp [hy, Nat.mod_eq_of_lt hlt]

private theorem windingSquareEdgeToLattice_mem {n : ℕ} (e : WindingTorusEdge n n) :
    windingSquareEdgeToLattice e ∈ squarePeriodicEdges n := by
  rcases e with ⟨⟨x,y⟩,d⟩
  have hsrc := (windingSquareBoxEquiv n (x,y)).prop
  have hx := x.isLt
  have hy := y.isLt
  cases d
  · rw [(windingSquareEdgeToLattice_forms x y).1]
    by_cases hseam : x.val+1=n
    · refine Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image.mpr ?_))
      refine ⟨y.val, Finset.mem_Icc.mpr ⟨by positivity, by omega⟩, ?_⟩
      rw [if_pos hseam]
      change ((((n : ℤ)-1), (y.val : ℤ)), (0,(y.val : ℤ))) =
        (((x.val : ℤ), (y.val : ℤ)), (0,(y.val : ℤ)))
      have he : (n : ℤ)-1 = x.val := by omega
      rw [he]
    · rw [if_neg hseam]
      refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨?_, hsrc, ?_⟩)
      · exact squareEdges_outgoing_right _ hsrc
      · have hdst := (windingSquareBoxEquiv n (windingTorusDestination 0 ((x,y),false))).prop
        change (windingSquareEdgeToLattice ((x,y),false)).2 ∈ squareBox n at hdst
        simpa only [(windingSquareEdgeToLattice_forms x y).1, if_neg hseam] using hdst
  · rw [(windingSquareEdgeToLattice_forms x y).2]
    by_cases hseam : y.val+1=n
    · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image.mpr ?_))
      refine ⟨x.val, Finset.mem_Icc.mpr ⟨by positivity, by omega⟩, ?_⟩
      rw [if_pos hseam]
      change (((x.val : ℤ), (n : ℤ)-1), ((x.val : ℤ),0)) =
        (((x.val : ℤ), (y.val : ℤ)), ((x.val : ℤ),0))
      have he : (n : ℤ)-1 = y.val := by omega
      rw [he]
    · rw [if_neg hseam]
      refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨?_, hsrc, ?_⟩)
      · exact squareEdges_outgoing_up _ hsrc
      · have hdst := (windingSquareBoxEquiv n (windingTorusDestination 0 ((x,y),true))).prop
        change (windingSquareEdgeToLattice ((x,y),true)).2 ∈ squareBox n at hdst
        simpa only [(windingSquareEdgeToLattice_forms x y).2, if_neg hseam] using hdst

private noncomputable def windingSquareEdgeEquiv (n : ℕ) (hn : 2 ≤ n) :
    WindingTorusEdge n n ≃ ↥(squarePeriodicEdges n) := by
  classical
  let f := fun e => (⟨windingSquareEdgeToLattice e, windingSquareEdgeToLattice_mem e⟩ :
    ↥(squarePeriodicEdges n))
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨?_, ?_⟩)
  · rintro ⟨v,d⟩ ⟨v',d'⟩ h
    have hv : v = v' := (windingSquareBoxEquiv n).injective
      (Subtype.ext (congrArg (fun e => e.val.1) h))
    subst v'
    rcases v with ⟨x,y⟩
    have hxx := x.isLt
    have hyy := y.isLt
    have he := congrArg Subtype.val h
    change windingSquareEdgeToLattice ((x,y),d) = windingSquareEdgeToLattice ((x,y),d') at he
    cases d <;> cases d'
    · rfl
    · rw [(windingSquareEdgeToLattice_forms x y).1,
        (windingSquareEdgeToLattice_forms x y).2] at he
      have hx := congrArg (fun e : LatticeVertex × LatticeVertex => e.2.1) he
      change (if x.val+1=n then 0 else (x.val : ℤ)+1) = (x.val : ℤ) at hx
      exfalso
      split at hx <;> omega
    · rw [(windingSquareEdgeToLattice_forms x y).2,
        (windingSquareEdgeToLattice_forms x y).1] at he
      have hx := congrArg (fun e : LatticeVertex × LatticeVertex => e.2.1) he
      change (x.val : ℤ) = (if x.val+1=n then 0 else (x.val : ℤ)+1) at hx
      exfalso
      split at hx <;> omega
    · rfl
  · rw [Fintype.card_coe, squarePeriodicEdges_card n (by exact_mod_cast hn)]
    simp [Fintype.card_prod, pow_two]
    ring

private noncomputable def windingSquareSpins (U : Finset LatticeVertex) :
    ↥U.powerset ≃ (↥U → Bool) := by
  classical
  refine Equiv.ofBijective (fun S v => decide (v.val ∈ S.val)) ⟨?_, ?_⟩
  · intro S T h
    apply Subtype.ext
    ext v
    constructor
    · intro hv
      have hU := Finset.mem_powerset.mp S.prop hv
      have hST := congrFun h (⟨v,hU⟩ : ↥U)
      simpa [hv] using hST.symm
    · intro hv
      have hU := Finset.mem_powerset.mp T.prop hv
      have hST := congrFun h (⟨v,hU⟩ : ↥U)
      simpa [hv] using hST
  · intro s
    let S := (U.attach.filter fun v => s v).image Subtype.val
    have hS : S ⊆ U := by
      intro v hv
      obtain ⟨w,_,rfl⟩ := Finset.mem_image.mp hv
      exact w.prop
    refine ⟨⟨S, Finset.mem_powerset.mpr hS⟩, ?_⟩
    funext v
    cases hv : s v
    · apply decide_eq_false_iff_not.mpr
      intro hm
      obtain ⟨w,hw,hwv⟩ := Finset.mem_image.mp hm
      have he : w = v := Subtype.ext hwv
      exact Bool.false_ne_true (hv.symm.trans (he ▸ (Finset.mem_filter.mp hw).2))
    · exact decide_eq_true (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr
        ⟨Finset.mem_attach _ _, hv⟩,rfl⟩)

private theorem windingSquareSpins_eval (n : ℕ) (S : ↥(squareBox n).powerset)
    (v : WindingTorusSite n n) :
    chainSpin (windingSquareSpins (squareBox n) S (windingSquareBoxEquiv n v)) =
      spinAt S.val (windingSquareSiteToLattice v) := by
  classical
  change (if decide (windingSquareSiteToLattice v ∈ S.val) then -1 else 1) = _
  by_cases hv : windingSquareSiteToLattice v ∈ S.val <;> simp [spinAt,hv]

/-- The winding square uses exactly the same periodic spin sum as the
repository's plane-pressure exhaustion. -/
theorem windingTorusPartition_square_eq_periodic (n : ℕ) (hn : 2 ≤ n) (K h : ℝ) :
    windingTorusPartition n n 0 K h = periodicBoundaryPartition n K h := by
  classical
  unfold windingTorusPartition windingBasePartition periodicBoundaryPartition
  rw [← Finset.sum_attach (squareBox n).powerset
    (fun S => Real.exp (squareSpinExponent (squareBox n) (squarePeriodicEdges n) S K h))]
  let e : ↥(squareBox n).powerset ≃ (WindingTorusSite n n → Bool) :=
    (windingSquareSpins (squareBox n)).trans
    (Equiv.arrowCongr (windingSquareBoxEquiv n).symm (Equiv.refl Bool))
  symm
  refine Fintype.sum_equiv e _ _ ?_
  intro S
  congr 1
  unfold windingBaseEnergy squareSpinExponent
  congr 1
  · rw [← Finset.sum_attach (squarePeriodicEdges n)
      (fun j => K * spinAt S.val j.1 * spinAt S.val j.2)]
    symm
    refine Fintype.sum_equiv (windingSquareEdgeEquiv n hn) _ _ ?_
    intro j
    exact congrArg₂ (· * ·)
      (congrArg (K * ·) (windingSquareSpins_eval n S j.1))
      (windingSquareSpins_eval n S (windingTorusDestination 0 j))
  · rw [← Finset.sum_attach (squareBox n) (fun v => h * spinAt S.val v)]
    symm
    refine Fintype.sum_equiv (windingSquareBoxEquiv n) _ _ ?_
    intro v
    exact congrArg (h * ·) (windingSquareSpins_eval n S v)

theorem tendsto_windingSquarePressure_plane (K h : ℝ) (hK : 0 ≤ K) (hh : 0 < h) :
    Tendsto (fun n : ℕ => windingTorusPressure n n 0 K h) atTop
      (𝓝 (squarePlusRealPressureLimit K h)) := by
  have hlim := (tendsto_squarePeriodicRealPressure_sub_free K h hK).add
    (tendsto_squareFreeRealPressure_of_pos K h hK hh)
  simp only [sub_add_cancel, zero_add] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  simp [windingTorusPressure, squarePeriodicRealPressure, windingTorusPartition_square_eq_periodic n hn,
    Nat.cast_mul, pow_two]

end IsingInAField
