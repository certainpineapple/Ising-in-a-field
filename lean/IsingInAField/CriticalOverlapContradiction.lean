import IsingInAField.CriticalManuscriptOverlapUpper

open Filter Matrix
open scoped Topology ComplexOrder
namespace IsingInAField
namespace CornerActualScan

/-- Explicit permissible entropy exponent, followed by a sufficiently
large fixed number of alternating pairs. -/
theorem criticalOverlap_choose_alpha_arcs {b : ℝ} (hb : 12<b) :
    ∃ α : ℝ, 1<α ∧ 2<b*((1+1/α)/12) ∧
      ∃ m : ℕ, 0<m ∧ 2-(m : ℝ)*(α-1)*(b*((1+1/α)/12)-2)/α < -11 := by
  let α := b/12
  have ha : 1<α := by dsimp [α]; linarith
  have hap : 0<α := by linarith
  have hb0 : b≠0 := by linarith
  have ht : 2<b*((1+1/α)/12) := by
    rw [show b*((1+1/α)/12) = b/12+1 by dsimp [α]; field_simp [hb0] <;> ring]
    linarith
  let c := (α-1)*(b*((1+1/α)/12)-2)/α
  have hc : 0<c := div_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr ht)) hap
  obtain ⟨m,hm⟩ := exists_nat_gt (13/c)
  have hm0 : 0<m := by
    have hh : 0 < (m : ℝ) := (div_pos (by norm_num) hc).trans hm
    exact Nat.cast_pos.mp hh
  refine ⟨α,ha,ht,m,hm0,?_⟩
  have hh := (div_lt_iff₀ hc).mp hm
  change 2-(m : ℝ)*(α-1)*(b*((1+1/α)/12)-2)/α < -11
  rw [show (m : ℝ)*(α-1)*(b*((1+1/α)/12)-2)/α = (m : ℝ)*c by dsimp [c]; ring]
  linarith

/-- A strict limiting exponent below -11 beats the exact lower bound. -/
theorem criticalOverlap_upper_eventually_lt {e : ℝ} (he : e < -11)
    {ε : ℕ → ℝ} (hε : Tendsto ε atTop (𝓝 0)) :
    ∀ᶠ D : ℕ in atTop, (D : ℝ)^(e+ε D) < ((D : ℝ)^11)⁻¹ := by
  have hh := hε.eventually (gt_mem_nhds (show 0 < -11-e by linarith))
  filter_upwards [hh,eventually_ge_atTop (2 : ℕ)] with D hD h2
  have hbase : (1 : ℝ)<(D : ℝ) := by exact_mod_cast (show 1<D by omega)
  have hbase' : (0 : ℝ) ≤ (D : ℝ) := by positivity
  calc
    _ < (D : ℝ)^(-11 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt hbase (show e+ε D < -11 by linarith)
    _ = _ := by
      rw [Real.rpow_neg hbase']
      exact congrArg Inv.inv (Real.rpow_natCast _ 11)

/-- A choice of physical unit top vector, used only at widths where
the physical leading eigenvalue has already been identified. -/
noncomputable def criticalChosenPhysicalTop (L : ℕ) : Bits L → ℂ := by
  classical
  exact if h : ∃ w : Bits L → ℂ, dotProduct (star w) w=1 ∧
    (criticalComplexPhysicalTransfer L).mulVec w =
      (criticalPeriodicTopEigenvalue L criticalSquareCoupling criticalSquareCoupling_pos : ℂ) • w
    then Classical.choose h else 0

theorem criticalChosenPhysicalTop_eventually :
    ∀ᶠ n : ℕ in atTop,
      let L := n+2
      let w := criticalChosenPhysicalTop L
      dotProduct (star w) w=1 ∧ (criticalComplexPhysicalTransfer L).mulVec w =
        (criticalPeriodicTopEigenvalue L criticalSquareCoupling criticalSquareCoupling_pos : ℂ) • w := by
  filter_upwards [criticalPhysicalTopIndex_eventually,criticalPeriodicTopEigenvalue_eq_grid_eventually]
    with n h htop
  dsimp only at h htop ⊢
  let L := n+2
  let T := criticalComplexPhysicalTransfer L
  let H := (criticalComplexPhysicalTransfer_posSemidef L).isHermitian
  obtain ⟨i,j,hij,hi,hj,hrest⟩ := h
  let w : Bits L → ℂ := ⇑(H.eigenvectorBasis i)
  have hw : dotProduct (star w) w=1 := by
    simpa only [if_pos rfl] using criticalUnitary_basis_dot H i i
  have hTw : T.mulVec w =
      (criticalPeriodicTopEigenvalue L criticalSquareCoupling criticalSquareCoupling_pos : ℂ) • w := by
    have hh := H.mulVec_eigenvectorBasis i
    rw [hi,← htop] at hh
    exact hh
  have he : ∃ v : Bits L → ℂ, dotProduct (star v) v=1 ∧ T.mulVec v =
      (criticalPeriodicTopEigenvalue L criticalSquareCoupling criticalSquareCoupling_pos : ℂ) • v :=
    ⟨w,hw,hTw⟩
  unfold criticalChosenPhysicalTop
  rw [dif_pos he]
  exact Classical.choose_spec he

/-- The uniform lower overlap bound in the exact width and vector
conventions of the upper bound. The phase of the physical Perron
vector cannot matter. -/
theorem criticalOverlap_lower_on_arcs_eventually {m : ℕ} (hm : 0<m) :
    ∀ᶠ n : ℕ in atTop,
      ∀ (D : ℕ) (hD : 3≤D),
      letI : NeZero D := ⟨by omega⟩
      let q := Real.exp (-2*criticalSquareCoupling)
      let F := criticalTrialFD D q
      let δ := criticalBulkSpectralPressure-Real.log F
      let L := m*n+m*n
      let w := criticalChosenPhysicalTop L
      ∃ A : Bool → Matrix (Fin D) (Fin D) ℂ,
        criticalTrialE_singularNorm A=1 ∧ criticalLargestSingular (criticalTrialB q A)=F ∧
        (δ ≤ Real.pi/(48*(L : ℝ)^2) →
          ((D : ℝ)^11)⁻¹ ≤ Complex.normSq (dotProduct (star w)
            (criticalSiteProductTrial (criticalPhysicalAlternatingTensors (L:=L) A)))) := by
  let L (n : ℕ) := m*n+m*n
  have hm1 (n) : n ≤ m*n := by simpa using (Nat.mul_le_mul_right n (show 1 ≤ m by omega))
  have hL (n) : n ≤ L n := (hm1 n).trans (Nat.le_add_right _ _)
  have ht : Tendsto (fun n : ℕ => L n-2) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.sub_le_sub_right (hL n) 2) (tendsto_sub_atTop_nat 2)
  have hk : Tendsto (fun n : ℕ => m*n-1) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.sub_le_sub_right (hm1 n) 1) (tendsto_sub_atTop_nat 1)
  filter_upwards [hk.eventually criticalPhysical_ceiling_overlap_uniform,
    ht.eventually criticalChosenPhysicalTop_eventually,
    ht.eventually criticalPhysicalTopOverlap_invariant_eventually,
    ht.eventually criticalPeriodicTopEigenvalue_eq_grid_eventually, eventually_ge_atTop (2 : ℕ)]
    with n h htop hinv hgrid hn
  have he : L n-2+2=L n := Nat.sub_add_cancel (hn.trans (hL n))
  have hk' : 2*((m*n-1)+1)=L n := by
    have hh := hm1 n
    dsimp [L]
    omega
  dsimp only at h htop hinv hgrid
  rw [he] at htop hinv hgrid
  intro D hD
  have h := h D hD
  dsimp only at h ⊢
  simp only [← criticalPhysicalAlternatingTensors_eq_trial] at h
  rw [hk'] at h
  obtain ⟨A,hA,hB,v,hv,hvEig,hlo⟩ := h
  refine ⟨A,hA,hB,?_⟩
  intro hδ
  let w := criticalChosenPhysicalTop (L n)
  let ψ := criticalSiteProductTrial (criticalPhysicalAlternatingTensors (L:=L n) A)
  rw [hgrid] at hvEig
  have hwEig := htop.2
  rw [hgrid] at hwEig
  exact (hlo hδ).trans_eq (hinv v w ψ hv htop.1 hvEig hwEig)

/-- Original L254 strict comparison for every prescribed b>12:
the failure of the small-error hypothesis at the selected width. -/
theorem criticalTrial_error_gt_selectedWidth_eventually {b : ℝ} (hb : 12<b) :
    ∃ m : ℕ, 0<m ∧ ∀ᶠ D : ℕ in atTop,
      let q := Real.exp (-2*criticalSquareCoupling)
      let δ := criticalBulkSpectralPressure-Real.log (criticalTrialFD D q)
      let L := criticalOverlapSelectedWidth m b D
      Real.pi/(48*(L : ℝ)^2) < δ := by
  obtain ⟨α,ha,_,m,hm,he⟩ := criticalOverlap_choose_alpha_arcs hb
  refine ⟨m,hm,?_⟩
  let L (n : ℕ) := m*n+m*n
  let w (n : ℕ) := criticalChosenPhysicalTop (L n)
  have hL (n) : n ≤ L n := by
    have h := Nat.mul_le_mul_right n (show 1 ≤ m by omega)
    simp only [Nat.one_mul] at h
    exact h.trans (Nat.le_add_right _ _)
  have ht : Tendsto (fun n : ℕ => L n-2) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.sub_le_sub_right (hL n) 2) (tendsto_sub_atTop_nat 2)
  have hw : ∀ᶠ n : ℕ in atTop, dotProduct (star (w n)) (w n)=1 ∧
      (criticalComplexPhysicalTransfer (L n)).mulVec (w n) =
        (criticalPeriodicTopEigenvalue (L n) criticalSquareCoupling criticalSquareCoupling_pos : ℂ) • w n := by
    filter_upwards [ht.eventually criticalChosenPhysicalTop_eventually, eventually_ge_atTop (2 : ℕ)]
      with n hn h2
    dsimp only at hn
    have he : L n-2+2=L n := Nat.sub_add_cancel (h2.trans (hL n))
    rwa [he] at hn
  obtain ⟨ε,hε,hup⟩ := criticalManuscript_overlap_upper_eventually hm hb ha w hw
  have hlo := (criticalSelectedArcLen_tendsto hm hb).eventually (criticalOverlap_lower_on_arcs_eventually hm)
  filter_upwards [hup,hlo,criticalOverlap_upper_eventually_lt he hε,eventually_ge_atTop (3 : ℕ)]
    with D hu hl hlt hD
  letI : NeZero D := ⟨by omega⟩
  let n := ⌈(D : ℝ)^b/(2*(m : ℝ))⌉₊
  have heL : criticalOverlapSelectedWidth m b D = L n := by dsimp [criticalOverlapSelectedWidth,L,n]; ring
  dsimp only
  rw [heL]
  by_contra! hδ
  obtain ⟨A,hA,_,hlo⟩ := hl D hD
  exact (not_lt_of_ge ((hlo hδ).trans (hu A hA))) hlt

end CornerActualScan
end IsingInAField
