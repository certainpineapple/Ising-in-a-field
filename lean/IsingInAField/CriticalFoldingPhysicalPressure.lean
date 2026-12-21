import IsingInAField.CriticalFoldingLiminfCompare
import IsingInAField.CriticalFoldingPressureCompare

open Filter
open scoped Topology
namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalFoldingArc (b : ℝ) (D : ℕ) : ℕ := ⌈(D : ℝ)^b/4⌉₊

theorem criticalFoldingArc_tendsto {b : ℝ} (hb : 0<b) :
    Tendsto (criticalFoldingArc b) atTop atTop := by
  have hp := (tendsto_rpow_atTop hb).comp tendsto_natCast_atTop_atTop
  apply tendsto_atTop.2
  intro n
  filter_upwards [hp.eventually (eventually_ge_atTop ((n : ℝ)*4))] with D h
  have hh : (n : ℝ) ≤ (D : ℝ)^b/4 := (le_div_iff₀ (by norm_num : (0 : ℝ)<4)).mpr h
  exact_mod_cast hh.trans (Nat.le_ceil ((D : ℝ)^b/4))

private theorem criticalFolding_finite_correction_bound :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ n : ℕ in atTop,
      let L := n+2
      |Real.log (criticalPeriodicTopEigenvalue L criticalSquareCoupling criticalSquareCoupling_pos)
        -(L : ℝ)*criticalBulkSpectralPressure| ≤ C/(L : ℝ) := by
  obtain ⟨C,hC,he⟩ := criticalPeriodic_spec_gap
  refine ⟨C+Real.pi/12,by positivity,?_⟩
  filter_upwards [he] with n hn
  dsimp only at hn ⊢
  let L : ℝ := ((n+2 : ℕ) : ℝ)
  have hL1 : 1≤L := by dsimp [L]; exact_mod_cast (show 1≤n+2 by omega)
  have hL0 : 0<L := by linarith
  let f := Real.log (criticalPeriodicTopEigenvalue (n+2) criticalSquareCoupling criticalSquareCoupling_pos)
    -L*criticalBulkSpectralPressure
  have hd : |f-Real.pi/(12*L)| ≤ C/L^3 := hn.1
  have hc : C/L^3≤C/L := div_le_div_of_nonneg_left hC hL0 (by
    simpa using pow_le_pow_right₀ hL1 (show 1≤3 by decide))
  change |f| ≤ (C+Real.pi/12)/L
  calc
    _ = |f-Real.pi/(12*L)+Real.pi/(12*L)| := by rw [sub_add_cancel]
    _ ≤ |f-Real.pi/(12*L)|+|Real.pi/(12*L)| := abs_add_le _ _
    _ ≤ C/L+Real.pi/(12*L) := by
      rw [abs_of_pos (by positivity : 0 < Real.pi/(12*L))]
      exact add_le_add_right (hd.trans hc) _
    _ = _ := by ring

/-- The physical finite-size gap and a squared-small truncation tail turn
the exact folded Rayleigh sandwich into the required inverse-square
pressure estimate. The sandwich is a stated input, not assumed true. -/
theorem criticalFolding_physical_pressure_from_sandwich {b : ℝ} (hb : 0<b)
    (τ : ℕ→ℝ) (hτ0 : ∀ᶠ D in atTop, 0≤τ D)
    (hτ : Tendsto (fun D : ℕ => (criticalOverlapSelectedWidth 2 b D : ℝ)^2*τ D) atTop (𝓝 0))
    (hRayleigh : ∀ᶠ D : ℕ in atTop,
      let n := criticalFoldingArc b D
      let k := 2*n
      let q := Real.exp (-2*criticalSquareCoupling)
      (1-2*(k : ℝ)*τ D)*
          criticalPeriodicTopEigenvalue (k+k) criticalSquareCoupling criticalSquareCoupling_pos ≤
        criticalTrialFD D q^k * criticalPeriodicTopEigenvalue k
          criticalSquareCoupling criticalSquareCoupling_pos) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ D : ℕ in atTop,
      criticalTrialDelta D ≤ C/(criticalOverlapSelectedWidth 2 b D : ℝ)^2 := by
  obtain ⟨C,hC,hf⟩ := criticalFolding_finite_correction_bound
  refine ⟨4*(2*C+1),by positivity,?_⟩
  let n := criticalFoldingArc b
  let k (D : ℕ) := 2*n D
  let L (D : ℕ) := criticalOverlapSelectedWidth 2 b D
  have hL (D) : L D = k D+k D := by
    norm_num [L,k,n,criticalOverlapSelectedWidth,criticalFoldingArc]
    omega
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono (fun D => by change n D ≤ 2*n D; omega)
    (criticalFoldingArc_tendsto hb)
  have hL' : Tendsto L atTop atTop := tendsto_atTop_mono (fun D => by rw [hL]; omega) hk
  have hhalf : Tendsto (fun D => k D-2) atTop atTop := (tendsto_sub_atTop_nat 2).comp hk
  have hfull : Tendsto (fun D => L D-2) atTop atTop := (tendsto_sub_atTop_nat 2).comp hL'
  filter_upwards [hτ0,hτ.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),hRayleigh,
    hhalf.eventually hf,hfull.eventually hf,hhalf.eventually criticalPeriodicTopEigenvalue_eq_grid_eventually,
    hfull.eventually criticalPeriodicTopEigenvalue_eq_grid_eventually,hk.eventually (eventually_ge_atTop (2 : ℕ)),
    eventually_ge_atTop (1 : ℕ)] with D ht0 ht hR hF hH hgF hgH hk2 hD
  letI : NeZero D := ⟨by omega⟩
  have hR1 : k D-2+2=k D := Nat.sub_add_cancel hk2
  have hL2 : 2≤L D := by rw [hL]; omega
  have hR2 : L D-2+2=L D := Nat.sub_add_cancel hL2
  dsimp only at hF hH hgF hgH
  rw [hR1] at hF hgF
  rw [hR2] at hH hgH
  let lamF := criticalPeriodicTopEigenvalue (L D) criticalSquareCoupling criticalSquareCoupling_pos
  let lamH := criticalPeriodicTopEigenvalue (k D) criticalSquareCoupling criticalSquareCoupling_pos
  let g := criticalBulkSpectralPressure
  let q := Real.exp (-2*criticalSquareCoupling)
  have hF0 : 0<lamF := by dsimp [lamF]; rw [hgH]; exact criticalPhysicalGridValue_pos _ _
  have hH0 : 0<lamH := by dsimp [lamH]; rw [hgF]; exact criticalPhysicalGridValue_pos _ _
  have hk0 : 0<k D := by omega
  have hkR : (0:ℝ)<k D := Nat.cast_pos.mpr hk0
  have hk1 : (1:ℝ)≤k D := by exact_mod_cast (show 1≤k D by omega)
  have hLR : (L D : ℝ)=2*(k D : ℝ) := by rw [hL]; push_cast; ring
  have htB : τ D ≤ (1/4)/(k D : ℝ)^2 := by
    change (L D : ℝ)^2*τ D < 1 at ht
    rw [hLR] at ht
    apply (le_div_iff₀ (pow_pos hkR 2)).mpr
    nlinarith only [ht]
  have ht1 : 2*(k D : ℝ)*τ D≤1/2 := calc
    _ ≤ 2*(k D : ℝ)*((1/4)/(k D : ℝ)^2) := mul_le_mul_of_nonneg_left htB (by positivity)
    _ = (1/2)/(k D : ℝ) := by field_simp [hkR.ne'] <;> ring
    _ ≤ 1/2 := (div_le_iff₀ hkR).mpr (by linarith)
  have hcor : (Real.log lamH-(k D : ℝ)*g) - (Real.log lamF-2*(k D : ℝ)*g) ≤ 2*C/(k D : ℝ) := by
    have h1 : Real.log lamH-(k D : ℝ)*g ≤ C/(k D : ℝ) := (le_abs_self _).trans hF
    have h2 : -(Real.log lamF-(L D : ℝ)*g) ≤ C/(L D : ℝ) := (neg_le_abs _).trans hH
    rw [hLR] at h2
    have hC' : C/(2*(k D : ℝ))≤C/(k D : ℝ) :=
      div_le_div_of_nonneg_left hC.le hkR (by linarith)
    rw [show 2*C/(k D : ℝ)=C/(k D : ℝ)+C/(k D : ℝ) by ring]
    linarith only [h1,h2,hC']
  have hR' : (1-2*(k D : ℝ)*τ D)*lamF ≤ criticalTrialFD D q^(k D)*lamH := by
    change _ ≤ _ at hR
    simpa only [lamF,lamH,hL] using hR
  have hδ := criticalFolding_pressure_compare_inverse_square (k D) hk0
    (criticalTrialFD_pos q) hF0 hH0 ht0 ht1 htB hcor hR'
  change g-Real.log (criticalTrialFD D q) ≤ _
  rw [hLR]
  refine hδ.trans_eq ?_
  field_simp [hkR.ne']
  <;> ring

end CornerActualScan
end IsingInAField
