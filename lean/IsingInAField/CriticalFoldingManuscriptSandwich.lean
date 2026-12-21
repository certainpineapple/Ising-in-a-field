import IsingInAField.CriticalFoldingManuscriptPhysicalTail
import IsingInAField.CriticalFoldingAllPrefixTruncation
import IsingInAField.CriticalFoldingAllPrefixFold
import IsingInAField.CriticalFoldingRayleigh
import IsingInAField.CriticalFoldingPhysicalPressure

open Matrix Filter
open scoped BigOperators ComplexOrder InnerProductSpace Topology
namespace IsingInAField
namespace CornerActualScan

private theorem criticalFolding_manuscript_norm_sq {I : Type*} [Fintype I]
    (v : EuclideanSpace ℂ I) : ‖v‖^2=∑ a,Complex.normSq (v a) := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl (fun a _ => Complex.sq_norm _)

private theorem criticalFolding_manuscript_dot_mass {I : Type*} [Fintype I] (v : I→ℂ) :
    dotProduct (star v) v=(↑(∑ a, Complex.normSq (v a)) : ℂ) := by
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro a _
  exact Complex.normSq_eq_conj_mul_self.symm

private theorem criticalFolding_manuscript_inner_dot {I : Type*} [Fintype I]
    (u v : EuclideanSpace ℂ I) :
    ⟪u,v⟫_ℂ=dotProduct (star (fun a => u a)) (fun a => v a) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro a _
  exact mul_comm _ _

/-- Construct the single witness for both inequalities, using the
literal maximum discarded cutoff mass of the original physical top
eigenstate. No approximate or rotated replacement for that τ is needed. -/
theorem criticalFolding_manuscript_finite_sandwich {D m k : ℕ} (hD : 0<D) (hm : 0<m)
    (i : Bits (m+k+m))
    (hEig : (criticalComplexPhysicalTransfer_posSemidef (m+k+m)).isHermitian.eigenvalues i =
      criticalPeriodicTopEigenvalue (m+k+m) criticalSquareCoupling criticalSquareCoupling_pos)
    (hτ : ((m+k+m : ℕ) : ℝ)*criticalFoldingMaxPrefixTail
      (fun a => ((criticalComplexPhysicalTransfer_posSemidef (m+k+m)).isHermitian.eigenvectorBasis i) a) D < 1) :
    let L := m+k+m
    let w : EuclideanSpace ℂ (Bits L) :=
      (criticalComplexPhysicalTransfer_posSemidef L).isHermitian.eigenvectorBasis i
    let τ := criticalFoldingMaxPrefixTail (fun a => w a) D
    let T := criticalComplexPhysicalTransfer L
    let lamFull := criticalPeriodicTopEigenvalue L criticalSquareCoupling criticalSquareCoupling_pos
    let lamHalf := criticalPeriodicTopEigenvalue (m+m) criticalSquareCoupling criticalSquareCoupling_pos
    ∃ φ : Bits L→ℂ, (∑ a, Complex.normSq (φ a))=1 ∧
      (∀ r (hr : r≤L), (criticalFoldingCutAt φ r hr).rank≤D) ∧
      (1-(L : ℝ)*τ)*lamFull ≤ (dotProduct (star φ) (T.mulVec φ)).re ∧
      (dotProduct (star φ) (T.mulVec φ)).re ≤
        criticalTrialFD D (Real.exp (-2*criticalSquareCoupling))^k*lamHalf := by
  dsimp only
  let L := m+k+m
  let H := criticalComplexPhysicalTransfer_posSemidef L
  let w : EuclideanSpace ℂ (Bits L) := H.isHermitian.eigenvectorBasis i
  let τ := criticalFoldingMaxPrefixTail (fun a => w a) D
  have hw : ‖w‖=1 := H.isHermitian.eigenvectorBasis.orthonormal.norm_eq_one i
  have hA (r : ℕ) (hr : r≤L) :
      ∃ A : Matrix (Bits r) (Bits (L-r)) ℂ, A.rank≤D ∧
        (∑ a, ∑ b, Complex.normSq ((criticalFoldingCutAt (fun a => w a) r hr - A) a b))≤τ := by
    obtain ⟨A,hA,he⟩ := criticalFolding_prefixTail_approximant (fun a => w a) D r hr
    exact ⟨A,hA,he.le.trans (criticalFolding_prefixTail_le_max _ D r hr)⟩
  obtain ⟨v,hv,hRank,hov⟩ := criticalFolding_allPrefix_truncation hD w hw τ hτ hA
  let φ (a : Bits L) := v a
  have hφ : (∑ a, Complex.normSq (φ a))=1 := by
    rw [← criticalFolding_manuscript_norm_sq v,hv,one_pow]
  have hhi := criticalFolding_rayleigh_lower H φ i
  rw [← criticalFolding_manuscript_inner_dot,← Complex.sq_norm] at hhi
  have hgood := mul_le_mul_of_nonneg_right hov (H.eigenvalues_nonneg i)
  rw [hEig] at hgood hhi
  refine ⟨φ,hφ,hRank,?_,criticalFolding_allPrefix_bound hm hD φ hφ hRank⟩
  rw [mul_comm] at hhi
  exact hgood.trans hhi

/-- The exact E23 L300 conclusion at the selected multiple-of-four widths. -/
def criticalFoldingManuscriptPressureDisplay (b : ℝ) : Prop :=
    ∃ C : ℝ, 0<C ∧ ∀ᶠ D : ℕ in atTop,
      let n := criticalFoldingArc b D
      let k := 2*n
      let L := n+k+n
      let H := criticalComplexPhysicalTransfer_posSemidef L
      let lam (r : ℕ) := criticalPeriodicTopEigenvalue r criticalSquareCoupling criticalSquareCoupling_pos
      let f (r : ℕ) := Real.log (lam r)-(r : ℝ)*criticalBulkSpectralPressure
      ∃ i : Bits L, H.isHermitian.eigenvalues i=lam L ∧
        let τ := criticalFoldingMaxPrefixTail (fun a => (H.isHermitian.eigenvectorBasis i) a) D
        let rhs := (2/(L : ℝ))*(f k-f L-Real.log (1-(L : ℝ)*τ))
        ∃ φ : Bits L→ℂ, (∑ a, Complex.normSq (φ a))=1 ∧
          (∀ r (hr : r≤L), (criticalFoldingCutAt φ r hr).rank≤D) ∧
          (1-(L : ℝ)*τ)*lam L ≤
            (dotProduct (star φ) ((criticalComplexPhysicalTransfer L).mulVec φ)).re ∧
          (dotProduct (star φ) ((criticalComplexPhysicalTransfer L).mulVec φ)).re ≤
            criticalTrialFD D (Real.exp (-2*criticalSquareCoupling))^k*lam k ∧
          criticalTrialDelta D ≤ rhs ∧ |rhs| ≤ C/(L : ℝ)^2

set_option maxHeartbeats 1600000 in
/-- E23 L300 including one and the same physical witness and exact cutoff
for the two expectation inequalities, the displayed logarithmic pressure
comparison, and the inverse-square bound on its entire right-hand side. -/
theorem criticalFolding_manuscript_pressure {α ε b : ℝ}
    (hα : 0<α) (hα₁ : α<1) (hε : 0<ε) (hb : 0<b)
    (hslack : (2+((1-α)/α)*((1+1/α)/12+ε))*b < (1-α)/α) :
    criticalFoldingManuscriptPressureDisplay b := by
  unfold criticalFoldingManuscriptPressureDisplay
  obtain ⟨C₀,hC₀,hgap⟩ := criticalPeriodic_spec_gap
  let C := C₀+Real.pi/12
  have hC : 0<C := by positivity
  refine ⟨4*(2*C+1),by positivity,?_⟩
  let n := criticalFoldingArc b
  let k (D : ℕ) := 2*n D
  let L (D : ℕ) := n D+k D+n D
  let B (D : ℕ) := Real.exp (((1-α)/α)*
    (((1+1/α)/12+ε)*Real.log (criticalOverlapSelectedWidth 2 b D : ℝ)-Real.log (D : ℝ)))
  let lam (r : ℕ) := criticalPeriodicTopEigenvalue r criticalSquareCoupling criticalSquareCoupling_pos
  let g := criticalBulkSpectralPressure
  let f (r : ℕ) := Real.log (lam r)-(r : ℝ)*g
  have hwidth (D : ℕ) : criticalOverlapSelectedWidth 2 b D=L D := by
    norm_num [criticalOverlapSelectedWidth,L,k,n,criticalFoldingArc] <;> omega
  have hdouble (D : ℕ) : L D=k D+k D := by simp only [L,k]; omega
  have hn := criticalFoldingArc_tendsto hb
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono (fun D => show n D≤k D by dsimp [k]; omega) hn
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono (fun D => by rw [hdouble]; omega) hk
  have hks : Tendsto (fun D => k D-2) atTop atTop := (tendsto_sub_atTop_nat 2).comp hk
  have hLs : Tendsto (fun D => L D-2) atTop atTop := (tendsto_sub_atTop_nat 2).comp hL
  obtain ⟨L₀,hTail⟩ := criticalFolding_manuscript_maxTail hα hα₁ hε
  have hB : Tendsto (fun D => (criticalOverlapSelectedWidth 2 b D : ℝ)^2*B D) atTop (𝓝 0) :=
    criticalFolding_scaled_tail_zero B hb (div_pos (sub_pos.mpr hα₁) hα) hslack
      (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le)
      (Filter.Eventually.of_forall fun _ => le_rfl)
  filter_upwards [hn.eventually (eventually_ge_atTop (1 : ℕ)),
    hL.eventually (eventually_ge_atTop L₀),hLs.eventually criticalPhysicalTopIndex_eventually,
    hLs.eventually criticalPeriodicTopEigenvalue_eq_grid_eventually,
    hks.eventually criticalPeriodicTopEigenvalue_eq_grid_eventually,
    hB.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    hks.eventually hgap,hLs.eventually hgap,eventually_ge_atTop (1 : ℕ)]
    with D hnD hL₀ hTop hGrid hGridHalf hSmall hF₀ hH₀ hD
  change 1≤n D at hnD
  have hk2 : 2≤k D := by dsimp [k]; omega
  have hL2 : 2≤L D := by rw [hdouble]; omega
  have hrk : k D-2+2=k D := Nat.sub_add_cancel hk2
  have hrL : L D-2+2=L D := Nat.sub_add_cancel hL2
  dsimp only at hTop hGrid hGridHalf hF₀ hH₀
  rw [hrL] at hTop hGrid hH₀
  rw [hrk] at hGridHalf hF₀
  let H := criticalComplexPhysicalTransfer_posSemidef (L D)
  obtain ⟨i,j,_,hi,_,_⟩ := hTop
  have hi' : H.isHermitian.eigenvalues i=lam (L D) := hi.trans hGrid.symm
  let w : EuclideanSpace ℂ (Bits (L D)) := H.isHermitian.eigenvectorBasis i
  let τ := criticalFoldingMaxPrefixTail (fun a => w a) D
  let rhs := (2/(L D : ℝ))*(f (k D)-f (L D)-Real.log (1-(L D : ℝ)*τ))
  have hw : ‖w‖=1 := H.isHermitian.eigenvectorBasis.orthonormal.norm_eq_one i
  have hmass : ∑ a, Complex.normSq (w a)=1 := by
    rw [← criticalFolding_manuscript_norm_sq w,hw,one_pow]
  have heig := H.isHermitian.mulVec_eigenvectorBasis i
  rw [hi] at heig
  have ht : τ ≤ B D := by
    simpa only [B,hwidth] using hTail hL₀ (show 0<D by omega) (fun a => w a) hmass heig
  have ht0 : 0≤τ := criticalFolding_maxPrefixTail_nonneg _ _
  have hLr : (L D : ℝ)=2*(k D : ℝ) := by rw [hdouble]; push_cast; ring
  have hLr2 : (2:ℝ)≤(L D : ℝ) := by exact_mod_cast hL2
  have hkr : (0:ℝ)<(k D : ℝ) := by exact_mod_cast (show 0<k D by omega)
  rw [hwidth] at hSmall
  have hsmall' : (L D : ℝ)^2*τ<1 := (mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans_lt hSmall
  have htB : τ≤1/(L D : ℝ)^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    simpa only [mul_comm] using hsmall'.le
  have hhalf : (L D : ℝ)*τ≤1/2 := calc
    _ ≤ (L D : ℝ)*(1/(L D : ℝ)^2) := mul_le_mul_of_nonneg_left htB (by positivity)
    _ = 1/(L D : ℝ) := by field_simp [show (L D : ℝ)≠0 by linarith] <;> ring
    _ ≤ 1/2 := (div_le_div_iff_of_pos_left (by norm_num) (by positivity) (by linarith)).mpr hLr2
  obtain ⟨φ,hφ,hRank,hLo,hUp⟩ := criticalFolding_manuscript_finite_sandwich
    (m:=n D) (k:=k D) (show 0<D by omega) (show 0<n D by omega) i hi' (by linarith)
  have hhalfWidth : n D+n D=k D := by dsimp [k]; omega
  rw [hhalfWidth] at hUp
  have hlamL : 0<lam (L D) := by rw [show lam (L D)=_ from hGrid]; exact criticalPhysicalGridValue_pos _ _
  have hlamk : 0<lam (k D) := by rw [show lam (k D)=_ from hGridHalf]; exact criticalPhysicalGridValue_pos _ _
  have hsand : (1-2*(k D : ℝ)*τ)*lam (L D) ≤
      criticalTrialFD D (Real.exp (-2*criticalSquareCoupling))^(k D)*lam (k D) := by
    have hh := hLo.trans hUp
    change (1-(L D : ℝ)*τ)*lam (L D) ≤ _ at hh
    rw [hLr] at hh
    exact hh
  letI : NeZero D := ⟨by omega⟩
  have hlogarg : 0<1-2*(k D : ℝ)*τ := by
    rw [← hLr]
    linarith
  have hcompare := criticalFolding_pressure_compare (g:=g) (k D) (show 0<k D by omega)
    (criticalTrialFD_pos (D:=D) _) hlamL hlamk hlogarg hsand
  have hδ : criticalTrialDelta D≤rhs := by
    refine hcompare.trans_eq ?_
    dsimp only [rhs,f]
    rw [hLr]
    field_simp [hkr.ne']
    ring
  have hbound (r : ℕ) (hr : 1≤r)
      (hR : |f r-Real.pi/(12*(r : ℝ))|≤C₀/(r : ℝ)^3) : |f r|≤C/(r : ℝ) := by
    have hr' : (1:ℝ)≤(r : ℝ) := by exact_mod_cast hr
    have hp : (0:ℝ)<(r : ℝ) := by linarith
    calc
      _ ≤ |f r-Real.pi/(12*(r : ℝ))|+|Real.pi/(12*(r : ℝ))| := by
        simpa only [sub_add_cancel] using abs_add_le (f r-Real.pi/(12*(r : ℝ))) (Real.pi/(12*(r : ℝ)))
      _ ≤ C₀/(r : ℝ)^3+Real.pi/(12*(r : ℝ)) := by
        rw [abs_of_pos (show 0 < Real.pi/(12*(r : ℝ)) by positivity)]
        exact add_le_add_right hR _
      _ ≤ C₀/(r : ℝ)+(Real.pi/12)/(r : ℝ) := by
        have h1 := div_le_div_of_nonneg_left hC₀ hp
          (by simpa using pow_le_pow_right₀ hr' (show 1≤3 by decide))
        apply add_le_add h1
        exact (show Real.pi/(12*(r : ℝ))=(Real.pi/12)/(r : ℝ) by ring).le
      _ = C/(r : ℝ) := (add_div _ _ _).symm
  have hFc := hbound (k D) (by omega) hF₀.1
  have hHc := hbound (L D) (by omega) hH₀.1
  have hC' : C/(L D : ℝ) ≤ C/(k D : ℝ) :=
    div_le_div_of_nonneg_left hC.le hkr (by rw [hLr]; linarith)
  have hLoss := (criticalFolding_neg_log_one_sub_le (mul_nonneg (by positivity) ht0) hhalf).trans
    (show 2*((L D : ℝ)*τ)≤1/(k D : ℝ) by
      have hh := mul_le_mul_of_nonneg_left htB (show 0≤(L D : ℝ) by positivity)
      have hh' := mul_le_mul_of_nonneg_left hh (show (0:ℝ)≤2 by norm_num)
      refine hh'.trans_eq ?_
      rw [hLr]
      field_simp [hkr.ne']
      <;> ring)
  have hsum : f (k D)-f (L D)-Real.log (1-(L D : ℝ)*τ)≤(2*C+1)/(k D : ℝ) := by
    rw [add_div,show 2*C/(k D : ℝ)=C/(k D : ℝ)+C/(k D : ℝ) by ring]
    linarith only [(le_abs_self _).trans hFc,(neg_le_abs _).trans (hHc.trans hC'),hLoss]
  have habs : |rhs|≤4*(2*C+1)/(L D : ℝ)^2 := by
    rw [abs_of_nonneg ((criticalTrialDelta_pos D).le.trans hδ)]
    change (2/(L D : ℝ))*(f (k D)-f (L D)-Real.log (1-(L D : ℝ)*τ)) ≤ _
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
    rw [hLr]
    field_simp [hkr.ne']
    <;> ring
  exact ⟨i,hi',φ,hφ,hRank,hLo,hUp,hδ,habs⟩

/-- The literal admissible range for b in E23 L298–304, with no
additional entropy tolerance assumption left to the caller. The chosen
physical widths have L/D^b→1. -/
theorem criticalFolding_manuscript_pressure_admissible {α b : ℝ}
    (hα : 0<α) (hα₁ : α<1) (hb : 0<b)
    (hb' : b<(2*α/(1-α)+(1+1/α)/12)⁻¹) :
    Tendsto (fun D : ℕ =>
        ((criticalFoldingArc b D+2*criticalFoldingArc b D+criticalFoldingArc b D : ℕ) : ℝ) /
          (D : ℝ)^b) atTop (𝓝 1) ∧ criticalFoldingManuscriptPressureDisplay b := by
  constructor
  · have he (D : ℕ) : criticalOverlapSelectedWidth 2 b D =
        criticalFoldingArc b D+2*criticalFoldingArc b D+criticalFoldingArc b D := by
      norm_num [criticalOverlapSelectedWidth,criticalFoldingArc] <;> omega
    simpa only [he] using criticalFolding_multFour_width_ratio hb
  · let u := (1-α)/α
    let c := (1+1/α)/12
    have hu : 0<u := div_pos (sub_pos.mpr hα₁) hα
    have hc : 0<c := by dsimp [c]; positivity
    have he : 2*α/(1-α)+(1+1/α)/12=(2+u*c)/u := by
      dsimp [u,c]
      field_simp [hα.ne',show 1-α≠0 by linarith]
      <;> ring
    rw [he,inv_div] at hb'
    have hslack : (2+u*c)*b<u := by
      simpa only [mul_comm] using (lt_div_iff₀ (show 0<2+u*c by positivity)).mp hb'
    let ε := (u-(2+u*c)*b)/(2*u*b)
    have hε : 0<ε := div_pos (sub_pos.mpr hslack) (by positivity)
    have hslack' : (2+u*(c+ε))*b<u := by
      have hh : ε*(2*u*b)=u-(2+u*c)*b := div_mul_cancel₀ _ (by positivity)
      nlinarith only [hh,hslack]
    exact criticalFolding_manuscript_pressure hα hα₁ hε hb hslack'

end CornerActualScan
end IsingInAField
