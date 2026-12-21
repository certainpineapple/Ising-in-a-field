import IsingInAField.CriticalFoldingPhysicalTail
import IsingInAField.CriticalFoldingBoundaryRanks

open Matrix
open scoped BigOperators ComplexOrder
namespace IsingInAField
namespace CornerActualScan

/-- Select the min(D,dim) largest occupation probabilities; any tie
may be resolved without changing the discarded mass. -/
private noncomputable def criticalFoldingRetained {I : Type*} [Fintype I] [DecidableEq I]
    (p : I→ℝ) (D : ℕ) : Finset I :=
  Classical.choose (criticalFolding_exists_top_selection p Finset.univ
    (min D (Fintype.card I)) (by rw [Finset.card_univ]; exact min_le_right ..))

private theorem criticalFolding_retained_spec {I : Type*} [Fintype I] [DecidableEq I]
    (p : I→ℝ) (D : ℕ) :
    (criticalFoldingRetained p D).card=min D (Fintype.card I) ∧
    ∀ i∉criticalFoldingRetained p D, ∀ j∈criticalFoldingRetained p D, p i≤p j := by
  let h := Classical.choose_spec (criticalFolding_exists_top_selection p Finset.univ
    (min D (Fintype.card I)) (by rw [Finset.card_univ]; exact min_le_right ..))
  refine ⟨h.2.1,?_⟩
  intro i hi j hj
  exact h.2.2 i (Finset.mem_univ _) hi j hj

noncomputable def criticalFoldingPrefixProbability {L : ℕ}
    (w : Bits L→ℂ) (i : ℕ) (hi : i≤L) : Bits i→ℝ :=
  (Matrix.posSemidef_self_mul_conjTranspose (criticalFoldingCutAt w i hi)).isHermitian.eigenvalues

/-- Exact discarded Schmidt probability mass for the original physical
prefix. If D exceeds the dimension, the discarded set is empty. -/
noncomputable def criticalFoldingPrefixTail {L : ℕ}
    (w : Bits L→ℂ) (D i : ℕ) (hi : i≤L) : ℝ :=
  let p := criticalFoldingPrefixProbability w i hi
  ∑ a ∈ (criticalFoldingRetained p D)ᶜ, p a

private noncomputable def criticalFoldingTailValues {L : ℕ} (w : Bits L→ℂ) (D : ℕ) : Finset ℝ :=
  Finset.univ.image (fun i : Fin (L+1) => criticalFoldingPrefixTail w D i (Nat.le_of_lt_succ i.isLt))

private theorem criticalFoldingTailValues_nonempty {L : ℕ} (w : Bits L→ℂ) (D : ℕ) :
    (criticalFoldingTailValues w D).Nonempty :=
  (Finset.univ_nonempty : (Finset.univ : Finset (Fin (L+1))).Nonempty).image _

/-- The manuscript τ_D, the maximum over all physical prefixes of the
actual original state, including both exterior cuts. -/
noncomputable def criticalFoldingMaxPrefixTail {L : ℕ} (w : Bits L→ℂ) (D : ℕ) : ℝ :=
  (criticalFoldingTailValues w D).max' (criticalFoldingTailValues_nonempty w D)

theorem criticalFolding_prefixTail_le_max {L : ℕ} (w : Bits L→ℂ) (D i : ℕ) (hi : i≤L) :
    criticalFoldingPrefixTail w D i hi ≤ criticalFoldingMaxPrefixTail w D := by
  apply Finset.le_max'
  exact Finset.mem_image.mpr ⟨⟨i,by omega⟩,Finset.mem_univ _,rfl⟩

theorem criticalFolding_prefixTail_nonneg {L : ℕ} (w : Bits L→ℂ) (D i : ℕ) (hi : i≤L) :
    0 ≤ criticalFoldingPrefixTail w D i hi := by
  apply Finset.sum_nonneg
  intro a _
  exact (Matrix.posSemidef_self_mul_conjTranspose
    (criticalFoldingCutAt w i hi)).eigenvalues_nonneg a

theorem criticalFolding_maxPrefixTail_nonneg {L : ℕ} (w : Bits L→ℂ) (D : ℕ) :
    0 ≤ criticalFoldingMaxPrefixTail w D :=
  (criticalFolding_prefixTail_nonneg w D 0 (Nat.zero_le _)).trans
    (criticalFolding_prefixTail_le_max w D 0 (Nat.zero_le _))

/-- The chosen exact spectral cutoff gives an approximant with squared
error the discarded mass, not just some unspecified error ≤ τ. -/
theorem criticalFolding_prefixTail_approximant {L : ℕ} (w : Bits L→ℂ) (D i : ℕ) (hi : i≤L) :
    ∃ A : Matrix (Bits i) (Bits (L-i)) ℂ, A.rank≤D ∧
      (∑ a,∑ b,Complex.normSq ((criticalFoldingCutAt w i hi-A) a b)) =
        criticalFoldingPrefixTail w D i hi := by
  let p := criticalFoldingPrefixProbability w i hi
  obtain ⟨A,hA,he⟩ := criticalFolding_spectral_truncation
    (criticalFoldingCutAt w i hi) (criticalFoldingRetained p D)
  refine ⟨A,hA.trans ?_,he⟩
  rw [(criticalFolding_retained_spec p D).1]
  exact min_le_left ..

/-- An entropy bound over all explicit prefix splits gives the stated
bound on the maximum of the literal discarded Schmidt masses. -/
theorem criticalFolding_maxTail_of_uniformRenyi {α c : ℝ}
    (hα : 0<α) (hα₁ : α<1) {L D : ℕ} (hD : 0<D)
    (w : Bits L→ℂ) (hw : (∑ a, Complex.normSq (w a))=1)
    (hRenyi : ∀ (m n : ℕ) (h : m+n=L),
      criticalPhysicalCutRenyi (m:=m) (n:=n) (Equiv.refl _)
        (fun a => w (a ∘ Fin.cast h.symm)) α ≤ c*Real.log (L : ℝ)) :
    criticalFoldingMaxPrefixTail w D ≤
      Real.exp (((1-α)/α)*(c*Real.log (L : ℝ)-Real.log (D : ℝ))) := by
  classical
  have hcut (i : ℕ) (hi : i≤L) :
      criticalFoldingPrefixTail w D i hi ≤ Real.exp (((1-α)/α)*
        (c*Real.log (L : ℝ)-Real.log (D : ℝ))) := by
    let M := criticalFoldingCutAt w i hi
    let hG := Matrix.posSemidef_self_mul_conjTranspose M
    let p := hG.isHermitian.eigenvalues
    let S := criticalFoldingRetained p D
    have hS := (criticalFolding_retained_spec p D).1
    have horder := (criticalFolding_retained_spec p D).2
    change (∑ a∈Sᶜ,p a) ≤ _
    by_cases hcap : Fintype.card (Bits i) ≤ D
    · have hfull : S=Finset.univ := by
        apply Finset.eq_of_subset_of_card_le (Finset.subset_univ S)
        rw [Finset.card_univ,hS,min_eq_right hcap]
      rw [hfull,Finset.compl_univ,Finset.sum_empty]
      exact (Real.exp_pos _).le
    have hcard : S.card=D := hS.trans (min_eq_left (not_le.mp hcap).le)
    have hp (a) : 0≤p a := hG.eigenvalues_nonneg _
    have hz : 0<∑ a,p a^α := by
      have hp' : ∃ a, 0<p a := by
        by_contra! hc
        have hp0 : (RCLike.ofReal ∘ p : Bits i → ℂ)=0 := by
          ext a
          simp [le_antisymm (hc a) (hp a)]
        have he : M*Mᴴ=0 := by
          rw [hG.isHermitian.spectral_theorem,show (RCLike.ofReal ∘ hG.isHermitian.eigenvalues : Bits i → ℂ)
            = 0 from hp0]
          change _ * Matrix.diagonal (fun _ => (0:ℂ)) * _ = 0
          simp
        have hr := Matrix.rank_self_mul_conjTranspose M
        rw [he,Matrix.rank_zero] at hr
        have hR : 0<M.rank := criticalFolding_rank_pos_at_cut w hw i hi
        omega
      obtain ⟨a,ha⟩ := hp'
      exact (Real.rpow_pos_of_pos ha _).trans_le
        (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hp j) _) (Finset.mem_univ a))
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hi
    have hphys : criticalPhysicalCutRenyi (m:=i) (n:=n) (Equiv.refl _) w α ≤
        c*Real.log ((i+n : ℕ) : ℝ) := hRenyi i n rfl
    have haux : (Real.log (∑ a,p a^α))/(1-α) ≤
        c*Real.log ((i+n : ℕ) : ℝ) := by
      rw [div_eq_inv_mul]
      unfold criticalPhysicalCutRenyi at hphys
      generalize_proofs hP at hphys
      have heq : criticalReducedDensity (m:=i) (n:=n) (Equiv.refl _) w = M*Mᴴ :=
        criticalFolding_density_eq_prefixGram i n w
      revert hP hphys
      rw [heq]
      intro hP hphys
      exact hphys
    refine (criticalFolding_schmidt_tail_le p hp S (by omega) horder hα hα₁ hz).trans ?_
    rw [hcard]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (sub_le_sub_right haux _) (div_nonneg (sub_nonneg.mpr hα₁.le) hα.le))
  unfold criticalFoldingMaxPrefixTail
  apply Finset.max'_le
  intro t ht
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
  exact hcut j.val (Nat.le_of_lt_succ j.isLt)

end CornerActualScan
end IsingInAField
