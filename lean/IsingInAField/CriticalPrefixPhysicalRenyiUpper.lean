import IsingInAField.CriticalPrefixCanonicalRenyiLimit
import IsingInAField.CriticalPrefixComplement
import IsingInAField.CriticalPhysicalCutEmpty

open Filter Set
open scoped Topology

namespace IsingInAField
namespace CornerActualScan

noncomputable def criticalPrefixModeRenyi (α : ℝ) (m n : ℕ) : ℝ :=
  ∑ i, criticalCrossRenyi α (criticalPhysicalCrossModes (Equiv.refl (Fin (m+n))) i)

theorem criticalPrefixModeRenyi_uniform_short {α ε : ℝ}
    (hα : 0 < α) (hα₁ : α ≠ 1) (hε : 0 < ε) :
    ∃ M : ℕ, ∀ m n : ℕ, M ≤ m → m ≤ n →
      criticalPrefixModeRenyi α m n ≤ ((1+1/α)/12+ε)*Real.log (m : ℝ) := by
  classical
  let c := (1+1/α)/12
  let Bad (m n : ℕ) := m ≤ n ∧ (c+ε)*Real.log (m : ℝ) < criticalPrefixModeRenyi α m n
  let n (k : ℕ) := if h : ∃ x, Bad (k+2) x then Classical.choose h else k+2
  have hn (k : ℕ) : k+2 ≤ n k := by
    unfold n
    split
    · exact (Classical.choose_spec ‹∃ x, Bad (k+2) x›).1
    · rfl
  have hmInf : Tendsto (fun k : ℕ => k+2) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_right k 2) tendsto_id
  have hmLog : Tendsto (fun k : ℕ => Real.log ((k+2 : ℕ) : ℝ)/Real.log (k : ℝ)) atTop (𝓝 1) := by
    have h := (Real.tendsto_log_comp_add_sub_log 2).comp tendsto_natCast_atTop_atTop
    have hi : Tendsto (fun k : ℕ => 1/Real.log (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hh := h.mul hi |>.add (tendsto_const_nhds (x := (1 : ℝ)))
    simp only [zero_mul,zero_add] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    have hl : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
    change (Real.log ((k : ℝ)+2)-Real.log (k : ℝ))*(1/Real.log (k : ℝ))+1 = _
    push_cast
    field_simp [hl]
    <;> ring
  have h := criticalPrefixCanonical_renyi_limit hα hα₁ (fun k => k+2) n (fun k => Nat.le_add_left 2 k) hn hmInf hmLog
  have h' : Tendsto (fun k => criticalPrefixModeRenyi α (k+2) (n k)/Real.log ((k+2 : ℕ) : ℝ))
      atTop (𝓝 c) := by
    have hh := h.div hmLog one_ne_zero
    simp only [div_one] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with k hk
    have hl : Real.log (k : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < k))).ne'
    change ((criticalPrefixModeRenyi α (k+2) (n k))/Real.log (k : ℝ))/
      (Real.log ((k+2 : ℕ) : ℝ)/Real.log (k : ℝ)) = _
    rw [div_div_div_cancel_right₀ hl]
  obtain ⟨K,hK⟩ := eventually_atTop.mp (h'.eventually (gt_mem_nhds (show c<c+ε by linarith)))
  refine ⟨K+2,?_⟩
  intro m n' hm hn'
  let k := m-2
  have hk : K ≤ k := by unfold k; omega
  have hm' : k+2=m := by unfold k; omega
  have hl : 0 < Real.log (m : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
  by_cases hbnd : criticalPrefixModeRenyi α m n' ≤ (c+ε)*Real.log (m : ℝ)
  · exact hbnd
  exfalso
  have hbad := lt_of_not_ge hbnd
  have hb : ∃ x, Bad (k+2) x := ⟨n',by rw [hm']; exact ⟨hn',hbad⟩⟩
  have hchoice := Classical.choose_spec hb
  have hN : n k = Classical.choose hb := dif_pos hb
  have he := (div_lt_iff₀ hl).mp (by simpa only [hm'] using hK k hk)
  rw [← hN] at hchoice
  exact (not_lt_of_ge he.le) (by simpa only [hm'] using hchoice.2)

/-- Uniform bound over all physical prefixes, including the longer
side and the empty prefix. -/
theorem criticalPeriodicPrefix_renyi_uniform {α ε : ℝ}
    (hα : 0 < α) (hα₁ : α ≠ 1) (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ (m n : ℕ), L₀ ≤ m+n →
      ∀ w : Bits (m+n) → ℂ, (∑ j, star (w j)*w j = 1) →
        (Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer (m+n))).mulVec w =
          (criticalPhysicalGridValue (m+n) true : ℂ) • w →
        criticalPhysicalCutRenyi (Equiv.refl (Fin (m+n))) w α ≤
          ((1+1/α)/12+ε)*Real.log ((m+n : ℕ) : ℝ) := by
  let c := (1+1/α)/12+ε
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨M,hM⟩ := criticalPrefixModeRenyi_uniform_short hα hα₁ hε
  obtain ⟨L₀,hPhys⟩ := criticalPeriodicCut_renyi_canonical
  let D := |(1-α)⁻¹| * (1+α)
  have hD : 0 ≤ D := by unfold D; positivity
  have hbd (m n : ℕ) (hL : 0 < m+n) : criticalPrefixModeRenyi α m n ≤ D*m := by
    have hβ : 0 ≤ 2*min α 1 := mul_nonneg (by norm_num) (lt_min hα zero_lt_one).le
    calc
      _ ≤ ∑ _i : Fin m, D := by
        unfold criticalPrefixModeRenyi
        apply Finset.sum_le_sum
        intro i _
        let s := criticalPhysicalCrossModes (Equiv.refl (Fin (m+n))) i
        have hs : s ∈ Icc (0 : ℝ) 1 := criticalPhysicalCrossModes_mem hL _ i
        calc
          _ ≤ |criticalCrossRenyi α s| := le_abs_self _
          _ ≤ D*s^(2*min α 1) := criticalCrossRenyi_rpow_bound hα hs.1 hs.2
          _ ≤ D := mul_le_of_le_one_right hD (Real.rpow_le_one hs.1 hs.2 hβ)
      _ = _ := by simp [mul_comm]
  let L₁ := ⌈Real.exp (D*M/c)⌉₊+1
  have hL₁ : 0 < L₁ := by unfold L₁; omega
  refine ⟨max L₀ L₁,?_⟩
  intro m n hL w hw hW
  have hL₀ := (le_max_left L₀ L₁).trans hL
  have hL' := (le_max_right L₀ L₁).trans hL
  have hLpos := hL₁.trans_le hL'
  have hLval : (1 : ℝ) ≤ ((m+n : ℕ) : ℝ) := by exact_mod_cast hLpos
  have hsmall : D*M ≤ c*Real.log ((m+n : ℕ) : ℝ) := by
    have h₀ : Real.exp (D*M/c) ≤ (L₁ : ℝ) := (Nat.le_ceil _).trans (by unfold L₁; push_cast; linarith)
    have h₁ := h₀.trans (show (L₁ : ℝ) ≤ ((m+n : ℕ) : ℝ) by exact_mod_cast hL')
    have h₂ := Real.log_le_log (Real.exp_pos _) h₁
    rw [Real.log_exp] at h₂
    linarith only [(div_le_iff₀ hc).mp h₂]
  have hs (a b : ℕ) (hab : a ≤ b) (he : a+b=m+n) :
      criticalPrefixModeRenyi α a b ≤ c*Real.log ((m+n : ℕ) : ℝ) := by
    by_cases ha : M ≤ a ∧ 0 < a
    · exact (hM a b ha.1 hab).trans (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by exact_mod_cast ha.2) (by exact_mod_cast (show a ≤ m+n by omega))) hc.le)
    · have hMa : a ≤ M := by omega
      exact ((hbd a b (by omega)).trans
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hMa) hD)).trans hsmall
  have hmode : criticalPrefixModeRenyi α m n ≤ c*Real.log ((m+n : ℕ) : ℝ) := by
    by_cases hmn : m ≤ n
    · exact hs m n hmn rfl
    · unfold criticalPrefixModeRenyi
      rw [criticalPrefixCanonical_renyi_swap hα hLpos]
      exact hs n m (le_of_not_ge hmn) (Nat.add_comm ..)
  cases m with
  | zero =>
    rw [criticalPhysicalCutRenyi_empty n _ w hw]
    exact mul_nonneg hc.le (Real.log_nonneg hLval)
  | succ m =>
    rw [hPhys m n hL₀ _ w hw hW]
    exact hmode

end CornerActualScan
end IsingInAField
