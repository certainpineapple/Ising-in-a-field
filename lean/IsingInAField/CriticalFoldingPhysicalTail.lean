import IsingInAField.CriticalFoldingSpectralTruncation
import IsingInAField.CriticalFoldingCutFamily
import IsingInAField.CriticalPrefixPhysicalRenyiUpper

open Matrix
open scoped BigOperators ComplexOrder
namespace IsingInAField
namespace CornerActualScan

/-- No fermionic sign or boundary relabeling is introduced by the
identity permutation at a physical prefix. -/
theorem criticalFolding_density_eq_prefixGram (m n : ℕ) (w : Bits (m+n) → ℂ) :
    criticalReducedDensity (m:=m) (n:=n) (Equiv.refl _) w =
      (criticalFoldingCutAt w m (by omega))*(criticalFoldingCutAt w m (by omega))ᴴ := by
  classical
  rw [criticalReducedDensity,criticalFermionicReorder_refl,Matrix.one_mulVec]
  have he : criticalCutCoefficients m n w =
      (criticalFoldingCutAt w m (by omega)).submatrix id
          (Equiv.arrowCongr (finCongr (by omega)) (Equiv.refl Bool) :
          Bits n ≃ Bits ((m+n)-m)) := by
    ext a b
    change w (Fin.append a b) = w (Fin.append a (b ∘ Fin.cast (by omega)) ∘ Fin.cast _)
    rw [Fin.append_cast_right] <;> congr 1
  rw [he,Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]

/-- For every physical prefix of the original normalized top eigenstate,
there is a rank-D approximant with the uniformly bounded squared error.
This makes no entropy hypothesis on the successively projected states. -/
theorem criticalFolding_uniform_original_tail {α ε : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ {L D : ℕ}, L₀ ≤ L → 0 < D →
      ∀ w : Bits L → ℂ, (∑ a, Complex.normSq (w a))=1 →
      (Complex.ofRealHom.mapMatrix (criticalPeriodicRotatedTransfer L)).mulVec w =
        (criticalPhysicalGridValue L true : ℂ) • w →
      ∀ i (hi : i≤L), ∃ T : Matrix (Bits i) (Bits (L-i)) ℂ,
        T.rank ≤ D ∧ (∑ a,∑ b,Complex.normSq ((criticalFoldingCutAt w i hi-T) a b)) ≤
          Real.exp (((1-α)/α)*(((1+1/α)/12+ε)*Real.log (L : ℝ)-Real.log (D : ℝ))) := by
  classical
  obtain ⟨L₀,hL₀⟩ := criticalPeriodicPrefix_renyi_uniform hα hα₁.ne hε
  refine ⟨L₀,?_⟩
  intro L D hL hD w hw hW i hi
  let M := criticalFoldingCutAt w i hi
  by_cases hm : M.rank ≤ D
  · refine ⟨M,hm,?_⟩
    simp only [M,sub_self,Matrix.zero_apply,Complex.normSq_zero,Finset.sum_const_zero]
    exact (Real.exp_pos _).le
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hi
  let hG := Matrix.posSemidef_self_mul_conjTranspose M
  let p := hG.isHermitian.eigenvalues
  have hp (a) : 0≤p a := hG.eigenvalues_nonneg _
  have hcnt : D ≤ (Finset.univ : Finset (Bits i)).card := by
    simpa only [Finset.card_univ] using (not_le.mp hm).le.trans (Matrix.rank_le_card_height M)
  obtain ⟨S,_,hS,horder⟩ := criticalFolding_exists_top_selection p Finset.univ D hcnt
  obtain ⟨T,hT,herr⟩ := criticalFolding_spectral_truncation M S
  have hz : 0 < ∑ a, p a ^ α := by
    have hp' : ∃ a, 0 < p a := by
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
      omega
    obtain ⟨a,ha⟩ := hp'
    exact (Real.rpow_pos_of_pos ha _).trans_le
      (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hp j) _) (Finset.mem_univ a))
  have hw' : ∑ a, star (w a)*w a = 1 := by
    simpa only [Complex.normSq_eq_conj_mul_self, Complex.star_def, Complex.ofReal_sum,
      Complex.ofReal_one] using congrArg Complex.ofReal hw
  have hphys := hL₀ i n hL w hw' hW
  have haux : (Real.log (∑ a, p a^α))/(1-α) ≤
      ((1+1/α)/12+ε)*Real.log ((i+n : ℕ) : ℝ) := by
    rw [div_eq_inv_mul]
    unfold criticalPhysicalCutRenyi at hphys
    generalize_proofs hP at hphys
    have heq : criticalReducedDensity (m:=i) (n:=n) (Equiv.refl _) w = M*Mᴴ :=
      criticalFolding_density_eq_prefixGram i n w
    revert hP hphys
    rw [heq]
    intro hP hphys
    exact hphys
  refine ⟨T,hT.trans_eq hS,?_⟩
  rw [show (criticalFoldingCutAt w i hi)=M from rfl,herr]
  refine (criticalFolding_schmidt_tail_le p hp S (by omega)
    (fun a ha b hb => horder _ (Finset.mem_univ _) ha _ hb) hα hα₁ hz).trans ?_
  rw [hS]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (sub_le_sub_right haux _) (div_nonneg (sub_nonneg.mpr hα₁.le) hα.le))

end CornerActualScan
end IsingInAField
