import IsingInAField.CriticalCutSignedCount
import IsingInAField.CriticalModeRenyiDifference

open Matrix Filter Set
open scoped Topology

namespace IsingInAField
namespace CornerActualScan

/-- Two orders selecting the same subset of original sites differ on
the physical cross block only by permutations inside its two sides. -/
theorem criticalCutSameSubset_count {p q : ℕ} (σ τ : Equiv.Perm (Fin (p+q)))
    (h : ∀ x, criticalCutSitePredicate τ x ↔ criticalCutSitePredicate σ x)
    {t : ℝ} (ht : 0 ≤ t) :
    (criticalSingularHigh (criticalReorderedPhaseCross τ) t).card =
      (criticalSingularHigh (criticalReorderedPhaseCross σ) t).card := by
  let P (i : Fin p) := σ (τ.symm (Fin.castAdd q i))
  let Q (j : Fin q) := σ (τ.symm (Fin.natAdd p j))
  have hP (i : Fin p) : (P i).val < p := by
    have hp : criticalCutSitePredicate τ (τ.symm (Fin.castAdd q i)) := by
      simp [criticalCutSitePredicate]
    exact (h _).mp hp
  have hQ (j : Fin q) : p ≤ (Q j).val := by
    have hq : ¬ criticalCutSitePredicate τ (τ.symm (Fin.natAdd p j)) := by
      simp [criticalCutSitePredicate]
    exact Nat.le_of_not_gt (fun hq' => hq ((h _).mpr hq'))
  let f (i : Fin p) : Fin p := ⟨(P i).val,hP i⟩
  let g (j : Fin q) : Fin q := ⟨(Q j).val-p,by have := (Q j).isLt; have := hQ j; omega⟩
  have hf (i : Fin p) : Fin.castAdd q (f i)=P i := Fin.ext rfl
  have hg (j : Fin q) : Fin.natAdd p (g j)=Q j := by
    apply Fin.ext
    change p+((Q j).val-p)=(Q j).val
    have := hQ j
    omega
  have hf' : Function.Injective f := by
    intro i j hij
    have hij' : P i=P j := by rw [← hf,← hf,hij]
    exact (Fin.castAddEmb q).injective (τ.symm.injective (σ.injective hij'))
  have hg' : Function.Injective g := by
    intro i j hij
    have hij' : Q i=Q j := by rw [← hg,← hg,hij]
    exact (Fin.natAddEmb p).injective (τ.symm.injective (σ.injective hij'))
  let e := Equiv.ofBijective f ⟨hf',Finite.surjective_of_injective hf'⟩
  let e' := Equiv.ofBijective g ⟨hg',Finite.surjective_of_injective hg'⟩
  have hM : criticalReorderedPhaseCross τ = Matrix.reindex e.symm e'.symm (criticalReorderedPhaseCross σ) := by
    ext i j
    change criticalPhaseMatrix (p+q) true (τ.symm (Fin.castAdd q i)) (τ.symm (Fin.natAdd p j)) =
      criticalPhaseMatrix (p+q) true (σ.symm (Fin.castAdd q (f i))) (σ.symm (Fin.natAdd p (g j)))
    rw [hf,hg]
    simp [P,Q]
  rw [hM,criticalSingularHigh_reindex _ _ _ ht]

/-- Equal physical positive-threshold counts give the same Rényi
mode sum. This allows arbitrary independent within-cut permutations
as well as the two signed site translations. -/
theorem criticalCutCanonical_renyi_eq_of_counts {α : ℝ} (hα : 0 < α) {p q : ℕ}
    (hL : 0 < p+q) (σ τ : Equiv.Perm (Fin (p+q)))
    (hc : ∀ t ≥ (0 : ℝ),
      (criticalSingularHigh (criticalReorderedPhaseCross τ) t).card =
      (criticalSingularHigh (criticalReorderedPhaseCross σ) t).card) :
    (∑ i, criticalCrossRenyi α (criticalPhysicalCrossModes τ i)) =
      ∑ i, criticalCrossRenyi α (criticalPhysicalCrossModes σ i) := by
  let s := criticalPhysicalCrossModes τ
  let v := criticalPhysicalCrossModes σ
  have hs (i : Fin p) : s i ∈ Icc (0 : ℝ) 1 := criticalPhysicalCrossModes_mem hL _ i
  have hv (i : Fin p) : v i ∈ Icc (0 : ℝ) 1 := criticalPhysicalCrossModes_mem hL _ i
  have he (t : ℝ) (ht : 0 ≤ t) : criticalModeCount s t = criticalModeCount v t := by
    unfold criticalModeCount s v
    rw [criticalPhysicalCrossModes_count _ ht,criticalPhysicalCrossModes_count _ ht,hc t ht]
  have ha : 0 ≤ min α 1/2 := by have := lt_min hα zero_lt_one; positivity
  have hlim := critical_mode_renyi_difference hα (fun _ : ℕ => s) (fun _ : ℕ => v)
    (fun _ => hs) (fun _ => hv) (fun _ => 1) (by simp) (fun t ht => by
      change Tendsto (fun _ : ℕ => (criticalModeCount s t-criticalModeCount v t)/1) atTop (𝓝 0)
      rw [he t ht.1.le,sub_self,zero_div]
      exact tendsto_const_nhds)
    ⟨2*(p : ℝ),by positivity, Filter.Eventually.of_forall (fun _ t ht => by
      rw [div_one,div_one]
      have hp (u : Fin p → ℝ) : criticalModeCount u t ≤ p := by
        unfold criticalModeCount
        exact_mod_cast (by simpa using Finset.card_filter_le Finset.univ (fun i => t < u i) :
          (Finset.univ.filter (fun i => t < u i)).card ≤ p)
      refine (add_le_add (hp s) (hp v)).trans ?_
      rw [← two_mul]
      exact le_mul_of_one_le_right (by positivity)
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2.le (neg_nonpos.mpr ha)))⟩
  simp only [div_one] at hlim
  exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- Any order with the translated selected set agrees with the canonical
order at the level of the physical entropy mode sum. -/
theorem criticalCutCyclic_renyi_invariant {α : ℝ} (hα : 0 < α) {p q : ℕ}
    (σ τ : Equiv.Perm (Fin (p+q))) (k : Fin (p+q))
    (h : ∀ x, criticalCutSitePredicate τ x ↔
      criticalCutSitePredicate ((criticalCutCyclicShift k).symm.trans σ) x) :
    (∑ i, criticalCrossRenyi α (criticalPhysicalCrossModes τ i)) =
      ∑ i, criticalCrossRenyi α (criticalPhysicalCrossModes σ i) := by
  apply criticalCutCanonical_renyi_eq_of_counts hα (Nat.zero_lt_of_lt k.isLt)
  intro t ht
  exact (criticalCutSameSubset_count _ _ h ht).trans (criticalCutCyclic_count σ k ht)

end CornerActualScan
end IsingInAField
