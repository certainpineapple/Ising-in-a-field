import IsingInAField.CriticalSingularUniformPower
import IsingInAField.CriticalSingularBlockCount
import IsingInAField.CriticalSingularRankApproximation

open Matrix

namespace IsingInAField
namespace CornerActualScan

variable {ν : Type*} {ι κ ι' κ' : ν → Type*}
  [∀ n, Fintype (ι n)] [∀ n, Fintype (κ n)] [∀ n, DecidableEq (κ n)]
  [∀ n, Fintype (ι' n)] [∀ n, Fintype (κ' n)] [∀ n, DecidableEq (κ' n)]

theorem CriticalSingularHasPowerBound.reindex {η : ℝ} {A : ∀ n, Matrix (ι n) (κ n) ℝ}
    (hA : CriticalSingularHasPowerBound η A)
    (i : ∀ n, ι n ≃ ι' n) (j : ∀ n, κ n ≃ κ' n) :
    CriticalSingularHasPowerBound η (fun n => Matrix.reindex (i n) (j n) (A n)) := by
  obtain ⟨C,hC,hA⟩ := hA
  refine ⟨C,hC,fun n t ht ht₁ => ?_⟩
  rw [criticalSingularHigh_reindex _ _ _ ht.le]
  exact hA n t ht ht₁

theorem CriticalSingularHasPowerBound.zero (η : ℝ) :
    CriticalSingularHasPowerBound η (fun n => (0 : Matrix (ι n) (κ n) ℝ)) := by
  refine ⟨0,by norm_num,fun n t ht ht₁ => ?_⟩
  have h := criticalSingularHigh_card_le_rank_of_frobenius
    (0 : Matrix (ι n) (κ n) ℝ) 0 ht.le (by simp; positivity)
  simpa using h

theorem CriticalSingularHasPowerBound.sum {μ : Type*} {η : ℝ} (s : Finset μ)
    {A : μ → ∀ n, Matrix (ι n) (κ n) ℝ}
    (hA : ∀ a ∈ s, CriticalSingularHasPowerBound η (A a)) :
    CriticalSingularHasPowerBound η (fun n => ∑ a ∈ s, A a n) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (CriticalSingularHasPowerBound.zero (ι := ι) (κ := κ) η)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hA a (Finset.mem_insert_self _ _)).add (ih (fun b hb => hA b (Finset.mem_insert_of_mem hb)))

theorem CriticalSingularHasPowerBound.of_geometric_positive {η C q : ℝ}
    (hη : 0 < η) (hC : 0 < C) (hq : 0 < q) (hq₁ : q < 1)
    {D P : ℕ} {A : ∀ n, Matrix (ι n) (κ n) ℝ}
    (hA : ∀ n d, (criticalSingularHigh (A n) (C*q^d)).card ≤ D*(d+1)^P) :
    CriticalSingularHasPowerBound η A := by
  apply CriticalSingularHasPowerBound.of_geometric hη (le_max_left 1 C) hq hq₁
  intro n d
  have hh : C*q^d ≤ max 1 C*q^d :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hq.le _)
  exact (Finset.card_le_card (show criticalSingularHigh (A n) (max 1 C*q^d) ⊆
    criticalSingularHigh (A n) (C*q^d) from fun i hi =>
      (criticalSingularHigh_mem _ _ _).mpr
        (hh.trans_lt ((criticalSingularHigh_mem _ _ _).mp hi)))).trans (hA n d)

end CornerActualScan
end IsingInAField
