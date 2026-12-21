import IsingInAField.CriticalPrefixCrossRemainder
import IsingInAField.CriticalHilbertExponentialCount
import IsingInAField.CriticalSingularSubmatrix

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- The nonnegative Gram-tail count for the physical prefix cross
matrix is zero above one, because it is an orthogonal submatrix. -/
theorem criticalPrefixCross_count_one (m n : ℕ) (h : 0 < m+n) :
    (criticalSingularHigh (criticalReorderedPhaseCross (Equiv.refl (Fin (m+n)))) 1).card = 0 := by
  let O := criticalPhaseMatrix (m+n) true
  let f : Fin m ↪ Fin (m+n) := Fin.castAddEmb n
  let g : Fin n ↪ Fin (m+n) := Fin.natAddEmb m
  have he : criticalReorderedPhaseCross (Equiv.refl (Fin (m+n))) = O.submatrix f g := rfl
  have hG : criticalRightGram O = 1 := by
    unfold criticalRightGram
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact criticalPhaseMatrix_orthogonal (m+n) h true
  have hr : (criticalRightGram O).charpoly.roots = Finset.univ.val.map (fun _ : Fin (m+n) => (1 : ℝ)) := by
    apply criticalOrthogonal_charpoly_roots (U := 1) (by simp) (by simp)
    rw [hG]
    simp [Matrix.diagonal_one]
  have ho : (criticalSingularHigh O 1).card = 0 := by
    rw [criticalSingularHigh_card_eq_gram_roots _ zero_le_one, hr, Multiset.filter_map]
    simp [Function.comp_def,Multiset.filter_eq_nil]
  rw [he]
  exact Nat.eq_zero_of_le_zero ((criticalSingularHigh_submatrix O f g zero_le_one).trans (le_of_eq ho))

/-- The actual prefix remainder after removing both floor(m/2) corners,
where m is the shorter side, including the potentially exceptional m=0,1. -/
noncomputable def criticalPrefixRemainder (m n : ℕ) (hmn : m ≤ n) :
    Matrix (Fin m) (Fin n) ℝ :=
  criticalReorderedPhaseCross (Equiv.refl (Fin (m+n))) -
    criticalPrefixHilbertCore (show 2*(m/2) ≤ m by omega) (show 2*(m/2) ≤ n by omega)

theorem criticalPrefixRemainder_count_cutoff {m n : ℕ} (hmn : m ≤ n) (h : 0 < m+n) :
    (criticalSingularHigh (criticalPrefixRemainder m n hmn) (1+8/Real.pi)).card = 0 := by
  let C := criticalReorderedPhaseCross (Equiv.refl (Fin (m+n)))
  let H := criticalPrefixHilbertCore (show 2*(m/2) ≤ m by omega) (show 2*(m/2) ≤ n by omega)
  have hπ : 0 ≤ 8/Real.pi := by positivity
  have hh : (criticalSingularHigh H (8/Real.pi)).card = 0 := by
    rw [criticalPrefixHilbertCore_count _ _ hπ]
    by_cases hk : m/2=0
    · have hs : (Finset.univ.filter (fun i => 8/Real.pi <
          criticalHilbertEigenvalue (m/2) i)).card = 0 := by
        apply Finset.card_eq_zero.mpr
        ext i
        have hi := i.isLt
        omega
      rw [hs,mul_zero]
    · have h := criticalHilbertCorner_exponential_count hk 0
      have hv : (Finset.univ.filter (fun i => 8/Real.pi <
          criticalHilbertEigenvalue (m/2) i)).card = 0 := by
        apply Nat.eq_zero_of_le_zero
        simpa [criticalHilbertEigenvalue] using h
      rw [hv,mul_zero]
  have hneg : (criticalSingularHigh (-H) (8/Real.pi)).card = 0 := by
    rw [← neg_one_smul ℝ H,criticalSingularHigh_smul H (show (-1:ℝ)≠0 by norm_num) hπ]
    simpa using hh
  have hS := criticalSingular_sum_count C (-H) zero_le_one hπ
  apply Nat.eq_zero_of_le_zero
  simpa [C,criticalPrefixRemainder,sub_eq_add_neg,criticalPrefixCross_count_one m n h,hneg] using hS

/-- A zero-width or one-site shorter side can have at most zero or
one nonzero singular values, even in the longer side's padded spectrum. -/
theorem criticalPrefixRemainder_count_le_shorter {m n : ℕ} (hmn : m ≤ n)
    {t : ℝ} (ht : 0 ≤ t) :
    (criticalSingularHigh (criticalPrefixRemainder m n hmn) t).card ≤ m := by
  let A := criticalPrefixRemainder m n hmn
  have h := criticalSingularHigh_card_le_rank_of_frobenius A A ht (by simp; positivity)
  exact h.trans (by simpa using Matrix.rank_le_card_height A)

theorem criticalPrefixRemainder_empty (n : ℕ) (j : Fin n) :
    criticalRightSingularValue (criticalPrefixRemainder 0 n (Nat.zero_le n)) j = 0 := by
  apply le_antisymm _ (Real.sqrt_nonneg _)
  by_contra! h
  have hi := (criticalSingularHigh_mem _ _ _).mpr h
  have hp := Finset.card_pos.mpr ⟨j,hi⟩
  have h0 := criticalPrefixRemainder_count_le_shorter (Nat.zero_le n) (t := 0) le_rfl
  omega

theorem criticalPrefixRemainder_one_padded {n : ℕ} (hn : 1 ≤ n) :
    (criticalSingularHigh (criticalPrefixRemainder 1 n hn) 0).card ≤ 1 :=
  criticalPrefixRemainder_count_le_shorter hn le_rfl

private theorem criticalPrefixSorted_rank_le_count {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (e : Equiv.Perm (Fin n))
    (ha : Antitone (criticalRightSingularValue A ∘ e)) (r : Fin n)
    {t : ℝ} (ht : t < criticalRightSingularValue A (e r)) :
    r.val+1 ≤ (criticalSingularHigh A t).card := by
  classical
  let f := (Fin.castLEEmb (Nat.succ_le_of_lt r.isLt)).trans e.toEmbedding
  have hs : Finset.univ.map f ⊆ criticalSingularHigh A t := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hi
    apply (criticalSingularHigh_mem A t _).mpr
    exact ht.trans_le (ha (show Fin.castLE (Nat.succ_le_of_lt r.isLt) j ≤ r by
      change j.val ≤ r.val
      omega))
  simpa only [Finset.card_map,Finset.card_univ,Fintype.card_fin] using Finset.card_le_card hs

/-- The prefix half of Eq. (rem). No bound on aspect ratio is assumed;
all padded Gram modes are included and j=r+1 is the paper's rank. -/
theorem criticalPrefixRemainder_sorted (N : ℕ) (hN : 0 < N) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {m n : ℕ} (hmn : m ≤ n) (e : Equiv.Perm (Fin n)),
        Antitone (criticalRightSingularValue (criticalPrefixRemainder m n hmn) ∘ e) →
        ∀ r : Fin n,
          criticalRightSingularValue (criticalPrefixRemainder m n hmn) (e r) ≤
            D/((r.val : ℝ)+1)^N := by
  let B := 2+8/Real.pi
  let η := 1/(N : ℝ)
  have hNℝ : 0 < (N : ℝ) := by exact_mod_cast hN
  have hη : 0 < η := by unfold η; positivity
  have hB : 2 ≤ B := by
    unfold B
    have hπ : 0 ≤ 8/Real.pi := by positivity
    linarith
  obtain ⟨C,hC,hcount⟩ := criticalPrefixCross_remainder_power hη
  let D := B*max 1 (C^N)
  refine ⟨D,by unfold D; positivity,?_⟩
  intro m n hmn e he r
  let A := criticalPrefixRemainder m n hmn
  let v := criticalRightSingularValue A (e r)
  let j : ℝ := (r.val : ℝ)+1
  have hj : 0 < j := by unfold j; positivity
  have hpos : 0 < m+n := by have := r.isLt; omega
  have hcap : v ≤ 1+8/Real.pi := by
    by_cases hcontra : (1+8/Real.pi) < v
    · have hm := (criticalSingularHigh_mem A _ (e r)).mpr hcontra
      have hpos' := Finset.card_pos.mpr ⟨_,hm⟩
      have hzero := criticalPrefixRemainder_count_cutoff hmn hpos
      change (criticalSingularHigh A (1+8/Real.pi)).card = 0 at hzero
      omega
    · exact le_of_not_gt hcontra
  change v ≤ D/j^N
  by_cases hv : 0 < v
  · by_cases h₂ : 2 ≤ m
    · let t := min 1 (v/2)
      have ht : 0 < t := lt_min (by norm_num) (by positivity)
      have ht₁ : t ≤ 1 := min_le_left _ _
      have htv : t < v := (min_le_right _ _).trans_lt (by linarith)
      have hjC : j ≤ C*t^(-η) := by
        have h₀ := criticalPrefixSorted_rank_le_count A e he r htv
        have h₀' : j ≤ ((criticalSingularHigh A t).card : ℝ) := by
          dsimp [j]
          exact_mod_cast h₀
        exact h₀'.trans (hcount h₂ hmn ht ht₁)
      have hpow : (t^(-η))^N = t⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le,
          show (-η)*(N : ℝ) = -1 by unfold η; field_simp,
          Real.rpow_neg_one]
      have hjCN := pow_le_pow_left₀ hj.le hjC N
      rw [mul_pow,hpow,← div_eq_mul_inv] at hjCN
      have htCN : t*j^N ≤ C^N := by
        simpa [mul_comm] using (le_div_iff₀ ht).mp hjCN
      have hvBt : v ≤ B*t := by
        by_cases hs : v/2 ≤ 1
        · unfold t
          rw [min_eq_right hs]
          nlinarith [mul_nonneg (sub_nonneg.mpr hB) (show 0 ≤ v/2 by positivity)]
        · unfold t
          rw [min_eq_left (le_of_not_ge hs),mul_one]
          unfold B
          linarith
      apply (le_div_iff₀ (pow_pos hj _)).mpr
      calc
        v*j^N ≤ (B*t)*j^N := mul_le_mul_of_nonneg_right hvBt (by positivity)
        _ = B*(t*j^N) := by ring
        _ ≤ D := mul_le_mul_of_nonneg_left (htCN.trans (le_max_right _ _))
          (le_trans (by norm_num) hB)
    · have hr := criticalPrefixSorted_rank_le_count A e he r hv
      have h₀ := criticalPrefixRemainder_count_le_shorter hmn (t := 0) le_rfl
      change (criticalSingularHigh A 0).card ≤ m at h₀
      have hj₁ : j = 1 := by
        have hrr : r.val = 0 := by omega
        simp [j,hrr]
      rw [hj₁,one_pow,div_one]
      have hDB : B ≤ D := by
        unfold D
        simpa using mul_le_mul_of_nonneg_left (le_max_left 1 (C^N)) (le_trans (by norm_num) hB)
      exact hcap.trans ((show 1+8/Real.pi ≤ B by unfold B; linarith).trans hDB)
  · exact (le_of_not_gt hv).trans (by unfold D; positivity)

end CornerActualScan
end IsingInAField
