import IsingInAField.CriticalEqualArcRemainderPower
import IsingInAField.CriticalHilbertExponentialCount

open Matrix

namespace IsingInAField
namespace CornerActualScan

/-- Orthogonality bounds every singular value of the physical cross block by one. -/
theorem criticalEqualArcCross_count_one (m n : ℕ) (h : 0 < m*n) :
    (criticalSingularHigh (criticalEqualArcCross m n) 1).card = 0 := by
  let L := m*n+m*n
  let O := criticalPhaseMatrix L true
  let p : Fin m × Fin n ≃ Fin (m*n) := finProdFinEquiv
  let E := criticalEqualArcOldOrder m n
  let f := (p.toEmbedding.trans (Fin.castAddEmb (m*n))).trans E.toEmbedding
  let g := (p.toEmbedding.trans (Fin.natAddEmb (m*n))).trans E.toEmbedding
  have he : criticalEqualArcCross m n = O.submatrix f g := rfl
  have hG : criticalRightGram O = 1 := by
    unfold criticalRightGram
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact criticalPhaseMatrix_orthogonal L (by dsimp [L]; omega) true
  have hroots : (criticalRightGram O).charpoly.roots = Finset.univ.val.map (fun _ : Fin L => (1 : ℝ)) := by
    apply criticalOrthogonal_charpoly_roots (U := 1) (by simp) (by simp)
    rw [hG]
    simp [Matrix.diagonal_one]
  have ho : (criticalSingularHigh O 1).card = 0 := by
    rw [criticalSingularHigh_card_eq_gram_roots _ zero_le_one, hroots, Multiset.filter_map]
    simp [Function.comp_def,Multiset.filter_eq_nil]
  rw [he]
  exact Nat.eq_zero_of_le_zero ((criticalSingularHigh_submatrix O f g zero_le_one).trans (le_of_eq ho))

/-- Uniform operator cutoff for the physical remainder, including the
single-site arcs whose Hilbert cores have size zero. -/
theorem criticalEqualArcRemainder_count_cutoff (m n : ℕ) (h : 0 < m*n) :
    (criticalSingularHigh (criticalEqualArcCross m n -
      criticalEqualArcHilbertCore m n (n/2) (show 2*(n/2) ≤ n by omega))
      (1+8/Real.pi)).card = 0 := by
  let C := criticalEqualArcCross m n
  let H := criticalEqualArcHilbertCore m n (n/2) (show 2*(n/2) ≤ n by omega)
  have hπ : 0 ≤ 8/Real.pi := by positivity
  have hh : (criticalSingularHigh H (8/Real.pi)).card = 0 := by
    rw [criticalEqualArcHilbertCore_count _ _ _ _ hπ]
    by_cases hn : n/2=0
    · have hs : (Finset.univ.filter (fun i => 8/Real.pi <
          criticalHilbertEigenvalue (n/2) i)).card = 0 := by
        apply Finset.card_eq_zero.mpr
        ext i
        have hi := i.isLt
        omega
      rw [hs,mul_zero]
    · have h := criticalHilbertCorner_exponential_count hn 0
      have hv : (Finset.univ.filter (fun i => 8/Real.pi <
          criticalHilbertEigenvalue (n/2) i)).card = 0 := by
        apply Nat.eq_zero_of_le_zero
        simpa [criticalHilbertEigenvalue] using h
      rw [hv,mul_zero]
  have hneg : (criticalSingularHigh (-H) (8/Real.pi)).card = 0 := by
    rw [← neg_one_smul ℝ H,criticalSingularHigh_smul H (show (-1:ℝ)≠0 by norm_num) hπ]
    simpa using hh
  have hS := criticalSingular_sum_count C (-H) zero_le_one hπ
  apply Nat.eq_zero_of_le_zero
  simpa [C,sub_eq_add_neg,criticalEqualArcCross_count_one m n h,hneg] using hS

private theorem criticalSorted_mode_rank_le_count {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix κ κ ℝ) (e : Fin (Fintype.card κ) ≃ κ)
    (ha : Antitone (criticalRightSingularValue A ∘ e)) (r : Fin (Fintype.card κ))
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

/-- The actual alternating-arc remainder obeys Eq. (rem): for each
positive integer N and fixed m, the j-th singular value is at most
C_{N,m}/j^N, uniformly over positive arc lengths n. The Fin rank is
zero-based and hence j=r+1. -/
theorem criticalEqualArcRemainder_sorted (N m : ℕ) (hN : 0 < N) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (n : ℕ),
      let A := criticalEqualArcCross m n -
        criticalEqualArcHilbertCore m n (n/2) (show 2*(n/2) ≤ n by omega)
      ∀ (e : Fin (Fintype.card (Fin m × Fin n)) ≃ Fin m × Fin n),
        Antitone (criticalRightSingularValue A ∘ e) →
        ∀ r : Fin (Fintype.card (Fin m × Fin n)),
          criticalRightSingularValue A (e r) ≤ D/((r.val : ℝ)+1)^N := by
  let B := 2+8/Real.pi
  let η := 1/(N : ℝ)
  have hNℝ : 0 < (N : ℝ) := by exact_mod_cast hN
  have hη : 0 < η := by unfold η; positivity
  have hB : 2 ≤ B := by
    unfold B
    have hπ : 0 ≤ 8/Real.pi := by positivity
    linarith
  obtain ⟨C,hC,hcount⟩ := criticalEqualArcCross_remainder_power hη m
  let D := B*max ((m : ℝ)^N) (C^N)
  refine ⟨D,by unfold D; positivity,?_⟩
  intro n A e he r
  let v := criticalRightSingularValue A (e r)
  let j : ℝ := (r.val : ℝ)+1
  have hj : 0 < j := by unfold j; positivity
  have hpro : 0 < m*n := by
    have hh : r.val < m*n := by simpa using r.isLt
    omega
  have hcap : v ≤ 1+8/Real.pi := by
    by_cases hcontra : (1+8/Real.pi) < v
    · have hm := (criticalSingularHigh_mem A _ (e r)).mpr hcontra
      have hpos := Finset.card_pos.mpr ⟨_,hm⟩
      have hzero := criticalEqualArcRemainder_count_cutoff m n hpro
      change (criticalSingularHigh A (1+8/Real.pi)).card = 0 at hzero
      omega
    · exact le_of_not_gt hcontra
  change v ≤ D/j^N
  by_cases h₂ : 2 ≤ n
  · by_cases hv : 0 < v
    · let t := min 1 (v/2)
      have ht : 0 < t := lt_min (by norm_num) (by positivity)
      have ht₁ : t ≤ 1 := min_le_left _ _
      have htv : t < v := (min_le_right _ _).trans_lt (by linarith)
      have hjC : j ≤ C*t^(-η) := by
        have h₀ := criticalSorted_mode_rank_le_count A e he r htv
        have h₀' : j ≤ ((criticalSingularHigh A t).card : ℝ) := by
          dsimp [j]
          exact_mod_cast h₀
        exact h₀'.trans (hcount ⟨n,h₂⟩ t ht ht₁)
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
    · exact (le_of_not_gt hv).trans (by unfold D; positivity)
  · have hn₀ : n ≠ 0 := fun hz => by simp [hz] at hpro
    have hn : n=1 := by omega
    have hjm : j ≤ (m : ℝ) := by
      have hh : r.val+1 ≤ m := by simpa [hn] using Nat.succ_le_of_lt r.isLt
      dsimp [j]
      exact_mod_cast hh
    have hvB : v ≤ B := by unfold B; linarith
    apply (le_div_iff₀ (pow_pos hj _)).mpr
    calc
      v*j^N ≤ B*j^N := mul_le_mul_of_nonneg_right hvB (by positivity)
      _ ≤ D := mul_le_mul_of_nonneg_left
        ((pow_le_pow_left₀ hj.le hjm N).trans (le_max_left _ _)) (le_trans (by norm_num) hB)

end CornerActualScan
end IsingInAField
