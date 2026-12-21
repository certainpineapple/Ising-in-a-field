import IsingInAField.CornerScanPlan

namespace IsingInAField

private theorem cornerBottomCut_apply (N i : ℕ) :
    cornerBottomCut N i = if i < N then 0 else i-(N-1) := by
  change (if i < N then 0 else 0 + (i-(N-1))) = _
  simp

theorem cornerBottomCut_valid {N : ℕ} (hN : 0 < N) : IsCornerCut (cornerBottomCut N) := by
  constructor
  · intro i
    rw [cornerBottomCut_apply]
    unfold cornerLayerWidth
    split <;> omega
  · intro i
    simp only [cornerBottomCut_apply]
    split_ifs <;> omega

private theorem cornerFiniteScan_step_bounds {N : ℕ} {a c : ℕ → ℕ}
    (h : CornerFiniteMove N a c) (i : Fin N) : a i.val ≤ c i.val ∧ c i.val ≤ a i.val+1 := by
  obtain ⟨_,_,j,_,hs,hu⟩ := h
  by_cases he : i.val = j
  · rw [he, hs]
    omega
  · rw [hu i.val i.isLt he]
    omega

private theorem scanCut_valid {N m : ℕ} {p : Fin (m+1) → ℕ → ℕ} (hN : 0 < N)
    (h₀ : p 0 = cornerBottomCut N) (hstep : ∀ t : Fin m, CornerFiniteMove N (p t.castSucc) (p t.succ))
    (t : Fin (m+1)) : IsCornerCut (p t) := by
  refine Fin.cases ?_ (fun k => ?_) t
  · rw [h₀]
    exact cornerBottomCut_valid hN
  · exact (hstep k).2.1

private theorem scanCut_covers {N m : ℕ} {p : Fin (m+1) → ℕ → ℕ}
    (h₀ : p 0 = cornerBottomCut N) (h₁ : p (Fin.last m) = cornerLeftCut N)
    (hstep : ∀ t : Fin m, CornerFiniteMove N (p t.castSucc) (p t.succ)) (i : Fin N) :
    ∀ b < cornerLayerWidth i.val, ∃ t, p t i.val = b := by
  have hfirst : p 0 i.val = 0 := by simp [h₀, cornerBottomCut_apply, i.isLt]
  have hlast : p (Fin.last m) i.val = 2*i.val := by
    simp [h₁, cornerLeftCut, cornerReflectScan, cornerBottomCut_apply, i.isLt]
  have hreach (k : ℕ) : ∀ hk : k < m+1, ∀ b ≤ p ⟨k,hk⟩ i.val, ∃ t, p t i.val = b := by
    induction k with
    | zero =>
      intro hk b hb
      change b ≤ p 0 i.val at hb
      exact ⟨0, by omega⟩
    | succ k ih =>
      intro hk b hb
      let t : Fin m := ⟨k,by omega⟩
      have h := cornerFiniteScan_step_bounds (hstep t) i
      change b ≤ p t.succ i.val at hb
      by_cases hprev : b ≤ p t.castSucc i.val
      · exact ih _ b hprev
      · exact ⟨t.succ, by omega⟩
  intro b hb
  exact hreach m (by omega) b (by change b ≤ p (Fin.last m) i.val; rw [hlast]; exact Nat.lt_succ_iff.mp hb)

/-- The actual finite scan visits all sites monotonically. In particular
its labels satisfy the hypotheses of the spin-history equivalence. -/
theorem exists_cornerFiniteScan_complete (N : ℕ) (hN : 0 < N) :
    ∃ (m : ℕ) (p : Fin (m+1) → ℕ → ℕ),
      p 0 = cornerBottomCut N ∧ p (Fin.last m) = cornerLeftCut N ∧
      (∀ t : Fin m, CornerFiniteMove N (p t.castSucc) (p t.succ)) ∧
      (∀ t, IsCornerCut (p t)) ∧
      (∀ i : Fin N, Monotone (fun t => p t i.val)) ∧
      (∀ i : Fin N, ∀ b < cornerLayerWidth i.val, ∃ t, p t i.val = b) := by
  obtain ⟨m,p,h₀,h₁,hs⟩ := exists_cornerFiniteScan N hN
  refine ⟨m,p,h₀,h₁,hs,scanCut_valid hN h₀ hs,?_,scanCut_covers h₀ h₁ hs⟩
  intro i
  exact Fin.monotone_iff_le_succ.mpr fun t => (cornerFiniteScan_step_bounds (hs t) i).1

end IsingInAField
