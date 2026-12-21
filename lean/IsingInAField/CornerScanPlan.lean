import IsingInAField.CornerScanHistory

open Relation

namespace IsingInAField

private def normalizeCornerCut (N : ℕ) (a : ℕ → ℕ) (i : ℕ) : ℕ :=
  if i < N then a i else a (N-1) + (i-(N-1))

private theorem normalizeCornerCut_valid {N : ℕ} (hN : 0 < N) {a : ℕ → ℕ}
    (ha : IsCornerCut a) : IsCornerCut (normalizeCornerCut N a) := by
  have hlast := ha.1 (N-1)
  constructor
  · intro i
    by_cases hi : i < N
    · simpa [normalizeCornerCut, hi] using ha.1 i
    · simp only [normalizeCornerCut, hi, if_false]
      unfold cornerLayerWidth at hlast ⊢
      omega
  · intro i
    by_cases hi : i+1 < N
    · simpa [normalizeCornerCut, hi, (show i < N by omega)] using ha.2 i
    · by_cases hi' : i < N
      · have he : i = N-1 := by omega
        subst i
        simp only [normalizeCornerCut, if_pos (by omega : N-1 < N), if_neg hi]
        omega
      · simp only [normalizeCornerCut, if_neg hi', if_neg hi]
        omega

/-- A one-site move restricted to the N physical layers, with an admissible
cut on each side of the move. -/
def CornerFiniteMove (N : ℕ) (a c : ℕ → ℕ) : Prop :=
  IsCornerCut a ∧ IsCornerCut c ∧ ∃ i < N, c i = a i+1 ∧
    ∀ j < N, j ≠ i → c j = a j

private theorem CornerOneSiteMove.normalize {N i : ℕ} (hN : 0 < N) (hi : i < N)
    {a c : ℕ → ℕ} (h : CornerOneSiteMove a c i) :
    CornerFiniteMove N (normalizeCornerCut N a) (normalizeCornerCut N c) := by
  refine ⟨normalizeCornerCut_valid hN h.oldCut, normalizeCornerCut_valid hN h.newCut, i,hi,?_,?_⟩
  · simpa [normalizeCornerCut, hi] using h.step
  · intro j hj hji
    simpa [normalizeCornerCut, hj] using h.unchanged j hji

private theorem CornerFiniteMove.reflect {N : ℕ} {a c : ℕ → ℕ}
    (h : CornerFiniteMove N a c) : CornerFiniteMove N (cornerReflectScan c) (cornerReflectScan a) := by
  obtain ⟨ha,hc,i,hi,he,hu⟩ := h
  refine ⟨cornerReflectScan_valid _ hc,cornerReflectScan_valid _ ha,i,hi,?_,?_⟩
  · have hci := hc.1 i
    unfold cornerLayerWidth at hci
    unfold cornerReflectScan
    omega
  · intro j hj hji
    simp [cornerReflectScan, hu j hj hji]

private theorem cornerLowerRound_path {N : ℕ} (hN : 0 < N) {b k : ℕ}
    (hlo : b+1 ≤ k) (hhi : k ≤ N) :
    ReflTransGen (CornerFiniteMove N)
      (normalizeCornerCut N (cornerLowerScan b N))
      (normalizeCornerCut N (cornerLowerScan b k)) := by
  let P := fun k => ReflTransGen (CornerFiniteMove N)
    (normalizeCornerCut N (cornerLowerScan b N)) (normalizeCornerCut N (cornerLowerScan b k))
  have h (d : ℕ) (hd : b+1 ≤ N-d) : P (N-d) := by
    induction d with
    | zero => simpa [P] using (ReflTransGen.refl :
        ReflTransGen (CornerFiniteMove N) (normalizeCornerCut N (cornerLowerScan b N))
          (normalizeCornerCut N (cornerLowerScan b N)))
    | succ d ih =>
      have hEq : N-d = (N-(d+1))+1 := by omega
      have hp := ih (by omega)
      rw [hEq] at hp
      exact hp.tail ((cornerLowerScan_move b (N-(d+1)) (by omega)).normalize hN (by omega))
  simpa [Nat.sub_sub_self hhi, P] using h (N-k) (by rwa [Nat.sub_sub_self hhi])

private theorem normalize_lower_round_join (N b : ℕ) (hN : 0 < N) :
    normalizeCornerCut N (cornerLowerScan b (b+1)) =
      normalizeCornerCut N (cornerLowerScan (b+1) N) := by
  funext i
  unfold normalizeCornerCut
  split
  · exact cornerLowerScan_round_join N b ⟨i,by assumption⟩
  · rw [cornerLowerScan_round_join N b ⟨N-1,by omega⟩]

/-- The bottom cut extended past the corner. -/
def cornerBottomCut (N : ℕ) : ℕ → ℕ := normalizeCornerCut N (fun _ => 0)

/-- The left-column cut extended past the corner. -/
def cornerLeftCut (N : ℕ) : ℕ → ℕ := cornerReflectScan (cornerBottomCut N)

private theorem normalize_lower_zero (N : ℕ) (hN : 0 < N) :
    normalizeCornerCut N (cornerLowerScan 0 N) = cornerBottomCut N := by
  funext i
  unfold cornerBottomCut
  simp only [normalizeCornerCut]
  split
  · exact cornerLowerScan_bottom N ⟨i,by assumption⟩
  · rw [cornerLowerScan_bottom N ⟨N-1,by omega⟩]

private theorem normalize_lower_diagonal (N : ℕ) (hN : 0 < N) :
    normalizeCornerCut N (cornerLowerScan (N-1) N) = id := by
  funext i
  unfold normalizeCornerCut
  split
  · exact cornerLowerScan_diagonal N ⟨i,by assumption⟩
  · rw [cornerLowerScan_diagonal N ⟨N-1,by omega⟩]
    dsimp [id]
    omega

/-- The actual lower rounds concatenate from the bottom row to the
diagonal. Reflecting and reversing gives a legal path to the left row. -/
theorem cornerFiniteScan_path (N : ℕ) (hN : 0 < N) :
    ReflTransGen (CornerFiniteMove N) (cornerBottomCut N) (cornerLeftCut N) := by
  have hl : ∀ b < N, ReflTransGen (CornerFiniteMove N)
      (cornerBottomCut N) (normalizeCornerCut N (cornerLowerScan b N)) := by
    intro b
    induction b with
    | zero =>
      intro _
      rw [normalize_lower_zero N hN]
    | succ b ih =>
      intro hb
      rw [← normalize_lower_round_join N b hN]
      exact (ih (by omega)).trans (cornerLowerRound_path hN (k := b+1) le_rfl (by omega))
  have hlow := hl (N-1) (by omega)
  rw [normalize_lower_diagonal N hN] at hlow
  have hreflect {a c : ℕ → ℕ} (h : ReflTransGen (CornerFiniteMove N) a c) :
      ReflTransGen (CornerFiniteMove N) (cornerReflectScan c) (cornerReflectScan a) := by
    induction h with
    | refl => exact .refl
    | tail _ hstep ih => exact (ReflTransGen.single hstep.reflect).trans ih
  have hup := hreflect hlow
  rw [show cornerReflectScan id = id by funext i; unfold cornerReflectScan id; omega] at hup
  exact hlow.trans hup

private theorem reflTransGen_exists_fin_path {A : Type*} {r : A → A → Prop} {x y : A}
    (h : ReflTransGen r x y) :
    ∃ (m : ℕ) (p : Fin (m+1) → A), p 0 = x ∧ p (Fin.last m) = y ∧
      ∀ t : Fin m, r (p t.castSucc) (p t.succ) := by
  induction h with
  | refl => exact ⟨0,fun _ => x,rfl,rfl,fun t => Fin.elim0 t⟩
  | @tail b c _ hbc ih =>
    obtain ⟨m,p,hfirst,hlast,hsteps⟩ := ih
    refine ⟨m+1,Fin.snoc p c,?_,Fin.snoc_last _ _,?_⟩
    · change Fin.snoc (α := fun _ => A) p c ((0 : Fin (m+1)).castSucc) = x
      rw [Fin.snoc_castSucc, hfirst]
    · intro t
      refine Fin.lastCases ?_ (fun j => ?_) t
      · simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, hlast] using hbc
      · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
        exact hsteps j

/-- A finite chronological scan from the physical bottom row to the left
column, one valid site move at each step. -/
theorem exists_cornerFiniteScan (N : ℕ) (hN : 0 < N) :
    ∃ (m : ℕ) (p : Fin (m+1) → ℕ → ℕ),
      p 0 = cornerBottomCut N ∧ p (Fin.last m) = cornerLeftCut N ∧
      ∀ t : Fin m, CornerFiniteMove N (p t.castSucc) (p t.succ) :=
  reflTransGen_exists_fin_path (cornerFiniteScan_path N hN)

end IsingInAField
