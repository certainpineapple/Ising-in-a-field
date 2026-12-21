import IsingInAField.CornerScanGeometry
import Mathlib.Data.Fin.Basic

namespace IsingInAField

/-- A corner site in layer/index coordinates. -/
abbrev CornerScanSite (N : ℕ) := Σ i : Fin N, Fin (cornerLayerWidth i.val)

/-- Spin histories satisfying the equality constraints on unchanged bits
between consecutive cut states. -/
def CornerScanHistory {N m : ℕ}
    (a : Fin (m+1) → (i : Fin N) → Fin (cornerLayerWidth i.val)) :=
  {s : Fin (m+1) → Fin N → Bool //
    ∀ t : Fin m, ∀ i, a t.castSucc i = a t.succ i → s t.castSucc i = s t.succ i}

private theorem history_eq_of_same_site {N m : ℕ}
    {a : Fin (m+1) → (i : Fin N) → Fin (cornerLayerWidth i.val)}
    (hmono : ∀ i, Monotone (fun t => a t i))
    (s : CornerScanHistory a) {t u : Fin (m+1)} (i : Fin N)
    (h : a t i = a u i) : s.val t i = s.val u i := by
  have forward (t : Fin (m+1)) (k : ℕ) :
      ∀ hk : k < m+1, t.val ≤ k → a t i = a ⟨k,hk⟩ i → s.val t i = s.val ⟨k,hk⟩ i := by
    induction k with
    | zero =>
      intro hk ht _
      have ht' : t = ⟨0,hk⟩ := Fin.ext (by change t.val = 0; omega)
      rw [ht']
    | succ k ih =>
      intro hk ht he
      by_cases ht' : t.val = k+1
      · have hEq : t = ⟨k+1,hk⟩ := Fin.ext ht'
        rw [hEq]
      · have hkm : k < m := by omega
        let j : Fin m := ⟨k,hkm⟩
        have htj : t ≤ j.castSucc := by change t.val ≤ k; omega
        have hjj : j.castSucc ≤ j.succ := by change k ≤ k+1; omega
        have hj : a t i = a j.castSucc i :=
          le_antisymm (hmono i htj) ((hmono i hjj).trans_eq he.symm)
        have hstep : a j.castSucc i = a j.succ i := hj.symm.trans he
        exact (ih _ htj hj).trans (s.property j i hstep)
  rcases le_total t u with htu | hut
  · exact forward t u.val u.isLt htu h
  · exact (forward u t.val t.isLt hut h.symm).symm

/-- Monotone scans visiting every site give a bijection between all
unchanged-bit-compatible histories and actual assignments of one spin
per corner site. The evaluation at each time is explicit. -/
noncomputable def cornerScanHistoryEquiv {N m : ℕ}
    (a : Fin (m+1) → (i : Fin N) → Fin (cornerLayerWidth i.val))
    (hmono : ∀ i, Monotone (fun t => a t i))
    (hcover : ∀ i b, ∃ t, a t i = b) : (CornerScanSite N → Bool) ≃ CornerScanHistory a where
  toFun σ := ⟨fun t i => σ ⟨i,a t i⟩, fun t i h => congrArg (fun b => σ ⟨i,b⟩) h⟩
  invFun s v := s.val (Classical.choose (hcover v.1 v.2)) v.1
  left_inv σ := by
    funext v
    obtain ⟨i,b⟩ := v
    change σ ⟨i,a (Classical.choose (hcover i b)) i⟩ = σ ⟨i,b⟩
    rw [Classical.choose_spec (hcover i b)]
  right_inv s := by
    apply Subtype.ext
    funext t i
    change s.val (Classical.choose (hcover i (a t i))) i = s.val t i
    exact history_eq_of_same_site hmono s i (Classical.choose_spec (hcover i (a t i)))

@[simp] theorem cornerScanHistoryEquiv_apply {N m : ℕ}
    (a : Fin (m+1) → (i : Fin N) → Fin (cornerLayerWidth i.val))
    (hmono : ∀ i, Monotone (fun t => a t i))
    (hcover : ∀ i b, ∃ t, a t i = b) (σ : CornerScanSite N → Bool) (t : Fin (m+1)) (i : Fin N) :
    (cornerScanHistoryEquiv a hmono hcover σ).val t i = σ ⟨i,a t i⟩ := rfl

/-- Adjacent layers of scan history admit only a unique global assignment
once all sites have appeared, which is the no-overcounting step for the
contraction of the scan matrices. -/
theorem existsUnique_cornerScanAssignment {N m : ℕ}
    {a : Fin (m+1) → (i : Fin N) → Fin (cornerLayerWidth i.val)}
    (hmono : ∀ i, Monotone (fun t => a t i))
    (hcover : ∀ i b, ∃ t, a t i = b) (s : CornerScanHistory a) :
    ∃! σ : CornerScanSite N → Bool, ∀ t i, σ ⟨i,a t i⟩ = s.val t i := by
  let e := cornerScanHistoryEquiv a hmono hcover
  refine ⟨e.symm s, ?_, ?_⟩
  · intro t i
    exact congr_fun (congr_fun (congrArg Subtype.val (e.apply_symm_apply s)) t) i
  · intro σ h
    apply e.injective
    rw [e.apply_symm_apply s]
    apply Subtype.ext
    funext t i
    exact h t i

end IsingInAField
