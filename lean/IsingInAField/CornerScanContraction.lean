import IsingInAField.CornerScanProduct
import Mathlib.Data.Fintype.Sigma

open Matrix
open scoped BigOperators

namespace IsingInAField

/-- Once a scan is monotone and visits every site, the transfer product
with an initial diagonal weight is a sum over global corner assignments.
Zero update entries enforce the unchanged-bit equalities. -/
theorem scanMatrixProduct_eq_cornerAssignments {N m : ℕ} {K : Type*} [CommSemiring K]
    (p : Fin (m+1) → (i : Fin N) → Fin (cornerLayerWidth i.val))
    (hmono : ∀ i, Monotone fun t => p t i) (hcover : ∀ i b, ∃ t, p t i = b)
    (M : Fin m → Matrix (Fin N → Bool) (Fin N → Bool) K)
    (hzero : ∀ t x y i, p t.castSucc i = p t.succ i → x i ≠ y i → M t x y = 0)
    (initial : (Fin N → Bool) → K) (a b : Fin N → Bool) :
    (diagonal initial * scanMatrixProduct m M) a b = ∑ σ : CornerScanSite N → Bool,
      (if (fun i => σ ⟨i,p 0 i⟩) = a then initial a else 0) *
        (∏ t : Fin m, M t (fun i => σ ⟨i,p t.castSucc i⟩) (fun i => σ ⟨i,p t.succ i⟩)) *
          (if (fun i => σ ⟨i,p (Fin.last m) i⟩) = b then 1 else 0) := by
  classical
  let f (s : Fin (m+1) → Fin N → Bool) : K :=
    (if s 0 = a then initial a else 0) *
      (∏ t : Fin m, M t (s t.castSucc) (s t.succ)) * (if s (Fin.last m) = b then 1 else 0)
  let good (s : Fin (m+1) → Fin N → Bool) : Prop :=
    ∀ t : Fin m, ∀ i, p t.castSucc i = p t.succ i → s t.castSucc i = s t.succ i
  rw [scanMatrixProduct_initial_diagonal]
  change (∑ s : Fin (m+1) → Fin N → Bool, f s) = _
  have hzero' (s) (h : ¬ good s) : f s = 0 := by
    unfold good at h
    push_neg at h
    obtain ⟨t,i,he,hn⟩ := h
    have hz := Finset.prod_eq_zero (f := fun t : Fin m => M t (s t.castSucc) (s t.succ))
      (Finset.mem_univ t) (hzero t _ _ i he hn)
    simp [f, hz]
  have eq_filter : (∑ s : Fin (m+1) → Fin N → Bool, f s) =
      ∑ s ∈ Finset.univ.filter good, f s :=
    (Finset.sum_subset (Finset.filter_subset _ _) (fun s _ hs => hzero' s (by simpa using hs))).symm
  letI : Fintype (CornerScanHistory p) :=
    inferInstanceAs (Fintype {s : Fin (m+1) → Fin N → Bool // good s})
  rw [eq_filter]
  have eq_sub : (∑ s ∈ Finset.univ.filter good, f s) =
      ∑ s : CornerScanHistory p, f s.val := by
    exact Finset.sum_subtype _ (by simp [good]) _
  rw [eq_sub, ← (cornerScanHistoryEquiv p hmono hcover).sum_comp]
  rfl

end IsingInAField
