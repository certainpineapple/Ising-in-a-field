import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Defs

namespace IsingInAField

/-- Sort a finite family by keys, retaining every label even when keys
are equal. A separate label coordinate breaks ties in the ordering only. -/
theorem exists_fin_equiv_monotone_key {ι κ : Type*} [Fintype ι] [LinearOrder κ]
    (key : ι → κ) :
    ∃ e : Fin (Fintype.card ι) ≃ ι, Monotone (key ∘ e) := by
  classical
  let label := Fintype.equivFin ι
  let f (i : ι) : κ ×ₗ Fin (Fintype.card ι) := toLex (key i,label i)
  have hf : Function.Injective f := fun x y h =>
    label.injective (congrArg (fun p => (ofLex p).2) h)
  letI : LinearOrder ι := LinearOrder.lift' f hf
  let e := Fintype.orderIsoFinOfCardEq ι rfl
  refine ⟨e.toEquiv,?_⟩
  intro i j hij
  have h : f (e i) ≤ f (e j) := e.monotone hij
  exact Prod.Lex.monotone_fst_ofLex h

/-- Increasing selection of indices cannot move the j-th choice to the
left of j. -/
theorem fin_rank_le_of_strictMono {k m : ℕ} (f : Fin k → Fin m) (hf : StrictMono f)
    (i : Fin k) : i.val ≤ (f i).val := by
  have this (s : ℕ) (hs : s < k) : s ≤ (f ⟨s,hs⟩).val := by
    induction s with
    | zero => simp
    | succ s ih =>
      have hs' : s < k := by omega
      have hstep : f ⟨s,hs'⟩ < f ⟨s+1,hs⟩ := hf (by exact Nat.lt_succ_self _)
      have hlt := (Fin.lt_iff_val_lt_val).mp hstep
      have hbase := ih hs'
      omega
  exact this i.val i.isLt

/-- For descending nonnegative keys, the product over any k distinct
choices is at most the product over the first k labels. -/
theorem prod_subset_le_prefix {ι K : Type*} [Fintype ι] [DecidableEq ι]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K] (f : ι → K)
    (e : Fin (Fintype.card ι) ≃ ι) (he : Antitone (f ∘ e)) (hf : ∀ i, 0 ≤ f i)
    (F : Finset ι) (k : ℕ) (hF : F.card = k) (hk : k ≤ Fintype.card ι) :
    (∏ i ∈ F, f i) ≤ ∏ j : Fin k, f (e (Fin.castLE hk j)) := by
  classical
  let G := F.map e.symm.toEmbedding
  let g := G.orderEmbOfFin (by simp [G,hF] : G.card = k)
  have hg (j : Fin k) : f (e (g j)) ≤ f (e (Fin.castLE hk j)) :=
    he (show Fin.castLE hk j ≤ g j from fin_rank_le_of_strictMono g g.strictMono j)
  have hmap : (∏ i ∈ F, f i) = ∏ j : Fin k, f (e (g j)) := by
    trans ∏ j ∈ G, f (e j)
    · simp [G,Finset.prod_map]
    · have hp := Finset.prod_map Finset.univ g.toEmbedding (fun i => f (e i))
      rw [Finset.map_orderEmbOfFin_univ] at hp
      exact hp
  rw [hmap]
  exact Finset.prod_le_prod (fun i _ => hf _) (fun i _ => hg i)

end IsingInAField
