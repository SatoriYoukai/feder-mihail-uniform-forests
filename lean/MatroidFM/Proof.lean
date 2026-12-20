import MatroidFM.Framework
import MatroidFM.Bridge
import MatroidFM.Exchange
import MatroidFM.Sym

namespace MatroidFM

open Finset

variable {n : ℕ}

def allowed (n : ℕ) : Finset (Finset (Edge n)) :=
  univ.filter Indep

theorem toWord_insert (s : Finset (Edge n)) (i : Fin n) (j : Row) :
    toWord (insert (i,j) s) = Function.update (toWord s) i (insert j (toWord s i)) := by
  funext k
  ext r
  by_cases h : k = i
  · subst k
    simp [toWord]
  · simp [toWord, h]

theorem independence (n : ℕ) : MatroidAxioms (Indep (n := n)) := by
  refine ⟨?_, fun _ _ h ht => hereditary h ht, ?_⟩
  · simp [Indep, Good, excess, toWord]
  · intro s t hs ht h
    have hsize : size (toWord s) < size (toWord t) := by
      rwa [size_toWord, size_toWord]
    obtain ⟨i, j, hj, hj', hgood⟩ := augment (toWord s) (toWord t) hs ht hsize
    refine ⟨(i,j), ?_, ?_, ?_⟩
    · simpa [toWord] using hj
    · simpa [toWord] using hj'
    · unfold Indep
      rw [toWord_insert]
      exact hgood

theorem card_allowed (n : ℕ) : (allowed n).card = (words n).card := by
  apply card_transport (wordEquiv n)
  intro s
  simp only [allowed, words, mem_filter, mem_univ, true_and]
  exact Iff.rfl

theorem card_event (n : ℕ) :
    ((allowed n).filter Event).card = (hits n).card := by
  apply card_transport (wordEquiv n)
  intro s
  simp only [allowed, words, hits, mem_filter, mem_univ, true_and]
  exact Iff.rfl

theorem card_edge (e : Edge n) :
    ((allowed n).filter fun s => e ∈ s).card = ((words n).filter (Has e)).card := by
  apply card_transport (wordEquiv n)
  intro s
  simp only [allowed, words, mem_filter, mem_univ, true_and]
  change Indep s ∧ e ∈ s ↔ Indep s ∧ e.2 ∈ toWord s e.1
  simp only [toWord, mem_filter, mem_univ, true_and, Prod.mk.eta]

theorem card_both (e : Edge n) :
    ((allowed n).filter fun s => Event s ∧ e ∈ s).card =
      ((hits n).filter (Has e)).card := by
  apply card_transport (wordEquiv n)
  intro s
  simp only [allowed, words, hits, mem_filter, mem_univ, true_and, and_assoc]
  change Indep s ∧ Event s ∧ e ∈ s ↔ Indep s ∧ Event s ∧ e.2 ∈ toWord s e.1
  simp only [toWord, mem_filter, mem_univ, true_and, Prod.mk.eta]

theorem covariance_from_counts (e : Edge 20)
    (counts : (words 20).card = 101429947662336 ∧ (hits 20).card = 5497558138880 ∧
      (∑ x ∈ words 20, size x) = 1750285072465920 ∧
      (∑ x ∈ hits 20, size x) = 94832877895680) :
    probability (fun _ => 1) (allowed 20) (fun s => Event s ∧ e ∈ s) -
      probability (fun _ => 1) (allowed 20) Event *
      probability (fun _ => 1) (allowed 20) (fun s => e ∈ s) = -1 / 181548 := by
  obtain ⟨hz, ha, hb, hc⟩ := counts
  obtain ⟨hb', hc'⟩ := transitive e
  simp only [probability, mass_one, card_allowed, card_event, card_both, card_edge]
  exact numerical hz ha (hb'.trans hb) (hc'.trans hc)

end MatroidFM
