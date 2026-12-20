import MatroidFM.Basic

namespace MatroidFM

variable {n : ℕ}

/-- The columns of the incidence array determine the edge set. -/
def wordEquiv (n : ℕ) : Finset (Edge n) ≃ Word n where
  toFun := toWord
  invFun x := Finset.univ.filter fun e => e.2 ∈ x e.1
  left_inv s := by
    apply Finset.ext
    rintro ⟨i, j⟩
    simp [toWord]
  right_inv x := by
    funext i
    apply Finset.ext
    intro j
    simp [toWord]

theorem size_toWord (s : Finset (Edge n)) : size (toWord s) = s.card := by
  calc
    size (toWord s) = ∑ e : Fin n × Row, if e ∈ s then (1 : ℕ) else 0 := by
      rw [Fintype.sum_prod_type]
      simp only [size, toWord, Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = s.card := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_of_subset (Finset.subset_univ s),
        ← Finset.card_eq_sum_ones]

private theorem colSubset {s t : Finset (Edge n)} (h : s ⊆ t) (i : Fin n) :
    toWord s i ⊆ toWord t i := by
  intro j hj
  simp only [toWord, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact h hj

theorem hereditary {s t : Finset (Edge n)} (h : s ⊆ t) (ht : Indep t) : Indep s := by
  have hcard (i : Fin n) := Finset.card_le_card (colSubset h i)
  obtain ⟨hbudget, hdistinct⟩ := ht
  constructor
  · refine le_trans ?_ hbudget
    unfold excess
    exact Finset.sum_le_sum fun i _ => Nat.sub_le_sub_right (hcard i) 1
  · intro i j hij hi heq
    have hj : (toWord s j).card = 2 := by rw [← heq, hi]
    -- Both columns already contribute at least one, exhausting the budget.
    have hp : (∑ k ∈ ({i, j} : Finset (Fin n)), ((toWord t k).card - 1)) ≤ 2 := by
      refine le_trans ?_ hbudget
      unfold excess
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair hij] at hp
    have hci := hcard i
    have hcj := hcard j
    have ei := Finset.eq_of_subset_of_card_le (colSubset h i) (by omega)
    have ej := Finset.eq_of_subset_of_card_le (colSubset h j) (by omega)
    exact hdistinct i j hij (by rw [← ei, hi]) (ei.symm.trans (heq.trans ej))

theorem monotoneEvent {s t : Finset (Edge n)} (h : s ⊆ t) (hs : Event s) : Event t := by
  obtain ⟨i, hi⟩ := hs
  refine ⟨i, le_antisymm ?_ (hi.ge.trans (Finset.card_le_card (colSubset h i)))⟩
  simpa only [Row, Fintype.card_fin] using Finset.card_le_univ (toWord t i)

end MatroidFM
