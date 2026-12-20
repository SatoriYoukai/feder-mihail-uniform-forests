import MatroidFM.Basic

namespace MatroidFM

variable {n : ℕ}

private theorem excess_split (x : Word n) (i : Fin n) :
    excess x = ((x i).card - 1) + ∑ a ∈ Finset.univ.erase i, ((x a).card - 1) :=
  (Finset.add_sum_erase Finset.univ (fun a => (x a).card - 1) (Finset.mem_univ i)).symm

-- Inserting in an empty column costs no excess. Elsewhere it costs one.
private theorem good_extend (x : Word n) (hx : Good x) (i : Fin n) (j : Row)
    (hj : j ∉ x i) (hroom : excess x ≤ 1 ∨ (x i).card = 0)
    (hfresh : ∀ k, (x k).card = 2 → insert j (x i) ≠ x k) :
    Good (Function.update x i (insert j (x i))) := by
  constructor
  · have htail :
        (∑ a ∈ Finset.univ.erase i, ((Function.update x i (insert j (x i)) a).card - 1)) =
        ∑ a ∈ Finset.univ.erase i, ((x a).card - 1) := by
      refine Finset.sum_congr rfl ?_
      intro a ha
      rw [Function.update_of_ne (Finset.mem_erase.mp ha).1]
    rw [excess_split _ i, Function.update_self, Finset.card_insert_of_notMem hj, htail]
    have hbound := hx.1
    have hsplit := excess_split x i
    omega
  · intro a b hab ha heq
    by_cases hai : a = i
    · subst a
      rw [Function.update_self, Function.update_of_ne hab.symm] at heq
      rw [Function.update_self, heq] at ha
      exact hfresh b ha heq
    rw [Function.update_of_ne hai] at ha heq
    by_cases hbi : b = i
    · subst b
      rw [Function.update_self] at heq
      exact hfresh a ha heq.symm
    rw [Function.update_of_ne hbi] at heq
    exact hx.2 a b hab ha heq

private theorem extra_row {s t : Col} (h : s.card < t.card) :
    ∃ j ∈ t, j ∉ s :=
  Finset.not_subset.mp (fun hsub => h.not_ge (Finset.card_le_card hsub))

/-- The column constraints satisfy augmentation for every number of columns. -/
theorem augment (x y : Word n) (hx : Good x) (hy : Good y) (h : size x < size y) :
    ∃ (i : Fin n) (j : Row), j ∈ y i ∧ j ∉ x i ∧
      Good (Function.update x i (insert j (x i))) := by
  by_contra hbad
  -- A failed augmentation forces the support of y to lie in that of x.
  have hzero : ∀ a, (x a).card = 0 → (y a).card = 0 := by
    intro a ha
    by_contra hne
    obtain ⟨j, hj⟩ := Finset.card_ne_zero.mp hne
    have hj' : j ∉ x a := by simp [Finset.card_eq_zero.mp ha]
    refine hbad ⟨a, j, hj, hj', good_extend x hx a j hj' (.inr ha) ?_⟩
    intro k hk heq
    rw [← heq, Finset.card_insert_of_notMem hj', ha] at hk
    omega
  have hsum : size y + excess x ≤ size x + excess y := by
    unfold size excess
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum ?_
    intro a _
    by_cases ha : (x a).card = 0
    · have := hzero a ha
      omega
    omega
  have hstrict : excess x < excess y := by omega
  have hsmall : excess x ≤ 1 := by
    have := hy.1
    omega
  -- Every proposed new entry must then recreate a two-element column of x.
  have hblocked : ∀ a b, b ∈ y a → b ∉ x a →
      ∃ k, (x k).card = 2 ∧ insert b (x a) = x k := by
    intro a b hb hb'
    by_contra hn
    refine hbad ⟨a, b, hb, hb', good_extend x hx a b hb' (.inl hsmall) ?_⟩
    exact fun k hk heq => hn ⟨k, hk, heq⟩
  obtain ⟨i, hi⟩ : ∃ i, (x i).card < (y i).card := by
    by_contra! hle
    apply h.not_ge
    unfold size
    exact Finset.sum_le_sum fun a _ => hle a
  obtain ⟨j, hj, hj'⟩ := extra_row hi
  obtain ⟨k, hk, heq⟩ := hblocked i j hj hj'
  have hi2 : 2 ≤ (y i).card := by
    have hc : (x i).card + 1 = 2 := by
      rw [← Finset.card_insert_of_notMem hj', heq, hk]
    omega
  -- Column k uses up the entire excess of x.
  have hsplit := excess_split x k
  have hother : ∀ a, a ≠ k → (x a).card ≤ 1 := by
    intro a ha
    have hmem : a ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨ha, Finset.mem_univ a⟩
    have hle := Finset.single_le_sum (f := fun r => (x r).card - 1)
      (fun _ _ => Nat.zero_le _) hmem
    omega
  have hpair : ∀ a b, b ∈ y a → b ∉ x a → insert b (x a) = x k := by
    intro a b hb hb'
    obtain ⟨r, hr, hr'⟩ := hblocked a b hb hb'
    have hrk : r = k := by
      by_contra hne
      have := hother r hne
      omega
    rw [hrk] at hr'
    exact hr'
  -- Consequently every column of y of size at least two is this very pair.
  have hlarge : ∀ a, 2 ≤ (y a).card → y a = x k := by
    intro a ha
    have hsub : x a ⊆ x k := by
      by_cases hak : a = k
      · subst a
        exact fun _ ht => ht
      have hcard := hother a hak
      obtain ⟨b, hb, hb'⟩ := extra_row (s := x a) (t := y a) (by omega)
      rw [← hpair a b hb hb']
      exact Finset.subset_insert _ _
    refine Finset.eq_of_subset_of_card_le ?_ (by omega)
    intro b hb
    by_cases hb' : b ∈ x a
    · exact hsub hb'
    rw [← hpair a b hb hb']
    exact Finset.mem_insert_self _ _
  have hyi : (y i).card = 2 := by rw [hlarge i hi2, hk]
  have hsingle : excess y = (y i).card - 1 := by
    unfold excess
    refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_
    intro a _ hai
    by_cases ha : 2 ≤ (y a).card
    · exact (hy.2 i a hai.symm hyi ((hlarge i hi2).trans (hlarge a ha).symm)).elim
    omega
  omega

end MatroidFM
