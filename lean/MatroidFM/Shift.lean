import MatroidFM.Basic

namespace MatroidFM

theorem consGood {n : ℕ} (c : Col) (x : Word n) :
    Good (Fin.cons c x : Word (n + 1)) ↔
      Good x ∧ (c.card - 1) + excess x ≤ 2 ∧ (c.card = 2 → ∀ i, c ≠ x i) := by
  have hexcess : excess (Fin.cons c x : Word (n + 1)) = (c.card - 1) + excess x := by
    simp only [excess, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  simp only [Good, hexcess]
  constructor
  · intro ⟨hbound, huniq⟩
    refine ⟨⟨by omega, ?_⟩, hbound, ?_⟩
    · intro i j hij
      simpa only [Fin.cons_succ] using huniq i.succ j.succ ((Fin.succ_injective n).ne hij)
    · intro hc i
      have hne : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
      simpa only [Fin.cons_zero, Fin.cons_succ] using
        huniq 0 i.succ hne (by simpa only [Fin.cons_zero] using hc)
  · intro ⟨⟨_, huniq⟩, hbound, hhead⟩
    refine ⟨hbound, ?_⟩
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · intro h
      exact (h rfl).elim
    · intro _ hc
      simp only [Fin.cons_zero, Fin.cons_succ] at hc ⊢
      exact hhead hc j
    · intro _ hi
      simp only [Fin.cons_zero, Fin.cons_succ] at hi ⊢
      intro h
      have hc : c.card = 2 := by rw [← h]; exact hi
      exact hhead hc i h.symm
    · intro hij
      simpa only [Fin.cons_succ] using
        huniq i j (fun h => hij (congrArg (fun k : Fin n => k.succ) h))

theorem consHit {n : ℕ} (c : Col) (x : Word n) :
    Hit (Fin.cons c x : Word (n + 1)) ↔ c.card = 3 ∨ Hit x := by
  simp only [Hit, Fin.exists_fin_succ, Fin.cons_zero, Fin.cons_succ]

theorem zeroExcess {n : ℕ} (x : Word n) (h : excess x = 0) (i : Fin n) :
    (x i).card ≤ 1 := by
  have hle : (x i).card - 1 ≤ excess x :=
    Finset.single_le_sum (f := fun j : Fin n => (x j).card - 1)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega

end MatroidFM
