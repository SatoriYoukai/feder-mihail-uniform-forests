import MatroidFM.Basic

namespace MatroidFM

variable {n : ℕ}

/-- Exchange the two column labels and apply the same row transposition in every column. -/
private def relabel (e f : Edge n) (x : Word n) : Word n :=
  fun i => (x (Equiv.swap e.1 f.1 i)).map (Equiv.swap e.2 f.2).toEmbedding

private theorem relabel_twice (e f : Edge n) (x : Word n) :
    relabel e f (relabel e f x) = x := by
  funext i
  apply Finset.ext
  intro j
  simp only [relabel, Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_self]

private theorem relabel_words (e f : Edge n) (x : Word n) (hx : x ∈ words n) :
    relabel e f x ∈ words n := by
  have hg : Good x := (Finset.mem_filter.mp hx).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
  · have h : excess (relabel e f x) = excess x := by
      simp only [excess, relabel, Finset.card_map]
      exact Equiv.sum_comp (Equiv.swap e.1 f.1) (fun i => (x i).card - 1)
    rw [h]
    exact hg.1
  · intro i j hij hi heq
    simp only [relabel, Finset.card_map] at hi
    exact hg.2 _ _ ((Equiv.swap e.1 f.1).injective.ne hij) hi
      (Finset.map_injective (Equiv.swap e.2 f.2).toEmbedding heq)

private theorem relabel_hits (e f : Edge n) (x : Word n) (hx : x ∈ hits n) :
    relabel e f x ∈ hits n := by
  obtain ⟨hw, i, hi⟩ := Finset.mem_filter.mp hx
  refine Finset.mem_filter.mpr ⟨relabel_words e f x hw, Equiv.swap e.1 f.1 i, ?_⟩
  simpa only [relabel, Finset.card_map, Equiv.swap_apply_self] using hi

private theorem count_edge (s : Finset (Word n))
    (hs : ∀ e f : Edge n, ∀ x ∈ s, relabel e f x ∈ s) (e f : Edge n) :
    (s.filter (Has e)).card = (s.filter (Has f)).card := by
  let r : Word n ≃ Word n :=
    ⟨relabel e f, relabel e f, relabel_twice e f, relabel_twice e f⟩
  apply Finset.card_equiv r
  intro x
  change x ∈ s.filter (Has e) ↔ relabel e f x ∈ s.filter (Has f)
  have hm : x ∈ s ↔ relabel e f x ∈ s := by
    refine ⟨hs e f x, fun h => ?_⟩
    simpa only [relabel_twice] using hs e f _ h
  rw [Finset.mem_filter, Finset.mem_filter, hm]
  simp only [Has, relabel, Finset.mem_map_equiv, Equiv.symm_swap, Equiv.swap_apply_right]

private theorem incidence_sum (x : Word n) :
    (∑ e : Edge n, if Has e x then 1 else 0) = size x := by
  rw [Fintype.sum_prod_type, size]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j : Row, if j ∈ x i then 1 else 0) = (x i).card
  rw [← Finset.card_filter (fun j => j ∈ x i) Finset.univ,
    Finset.filter_mem_eq_inter, Finset.univ_inter]

private theorem double_count (s : Finset (Word n))
    (hs : ∀ e f : Edge n, ∀ x ∈ s, relabel e f x ∈ s) (e : Edge n) :
    n * 3 * (s.filter (Has e)).card = ∑ x ∈ s, size x := by
  calc
    _ = ∑ _f : Edge n, (s.filter (Has e)).card := by
      simp [Edge, Row, Fintype.card_prod]
    _ = ∑ f : Edge n, (s.filter (Has f)).card :=
      Finset.sum_congr rfl (fun f _ => count_edge s hs e f)
    _ = ∑ f : Edge n, ∑ x ∈ s, if Has f x then 1 else 0 :=
      Finset.sum_congr rfl (fun f _ => Finset.card_filter (Has f) s)
    _ = ∑ x ∈ s, ∑ f : Edge n, if Has f x then 1 else 0 := Finset.sum_comm
    _ = ∑ x ∈ s, size x := Finset.sum_congr rfl (fun x _ => incidence_sum x)

theorem transitive {n : ℕ} (e : Edge n) :
    n * 3 * ((words n).filter (Has e)).card = (∑ x ∈ words n, size x) ∧
    n * 3 * ((hits n).filter (Has e)).card = (∑ x ∈ hits n, size x) :=
  ⟨double_count (words n) relabel_words e, double_count (hits n) relabel_hits e⟩

end MatroidFM
