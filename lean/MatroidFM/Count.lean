import MatroidFM.Basic
import MatroidFM.Shift

namespace MatroidFM
namespace Counting

open Finset

variable {n : ℕ}

/- A pair gives the number of words and the sum of their sizes. Extending each
word by a column of size d is additive on these pairs. -/
abbrev Stats := ℕ × ℕ

def extendBy (d : ℕ) : Stats →+ Stats where
  toFun a := (a.1, a.2 + d * a.1)
  map_zero' := by simp
  map_add' a b := by
    apply Prod.ext <;> simp [mul_add]
    ring

theorem extendBy_apply (d : ℕ) (a : Stats) :
    extendBy d a = (a.1, a.2 + d * a.1) := rfl

noncomputable def tally (P : Word n → Prop) : Stats := by
  classical
  exact ∑ x, if P x then ((1, size x) : Stats) else 0

theorem tally_set (P : Word n → Prop) (s : Finset (Word n))
    (h : ∀ x, P x ↔ x ∈ s) : tally P = (s.card, ∑ x ∈ s, size x) := by
  classical
  have hs : univ.filter P = s := by ext x; simp [h]
  unfold tally
  rw [← sum_filter, hs, ← prod_mk_sum]
  simp

theorem tally_congr {P Q : Word n → Prop} (h : ∀ x, P x ↔ Q x) :
    tally P = tally Q := congrArg tally (funext fun x => propext (h x))

theorem tally_none {P : Word n → Prop} (h : ∀ x, ¬ P x) : tally P = 0 := by
  simp [tally, h]

def prepend (c : Col) (x : Word n) : Word (n + 1) := Fin.cons c x

theorem size_prepend (c : Col) (x : Word n) : size (prepend c x) = c.card + size x := by
  simp [size, prepend, Fin.sum_univ_succ]

theorem excess_prepend (c : Col) (x : Word n) :
    excess (prepend c x) = (c.card - 1) + excess x := by
  simp [excess, prepend, Fin.sum_univ_succ]

theorem tally_cons (P : Word (n + 1) → Prop) :
    tally P = ∑ c : Col, extendBy c.card (tally fun x : Word n => P (prepend c x)) := by
  classical
  let e : (Col × Word n) ≃ Word (n + 1) := Fin.consEquiv (fun _ : Fin (n + 1) => Col)
  unfold tally
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro c _
  rw [map_sum]
  apply sum_congr rfl
  intro x _
  have he : e (c, x) = prepend c x := rfl
  by_cases hx : P (prepend c x)
  · simp [he, hx, size_prepend, extendBy_apply, add_comm]
  · simp [he, hx]

/- Empty and singleton columns have the same continuations a. Of the pairs,
k are allowed, each with statistics b. The full column has statistics t. -/
def combine (a b t : Stats) (k : ℕ) : Stats :=
  (4 * a.1 + k * b.1 + t.1,
   4 * a.2 + 3 * a.1 + k * (b.2 + 2 * b.1) + t.2 + 3 * t.1)

theorem combine_eq (a b t : Stats) (k : ℕ) :
    extendBy 0 a + (3 : ℕ) • extendBy 1 a + k • extendBy 2 b + extendBy 3 t =
      combine a b t k := by
  apply Prod.ext <;> simp [combine, extendBy_apply, Prod.smul_mk] <;> ring

theorem cols0 : (univ.filter fun c : Col => c.card = 0).card = 1 := by decide
theorem cols1 : (univ.filter fun c : Col => c.card = 1).card = 3 := by decide
theorem cols2 : (univ.filter fun c : Col => c.card = 2 ∧ True).card = 3 := by decide
theorem cols3 : (univ.filter fun c : Col => c.card = 3).card = 1 := by decide
theorem cols_except : ∀ p : Col, p.card = 2 →
    (univ.filter fun c : Col => c.card = 2 ∧ p ≠ c).card = 2 := by decide

theorem tally_step (P : Word (n + 1) → Prop) (a b t : Stats) (k : ℕ)
    (q : Col → Prop) [DecidablePred q]
    (hk : (univ.filter fun c : Col => c.card = 2 ∧ q c).card = k)
    (ha : ∀ c : Col, c.card ≤ 1 → tally (fun x : Word n => P (prepend c x)) = a)
    (hb : ∀ c : Col, c.card = 2 → tally (fun x : Word n => P (prepend c x)) =
      if q c then b else 0)
    (ht : ∀ c : Col, c.card = 3 → tally (fun x : Word n => P (prepend c x)) = t) :
    tally P = combine a b t k := by
  rw [tally_cons]
  calc
    _ = ∑ c : Col, ((if c.card = 0 then extendBy 0 a else 0) +
        (if c.card = 1 then extendBy 1 a else 0) +
        (if c.card = 2 ∧ q c then extendBy 2 b else 0) +
        (if c.card = 3 then extendBy 3 t else 0)) := by
      apply sum_congr rfl
      intro c _
      have hle : c.card ≤ 3 := by simpa [Row] using c.card_le_univ
      have casesC : c.card = 0 ∨ c.card = 1 ∨ c.card = 2 ∨ c.card = 3 := by omega
      rcases casesC with hc | hc | hc | hc
      · rw [ha c (by omega)]
        simp [hc]
      · rw [ha c (by omega)]
        simp [hc]
      · rw [hb c hc]
        by_cases hq : q c <;> simp [hc, hq]
      · rw [ht c hc]
        simp [hc]
    _ = combine a b t k := by
      simp only [sum_add_distrib, ← sum_filter, sum_const, cols0, cols1, hk, cols3, one_smul]
      exact combine_eq a b t k

/- Four possible requirements on the still unchosen columns. In avoid p the
first pair has already been used, so one unit of excess remains. -/
def flat (x : Word n) : Prop := Good x ∧ excess x = 0
def avoid (p : Col) (x : Word n) : Prop :=
  Good x ∧ excess x ≤ 1 ∧ ∀ i, p ≠ x i
def marked (x : Word n) : Prop := Good x ∧ Hit x

theorem small_good (c : Col) (hc : c.card ≤ 1) (x : Word n) :
    Good (prepend c x) ↔ Good x := by
  rw [prepend, consGood]
  exact ⟨And.left, fun hg => ⟨hg, by have := hg.1; omega, fun he => by omega⟩⟩

theorem full_good (c : Col) (hc : c.card = 3) (x : Word n) :
    Good (prepend c x) ↔ flat x := by
  rw [prepend, consGood, flat]
  simp [hc]

theorem pair_good (c : Col) (hc : c.card = 2) (x : Word n) :
    Good (prepend c x) ↔ avoid c x := by
  rw [prepend, consGood, avoid]
  simp only [hc, true_implies]
  exact and_congr_right' (and_congr_left' (by omega))

theorem flat_ne (p : Col) (hp : p.card = 2) (x : Word n)
    (hx : excess x = 0) (i : Fin n) : p ≠ x i := by
  intro h
  have hle := zeroExcess x hx i
  rw [← h, hp] at hle
  omega

theorem hit_cost (x : Word n) (h : Hit x) : 2 ≤ excess x := by
  obtain ⟨i, hi⟩ := h
  have hle : (x i).card - 1 ≤ excess x :=
    single_le_sum (f := fun j => (x j).card - 1) (fun _ _ => Nat.zero_le _) (mem_univ i)
  omega

theorem step_flat :
    tally (flat (n := n + 1)) = combine (tally (flat (n := n))) 0 0 3 := by
  apply tally_step _ _ _ _ _ (fun _ => True) cols2
  · intro c hc
    apply tally_congr
    intro x
    simp [flat, small_good c hc, excess_prepend, Nat.sub_eq_zero_of_le hc]
  · intro c hc
    rw [if_pos trivial]
    apply tally_none
    intro x h
    have hh := h.2
    rw [excess_prepend] at hh
    omega
  · intro c hc
    apply tally_none
    intro x h
    have hh := h.2
    rw [excess_prepend] at hh
    omega

theorem step_avoid (p : Col) (hp : p.card = 2) :
    tally (avoid (n := n + 1) p) =
      combine (tally (avoid (n := n) p)) (tally (flat (n := n))) 0 2 := by
  apply tally_step _ _ _ _ _ (fun c => p ≠ c) (cols_except p hp)
  · intro c hc
    apply tally_congr
    intro x
    have hne : p ≠ c := by intro e; subst c; omega
    simp only [avoid, small_good c hc, excess_prepend, Nat.sub_eq_zero_of_le hc, zero_add]
    simp [prepend, Fin.forall_fin_succ, hne]
  · intro c hc
    by_cases hne : p ≠ c
    · rw [if_pos hne]
      apply tally_congr
      intro x
      simp only [avoid, pair_good c hc, excess_prepend, flat]
      simp only [prepend, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
      constructor
      · rintro ⟨⟨hg, _⟩, he, _⟩
        exact ⟨hg, by omega⟩
      · rintro ⟨hg, he⟩
        exact ⟨⟨hg, by omega, flat_ne c hc x he⟩, by omega, hne, flat_ne p hp x he⟩
    · rw [if_neg hne]
      apply tally_none
      intro x h
      exact hne (by simpa [prepend] using h.2.2 0)
  · intro c hc
    apply tally_none
    intro x h
    have hh := h.2.1
    rw [excess_prepend] at hh
    omega

theorem step_good (b : Stats) (hb : ∀ c : Col, c.card = 2 → tally (avoid (n := n) c) = b) :
    tally (Good (n := n + 1)) =
      combine (tally (Good (n := n))) b (tally (flat (n := n))) 3 := by
  apply tally_step _ _ _ _ _ (fun _ => True) cols2
  · intro c hc
    exact tally_congr (small_good c hc)
  · intro c hc
    rw [if_pos trivial, ← hb c hc]
    exact tally_congr (pair_good c hc)
  · intro c hc
    exact tally_congr (full_good c hc)

theorem step_marked :
    tally (marked (n := n + 1)) =
      combine (tally (marked (n := n))) 0 (tally (flat (n := n))) 3 := by
  apply tally_step _ _ _ _ _ (fun _ => True) cols2
  · intro c hc
    apply tally_congr
    intro x
    have h3 : c.card ≠ 3 := by omega
    rw [marked, small_good c hc, prepend, consHit, marked]
    simp [h3]
  · intro c hc
    rw [if_pos trivial]
    apply tally_none
    intro x h
    have he := ((pair_good c hc x).mp h.1).2.1
    rcases (consHit c x).mp h.2 with h3 | hit
    · omega
    · have := hit_cost x hit
      omega
  · intro c hc
    apply tally_congr
    intro x
    rw [marked, full_good c hc, prepend, consHit]
    simp [hc]

structure Table where
  zeroCost : Stats
  oneLeft : Stats
  allWords : Stats
  withTriple : Stats

def step (v : Table) : Table where
  zeroCost := combine v.zeroCost 0 0 3
  oneLeft := combine v.oneLeft v.zeroCost 0 2
  allWords := combine v.allWords v.oneLeft v.zeroCost 3
  withTriple := combine v.withTriple 0 v.zeroCost 3

def table : ℕ → Table
  | 0 => ⟨(1, 0), (1, 0), (1, 0), (0, 0)⟩
  | m + 1 => step (table m)

theorem table_spec (m : ℕ) :
    tally (flat (n := m)) = (table m).zeroCost ∧
    (∀ p : Col, p.card = 2 → tally (avoid (n := m) p) = (table m).oneLeft) ∧
    tally (Good (n := m)) = (table m).allWords ∧
    tally (marked (n := m)) = (table m).withTriple := by
  induction m with
  | zero =>
    simp [table, tally, flat, avoid, marked, Good, Hit, excess, size]
    rfl
  | succ m ih =>
    obtain ⟨hf, ha, hg, hm⟩ := ih
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [step_flat, hf]
      rfl
    · intro p hp
      rw [step_avoid p hp, ha p hp, hf]
      rfl
    · rw [step_good _ ha, hg, hf]
      rfl
    · rw [step_marked, hm, hf]
      rfl

theorem read_table (m : ℕ) :
    ((words m).card, ∑ x ∈ words m, size x) = (table m).allWords ∧
    ((hits m).card, ∑ x ∈ hits m, size x) = (table m).withTriple := by
  obtain ⟨_, _, hg, hm⟩ := table_spec m
  rw [tally_set Good (words m) (by intro x; simp [words])] at hg
  rw [tally_set marked (hits m) (by intro x; simp [hits, words, marked])] at hm
  exact ⟨hg, hm⟩

set_option maxHeartbeats 1200000 in
theorem table_twenty :
    (table 20).allWords = (101429947662336, 1750285072465920) ∧
    (table 20).withTriple = (5497558138880, 94832877895680) := by
  decide +kernel

theorem totals_of_table {m cw ch sw sh : ℕ}
    (h : (table m).allWords = (cw, sw) ∧ (table m).withTriple = (ch, sh)) :
    (words m).card = cw ∧ (hits m).card = ch ∧
    (∑ x ∈ words m, size x) = sw ∧ (∑ x ∈ hits m, size x) = sh := by
  obtain ⟨hw, hh⟩ := read_table m
  have hw' := Prod.mk.inj (hw.trans h.1)
  have hh' := Prod.mk.inj (hh.trans h.2)
  exact ⟨hw'.1, hh'.1, hw'.2, hh'.2⟩

end Counting

theorem totals :
    (words 20).card = 101429947662336 ∧
    (hits 20).card = 5497558138880 ∧
    (∑ x ∈ words 20, size x) = 1750285072465920 ∧
    (∑ x ∈ hits 20, size x) = 94832877895680 :=
  Counting.totals_of_table Counting.table_twenty

end MatroidFM
