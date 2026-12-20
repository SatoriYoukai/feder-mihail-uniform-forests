import MatroidFM.Basic

namespace MatroidFM

open Finset
noncomputable section

variable {α β : Type}

/-- The three finite independence axioms. -/
def MatroidAxioms [DecidableEq α] (I : Finset α → Prop) : Prop :=
  I ∅ ∧ (∀ ⦃s t : Finset α⦄, s ⊆ t → I t → I s) ∧
  (∀ s t, I s → I t → s.card < t.card → ∃ e ∈ t, e ∉ s ∧ I (insert e s))

def Increasing (A : Finset α → Prop) : Prop :=
  ∀ ⦃s t : Finset α⦄, s ⊆ t → A s → A t

def mass (w : α → ℝ) (S : Finset (Finset α)) : ℝ :=
  ∑ s ∈ S, ∏ e ∈ s, w e

def probability (w : α → ℝ) (S : Finset (Finset α)) (A : Finset α → Prop)
    [DecidablePred A] : ℝ :=
  mass w (S.filter A) / mass w S

theorem mass_one (S : Finset (Finset α)) :
    mass (fun _ => 1) S = (S.card : ℝ) := by
  simp [mass]

theorem card_transport (e : α ≃ β) {S : Finset α} {T : Finset β}
    (h : ∀ x, x ∈ S ↔ e x ∈ T) : S.card = T.card := by
  have hm : S.map e.toEmbedding = T := by
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    change e.toEmbedding x ∈ S.map e.toEmbedding ↔ e x ∈ T
    rw [mem_map']
    exact h x
  rw [← hm, card_map]

theorem numerical {z a b c : ℕ} (hz : z = 101429947662336)
    (ha : a = 5497558138880) (hb : 20 * 3 * b = 1750285072465920)
    (hc : 20 * 3 * c = 94832877895680) :
    (c : ℝ) / z - (a : ℝ) / z * ((b : ℝ) / z) = -1 / 181548 := by
  have hb' : b = 29171417874432 := by omega
  have hc' : c = 1580547964928 := by omega
  rw [hz, ha, hb', hc']
  norm_num

end
end MatroidFM
