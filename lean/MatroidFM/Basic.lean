import Mathlib

namespace MatroidFM

abbrev Row := Fin 3
abbrev Col := Finset Row
abbrev Word (n : ℕ) := Fin n → Col
abbrev Edge (n : ℕ) := Fin n × Row

variable {n : ℕ}

def size (x : Word n) : ℕ := ∑ i, (x i).card
def excess (x : Word n) : ℕ := ∑ i, ((x i).card - 1)
def Good (x : Word n) : Prop :=
  excess x ≤ 2 ∧ ∀ i j, i ≠ j → (x i).card = 2 → x i ≠ x j
def Hit (x : Word n) : Prop := ∃ i, (x i).card = 3
def Has (e : Edge n) (x : Word n) : Prop := e.2 ∈ x e.1

instance (x : Word n) : Decidable (Good x) := by unfold Good; infer_instance
instance (x : Word n) : Decidable (Hit x) := by unfold Hit; infer_instance
instance (e : Edge n) (x : Word n) : Decidable (Has e x) := by unfold Has; infer_instance

def words (n : ℕ) : Finset (Word n) := Finset.univ.filter Good
def hits (n : ℕ) : Finset (Word n) := (words n).filter Hit

def toWord (s : Finset (Edge n)) : Word n := fun i => Finset.univ.filter fun j => (i,j) ∈ s
def Indep (s : Finset (Edge n)) : Prop := Good (toWord s)
def Event (s : Finset (Edge n)) : Prop := Hit (toWord s)
instance (s : Finset (Edge n)) : Decidable (Indep s) := by unfold Indep; infer_instance
instance (s : Finset (Edge n)) : Decidable (Event s) := by unfold Event; infer_instance

end MatroidFM
