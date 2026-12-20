import MatroidFM.Count
import MatroidFM.Proof

/-!
A counterexample to Conjecture 15(c) of Kahn and Neiman.
All weights equal one. The independence axioms are checked directly on
subsets of a 20 by 3 array, with no graph-theoretic assumption.
-/
namespace MatroidFM

theorem covariance (e : Edge 20) :
    probability (fun _ => 1) (allowed 20) (fun s => Event s ∧ e ∈ s) -
      probability (fun _ => 1) (allowed 20) Event *
      probability (fun _ => 1) (allowed 20) (fun s => e ∈ s) = -1 / 181548 :=
  covariance_from_counts e totals

theorem counterexample :
    Nonempty (Edge 20) ∧
    MatroidAxioms (Indep (n := 20)) ∧
    Increasing (Event (n := 20)) ∧
    (∀ e : Edge 20, 0 < (fun _ : Edge 20 => (1 : ℝ)) e) ∧
    0 < mass (fun _ => 1) (allowed 20) ∧
    ∀ e : Edge 20,
      probability (fun _ => 1) (allowed 20) (fun s => Event s ∧ e ∈ s) <
        probability (fun _ => 1) (allowed 20) Event *
        probability (fun _ => 1) (allowed 20) (fun s => e ∈ s) := by
  refine ⟨⟨(0,0)⟩, independence 20, fun _ _ h hs => monotoneEvent h hs,
    fun _ => zero_lt_one, ?_, ?_⟩
  · rw [mass_one, card_allowed, totals.1]
    norm_num
  · intro e
    apply sub_neg.mp
    rw [covariance e]
    norm_num

end MatroidFM
