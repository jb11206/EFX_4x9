import Pro22TwoClans.DisjointStarCutterAstra
import Pro22TwoClans.DisjointStarCrossArithmeticAstra

/-! Two-candidate literal markets and the exact price contradiction in
the crossed two-by-two disjoint-star fallback. -/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

/-- If no candidate can finish but both would finish after paying their
own two opposed packets, the third packet must veto both candidates. -/
theorem two_candidate_market_same_literal_veto
    {v : Valuation} (hn : Nonnegative v) (i : Agent) (P Q R : Finset Good)
    (p : Buys v i P Q → Buys v i P R → HasCompleteEFX v)
    (q : Buys v i Q P → Buys v i Q R → HasCompleteEFX v)
    (hno : ¬ HasCompleteEFX v) :
    ¬ Buys v i P R ∧ ¬ Buys v i Q R := by
  constructor
  · intro hpR
    by_cases hpQ : Buys v i P Q
    · exact hno (p hpQ hpR)
    · have hpq := (failed_head_strict_whole hn hpQ).le
      exact hno (q (buys_of_whole_le hn i hpq) (buys_mono_receipt hpR hpq))
  · intro hqR
    by_cases hqP : Buys v i Q P
    · exact hno (q hqP hqR)
    · have hqp := (failed_head_strict_whole hn hqP).le
      exact hno (p (buys_of_whole_le hn i hqp) (buys_mono_receipt hqR hqp))

theorem three_atom_literal_bound_max
    {v : Valuation} (i : Agent) {r q w : Good}
    (hrq : r ≠ q) (hrw : r ≠ w) (hqw : q ≠ w) :
    HeadBound v i ({r,q,w} : Finset Good)
      (max (v i r + v i q) (max (v i r + v i w) (v i q + v i w))) := by
  have he : ({r,q,w} : Finset Good) = insert w {r,q} := by
    ext g
    simp only [Finset.mem_insert,Finset.mem_singleton]
    tauto
  rw [he]
  apply head_insert_pair_le i (by simp [hrq]) w (by simp [hrw.symm,hqw.symm])
  · simp only [value,Finset.sum_pair hrq]
    exact le_max_left _ _
  · intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact (by rw [add_comm (v i w)]; exact (le_max_left _ _).trans (le_max_right _ _))
    · exact (by rw [add_comm (v i w)]; exact (le_max_right _ _).trans (le_max_right _ _))

end Pro22TwoClans
