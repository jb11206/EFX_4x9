import Pro4AllShared.Basic

/-!
Literal price and physical inventory checks for the last recut in the
three-source safe circuit. No abstract allocation solver is used. The
marked crop and clipped-seven/eight arguments are in the parent module.
-/
namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation
set_option maxHeartbeats 4000000

def threePairReleased : Finset Good := {1,2,3,5}

/-- The patient's actual triple+refund packet is capped at its old receipt.
The old whole-P inequality and the new strict p+x quote imply p′<x. -/
theorem threePair_released_head_at_triple
    {v : Valuation}
    (ht : value v 0 ({1,2,3} : Finset Good) < v 0 4 + v 0 8)
    (hP : value v 0 ({4,5} : Finset Good) ≤ value v 0 {1,2,3})
    (h1 : v 0 8 ≤ v 0 1) (h2 : v 0 8 ≤ v 0 2) (h3 : v 0 8 ≤ v 0 3) :
    HeadBound v 0 threePairReleased (value v 0 {1,2,3}) := by
  intro g hg
  fin_cases g <;> norm_num [threePairReleased] at hg
  all_goals norm_num [threePairReleased, value] at ht hP ⊢ <;> linarith

/-- D's released packet buys each atom physically exposed by the two
rival pairs, even when one such atom has price zero. -/
theorem threePair_released_buys_atoms
    {v : Valuation} (hn : Nonnegative v)
    (hD47 : value v 3 ({4,7} : Finset Good) < v 3 0)
    (hD0 : v 3 0 ≤ value v 3 ({6,7} : Finset Good))
    (hD6 : v 3 8 ≤ v 3 6) (hD7 : v 3 8 ≤ v 3 7)
    (hd : value v 3 ({6,7} : Finset Good) < value v 3 {2,3,8}) :
    ∀ a ∈ ({4,6,7,8} : Finset Good), v 3 a ≤ value v 3 threePairReleased := by
  have hdn1 := hn 3 1
  have hdn5 := hn 3 5
  intro a ha
  fin_cases a <;> norm_num at ha
  all_goals norm_num [threePairReleased, value] at hD47 hD0 hd ⊢ <;> linarith

/-- Check every physical deletion of the final 2/1/2/4 allocation, including
the singleton's zero head. Hypotheses are exactly its nontrivial quotes. -/
theorem threePair_released_literal_completion
    {v : Valuation} (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (h0At6 : v 0 6 ≤ value v 0 ({4,7} : Finset Good))
    (h0At8 : v 0 8 ≤ value v 0 ({4,7} : Finset Good))
    (hr : v 2 0 ≤ value v 2 ({6,8} : Finset Good))
    (hTW : HeadBound v 0 threePairReleased (value v 0 {4,7}))
    (hBW : HeadBound v 1 threePairReleased (v 1 0))
    (hRW : HeadBound v 2 threePairReleased (v 2 0))
    (hD : ∀ a ∈ ({4,6,7,8} : Finset Good), v 3 a ≤ value v 3 threePairReleased) :
    HasCompleteEFX v := by
  let Y : Agent → Finset Good := ![{4,7},{0},{6,8},threePairReleased]
  refine ⟨Y, ?_, ?_⟩
  · have hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) := by decide
    have howner : ∀ g : Good, ∃ i : Agent, g ∈ Y i := by decide
    intro g
    obtain ⟨i,hi⟩ := howner g
    refine ⟨i,hi,?_⟩
    intro j hj
    by_contra hji
    exact Finset.disjoint_left.mp (hdis j i hji) hj hi
  · intro i j a ha
    by_cases hij : i = j
    · subst j
      exact value_erase_le v hn i (Y i) a ha
    have hfav1a := he 1 (4 : Good)
    have hfav1b := he 1 (7 : Good)
    have hfav1c := he 1 (6 : Good)
    have hfav1d := he 1 (8 : Good)
    have hfav2a := he 2 (4 : Good)
    have hfav2b := he 2 (7 : Good)
    have hpos0 := value_nonnegative v hn 0 ({4,7} : Finset Good)
    have hpos1 := hn 1 0
    have hpos2 := value_nonnegative v hn 2 ({6,8} : Finset Good)
    have hpos3 := value_nonnegative v hn 3 threePairReleased
    have d4 := hD 4 (by decide)
    have d6 := hD 6 (by decide)
    have d7 := hD 7 (by decide)
    have d8 := hD 8 (by decide)
    fin_cases i <;> fin_cases j <;> norm_num at hij
    all_goals
      first
      | exact hTW a ha
      | simpa [Y, value] using hBW a (show a ∈ threePairReleased from ha)
      | exact (hRW a ha).trans hr
      | fin_cases a <;> norm_num [Y, threePairReleased] at ha
        all_goals
          norm_num [Y, threePairReleased, value] at h0At6 h0At8 hfav1a hfav1b hfav1c hfav1d hfav2a hfav2b hr d4 d6 d7 d8 hpos0 hpos1 hpos2 hpos3 ⊢ <;> linarith

#print axioms Pro4AllShared.threePair_released_head_at_triple
#print axioms Pro4AllShared.threePair_released_buys_atoms
#print axioms Pro4AllShared.threePair_released_literal_completion
end Pro4AllShared
