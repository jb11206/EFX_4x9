import Pro22TwoClans.PureRecuts

/-! Exact physical movement of one good between complete packets.
Membership and uniqueness, not positive price, control the move. UNCHECKED. -/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

def movePhysical (X : Agent → Finset Good) (s t : Agent) (g : Good) :
    Agent → Finset Good :=
  fun i => if i = s then (X i).erase g else if i = t then insert g (X i) else X i

theorem complete_movePhysical {X : Agent → Finset Good} (hc : Complete X)
    {s t : Agent} (hst : s ≠ t) {g : Good} (hg : g ∈ X s) :
    Complete (movePhysical X s t g) := by
  classical
  intro a
  by_cases hag : a = g
  · subst a
    refine ⟨t,?_,?_⟩
    · simp [movePhysical,hst.symm]
    · intro i hi
      by_cases his : i = s
      · subst i
        simp [movePhysical] at hi
      by_cases hit : i = t
      · exact hit
      have hiOld : g ∈ X i := by simpa [movePhysical,his,hit] using hi
      exact False.elim (his ((hc g).unique hiOld hg))
  · have he (i : Agent) : a ∈ movePhysical X s t g i ↔ a ∈ X i := by
      by_cases his : i = s <;> by_cases hit : i = t <;>
        simp [movePhysical,his,hit,hag,hst.symm]
    obtain ⟨i,hi,hu⟩ := hc a
    exact ⟨i,(he i).mpr hi,fun j hj => hu j ((he j).mp hj)⟩

theorem complete_move_second_to_third {A B C D : Finset Good}
    (hc : Complete (![A,B,C,D] : Agent → Finset Good)) {g : Good} (hg : g ∈ B) :
    Complete (![A,B.erase g,insert g C,D] : Agent → Finset Good) := by
  have h := complete_movePhysical hc (by decide : (1 : Agent) ≠ 2) hg
  have he : movePhysical (![A,B,C,D] : Agent → Finset Good) 1 2 g =
      (![A,B.erase g,insert g C,D] : Agent → Finset Good) := by
    funext i
    fin_cases i <;> simp [movePhysical]
  simpa only [he] using h

theorem complete_move_second_to_fourth {A B C D : Finset Good}
    (hc : Complete (![A,B,C,D] : Agent → Finset Good)) {g : Good} (hg : g ∈ B) :
    Complete (![A,B.erase g,C,insert g D] : Agent → Finset Good) := by
  have h := complete_movePhysical hc (by decide : (1 : Agent) ≠ 3) hg
  have he : movePhysical (![A,B,C,D] : Agent → Finset Good) 1 3 g =
      (![A,B.erase g,C,insert g D] : Agent → Finset Good) := by
    funext i
    fin_cases i <;> simp [movePhysical]
  simpa only [he] using h


theorem complete_move_second_to_first {A B C D : Finset Good}
    (hc : Complete (![A,B,C,D] : Agent → Finset Good)) {g : Good} (hg : g ∈ B) :
    Complete (![insert g A,B.erase g,C,D] : Agent → Finset Good) := by
  have h := complete_movePhysical hc (by decide : (1 : Agent) ≠ 0) hg
  have he : movePhysical (![A,B,C,D] : Agent → Finset Good) 1 0 g =
      (![insert g A,B.erase g,C,D] : Agent → Finset Good) := by
    funext i
    fin_cases i <;> simp [movePhysical]
  simpa only [he] using h

/-- Complete literal EFX when all receipts reach their own native
favorite and only one displayed packet can have a non-atomic head. -/
theorem complete_native_funded_one_bank
    {v : Valuation} {p : Agent → Good} (hn : Nonnegative v)
    (hp : ∀ i, Favorite v i (p i))
    (X : Agent → Finset Good) (hc : Complete X) (T : Finset Good)
    (hfloor : ∀ i, v i (p i) ≤ value v i (X i))
    (hsize : ∀ j, X j = T ∨ (X j).card ≤ 2)
    (hT : ∀ i, HeadBound v i T (v i (p i))) :
    HasCompleteEFX v := by
  refine ⟨X,hc,?_⟩
  intro i j g hg
  rcases hsize j with he | hsmall
  · rw [he] at hg ⊢
    exact (hT i g hg).trans (hfloor i)
  · exact (small_bundle_head_le_favorite v hn i _ (hp i) (X j) hsmall g hg).trans (hfloor i)

end Pro22TwoClans

