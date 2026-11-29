import Pro4AllShared.EightDCashGeometry

/-! Literal seven/eight progress portals used before a cash fee is chosen. -/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem EightMaximum.strict_or_funded_payments
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X Y : Agent → Finset Good} {r t : Agent} {x : Good}
    (he : ∀ i, Favorite v i e) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hp : ∀ i, value v i (X i) < value v i (Y i) ∨ v i e ≤ value v i (Y i)) :
    (∀ i, f i ≤ value v i (Y i)) ∧
    (∀ i, v i e ≤ value v i (X i) → v i e ≤ value v i (Y i)) ∧
    (∀ i, value v i (X i) < v i e → value v i (X i) < value v i (Y i)) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    rcases hp i with h | h
    · exact (hm.state.floor i).trans h.le
    · exact (localFloor_below_common he hf i).trans h
  · intro i hi
    rcases hp i with h | h
    · exact hi.trans h.le
    · exact h
  · intro i hi
    rcases hp i with h | h
    · exact h
    · exact hi.trans_le h

theorem EightMaximum.seven_progress_portal
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X Y : Agent → Finset Good} {r t s : Agent} {x : Good} {F : Finset Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (inv : PartialInventory Y F) (card : F.card = 2)
    (bare : Y s = {e}) (sizes : ∀ i, i ≠ s → (Y i).card = 2)
    (hp : ∀ i, value v i (X i) < value v i (Y i) ∨ v i e ≤ value v i (Y i)) :
    HasCompleteEFX v := by
  obtain ⟨hfloor,hkeep,hgain⟩ := hm.strict_or_funded_payments he hf hp
  have h7 := local_seven_of_pairs hn hf inv card bare sizes hfloor
  exact hm.complete_of_strict_deficient_seven hn he hf h7 hkeep hgain

theorem EightMaximum.eight_progress_portal
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X Y : Agent → Finset Good} {r t s u : Agent} {x y : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (inv : PartialInventory Y {y}) (bare : Y s = {e})
    (hus : u ≠ s) (sizes : ∀ i, i ≠ s → (Y i).card = if i = u then 3 else 2)
    (hp : ∀ i, value v i (X i) < value v i (Y i) ∨ v i e ≤ value v i (Y i))
    (heads : ∀ i, i ≠ u → HeadBound v i (Y u) (value v i (Y i))) :
    HasCompleteEFX v := by
  obtain ⟨hfloor,hkeep,hgain⟩ := hm.strict_or_funded_payments he hf hp
  have h8 := local_eight_of_triple_bills hn hf inv bare hus sizes hfloor heads
  exact hm.complete_of_strict_deficient_eight hn he h8 hkeep hgain

end Pro4AllShared

