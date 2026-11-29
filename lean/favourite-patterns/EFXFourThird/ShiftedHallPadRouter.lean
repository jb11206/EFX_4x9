import EFXFourThird.ShiftedHallRemainderTrial

/-! The physical D-greatest-pad classifier of the exact shifted-Hall
proof. It retains the two unresolved price-order outlets explicitly. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem shifted_hall_reduce_to_two_pad_exits
    {v : Valuation} {x y z p q : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q)
    (greatestP : ∀ r s, ShiftedHallRefusal v x y z p q r s →
      v 3 q ≤ v 3 p → v 3 r ≤ v 3 p → v 3 s ≤ v 3 p → HasCompleteEFX v)
    (greatestRemainder : ∀ r s, ShiftedHallRefusal v x y z p q r s →
      ∀ b ∈ ({r,s} : Finset Good),
        v 3 p ≤ v 3 b → v 3 q ≤ v 3 b → v 3 r ≤ v 3 b → v 3 s ≤ v 3 b →
        HasCompleteEFX v) : HasCompleteEFX v := by
  apply shifted_hall_reduce_to_first_two_vetoes ctx h
  intro r s bad
  let W : Finset Good := {p,q,r,s}
  obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image W (v 3) ⟨p,by simp [W]⟩
  have pm := hmax p (by simp [W])
  have qm := hmax q (by simp [W])
  have rm := hmax r (by simp [W])
  have sm := hmax s (by simp [W])
  change b ∈ insert p (insert q ({r,s} : Finset Good)) at hb
  rcases Finset.mem_insert.mp hb with ht | ht
  · subst b
    exact greatestP r s bad qm rm sm
  rcases Finset.mem_insert.mp ht with hc | hc
  · subst b
    exact shifted_hall_greatest_old_q_complete ctx h bad pm rm sm
  · exact greatestRemainder r s bad b hc pm qm rm sm

end EFXFourThird
