import EFXFourThird.ShiftedHallStrongPure
import EFXFourThird.ShiftedHallHighDFallback

/-! After the two high-D ports and all shared strong-gap ports, only
the literal strong-gap D refusal remains in shifted Hall. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem shifted_hall_complete_except_strong_D
    {v : Valuation} {x y z p q : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q)
    (only : ∀ r s, ShiftedHallRefusal v x y z p q r s →
      (∀ t ∈ shiftedHallJ q r s, v 3 t ≤ v 3 p) →
      ShiftedHallStrongCGap v x y z p q r s →
      (∀ i : Agent, i = 0 ∨ i = 1 → ∀ t ∈ insert y (shiftedHallJ q r s),
        value v i ((insert y (shiftedHallJ q r s)).erase t) ≤ v i x) →
      ∀ t ∈ insert y (shiftedHallJ q r s), v 3 z + v 3 p <
        value v 3 ((insert y (shiftedHallJ q r s)).erase t) → HasCompleteEFX v) :
    HasCompleteEFX v := by
  apply shifted_hall_from_greatest_original_p ctx h
  intro r s bad qp rp sp
  have pGreat : ∀ t ∈ shiftedHallJ q r s, v 3 t ≤ v 3 p := by
    intro t ht
    simp only [shiftedHallJ,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with hh | hh | hh
    · rw [hh]; exact qp
    · rw [hh]; exact rp
    · rw [hh]; exact sp
  apply shifted_hall_own_p_two_price_residuals ctx h bad pGreat
  · intro gap
    exact shifted_hall_strong_only_D_veto_remains ctx h bad pGreat gap (only r s bad pGreat gap)
  · intro hi d nat
    exact shifted_hall_high_D_complete ctx h bad pGreat hi nat

end EFXFourThird
