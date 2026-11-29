import EFXFourThird.ShiftedHallGreatestPHighDExtract

/-! Exact residual signs of the last original-p price ladder. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

structure ShiftedHallStrongCGap (v : Valuation) (x y z p q r s : Good) : Prop where
  qr_low : v 2 q + v 2 r < value v 2 (shiftedHallPair x y z p q r s) - v 2 y
  s_low : v 2 s + max (v 2 q) (v 2 r) < value v 2 (shiftedHallPair x y z p q r s) - v 2 y

structure ShiftedHallHighResidual (v : Valuation) (x y z p q r s : Good) : Prop where
  qr_low : v 2 q + v 2 r < value v 2 (shiftedHallPair x y z p q r s) - v 2 y
  s_high : value v 2 (shiftedHallPair x y z p q r s) - v 2 y +
    max (v 2 q) (v 2 r) < v 2 s
  b_spread : v 1 q + v 1 r < v 1 s
  budgets : ∀ g ∈ insert r (insert q (shiftedHallPair x y z p q r s)),
    value v 1 ((insert r (insert q (shiftedHallPair x y z p q r s))).erase g) ≤ v 1 y + v 1 s ∧
    value v 2 ((insert r (insert q (shiftedHallPair x y z p q r s))).erase g) ≤ v 2 y + v 2 s

set_option maxHeartbeats 1500000 in
theorem shifted_hall_own_p_two_price_residuals
    {v : Valuation} {x y z p q r s : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (pGreat : ∀ d ∈ shiftedHallJ q r s, v 3 d ≤ v 3 p)
    (lowExit : ShiftedHallStrongCGap v x y z p q r s → HasCompleteEFX v)
    (highExit : ShiftedHallHighResidual v x y z p q r s →
      ∀ d, ShiftedHallHighDRefusal v x y z p q r s d → HasCompleteEFX v) :
    HasCompleteEFX v := by
  let P := shiftedHallPair x y z p q r s
  let W := insert r (insert q P)
  by_cases qr : v 2 q + v 2 r < value v 2 P - v 2 y
  · by_cases hi : value v 2 P - v 2 y + max (v 2 q) (v 2 r) < v 2 s
    · rcases shifted_hall_greatest_p_high_s_screens ctx h bad pGreat qr hi with done | ⟨sp,cap⟩
      · exact done
      by_cases dd : ∀ g ∈ W, value v 3 (W.erase g) ≤ v 3 z + v 3 p
      · exact shifted_hall_p_high_D_guarded_quartet ctx h bad cap dd
      push Not at dd
      obtain ⟨d,nat⟩ := shifted_hall_p_high_D_refusal_extract ctx h bad pGreat dd
      exact highExit ⟨qr,hi,sp,cap⟩ d nat
    push Not at hi
    by_cases lo : v 2 s + max (v 2 q) (v 2 r) < value v 2 P - v 2 y
    · exact lowExit ⟨qr,lo⟩
    push Not at lo
    exact shifted_hall_greatest_p_moderate_C_complete ctx h bad pGreat qr (by linarith) hi
  push Not at qr
  exact shifted_hall_greatest_p_old_A_crop_complete ctx h bad pGreat (by linarith)

end EFXFourThird
