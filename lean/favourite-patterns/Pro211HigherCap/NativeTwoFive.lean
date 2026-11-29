import Pro211HigherCap.NativeTwoFiveGuarded
import Pro211HigherCap.NativeTwoFiveOmit3
import Pro211HigherCap.NativeTwoFiveOmit4
import Pro211HigherCap.NativeTwoFiveOmit6
import Pro211HigherCap.NativeTwoFiveOmit7
import Pro211HigherCap.NativeTwoFiveOmit8
import Pro211HigherCap.NativeNumeric
import Pro211HigherCap.NativeTwoFiveRouterCore

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation
set_option maxHeartbeats 0

theorem native_two_five_scalar_complete
    {v : Valuation} (h : NativeNumeric v)
    (cOrd : ∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1)
    (gMax : ∀ t : Good, 5 ≤ t.val → v 3 t ≤ v 3 5)
    (dGuard : ∀ t ∈ ({3,4,6,7,8} : Finset Good),
      value v 3 (({3,4,6,7,8} : Finset Good).erase t) ≤ v 3 2 + v 3 5) :
    HasCompleteEFX v := by
  exact native_two_five_scalar_route h cOrd gMax dGuard
    native_two_five_minimum_3 native_two_five_minimum_4
    native_two_five_minimum_6 native_two_five_minimum_7 native_two_five_minimum_8

end Pro211HigherCap
