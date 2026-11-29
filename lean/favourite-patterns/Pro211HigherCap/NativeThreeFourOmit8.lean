import Pro211HigherCap.NativeThreeFourOmit7
import Pro211HigherCap.NativeThreeFourTransport

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation
set_option maxHeartbeats 0

theorem native_three_four_minimum_8
    {v : Valuation} (h : NativeNumeric v)
    (cOrd : ∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1)
    (gMax : ∀ t : Good, 5 ≤ t.val → v 3 t ≤ v 3 5)
    (scalar : ScalarIsEFX v 3 ({2,5,6} : Finset Good) ({3,4,7,8} : Finset Good))
    (aGuard : ∀ u ∈ ({3,4,7,8} : Finset Good),
      value v 0 (({3,4,7,8} : Finset Good).erase u) ≤ v 0 0)
    (minChoice : ∀ r ∈ ({3,4,7,8} : Finset Good), v 2 8 ≤ v 2 r)
    (paid : v 2 1 < value v 2 (({3,4,7,8} : Finset Good).erase 8)) :
    HasCompleteEFX v := by
  exact native_minimum_eight_by_swapping_seven h cOrd gMax scalar aGuard minChoice paid native_three_four_minimum_7

end Pro211HigherCap
