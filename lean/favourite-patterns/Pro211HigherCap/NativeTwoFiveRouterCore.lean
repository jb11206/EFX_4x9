import Pro211HigherCap.NativeTwoFiveGuarded
import Pro211HigherCap.NativeTwoFiveReindex

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation
set_option maxHeartbeats 0

theorem native_two_five_scalar_route
    {v : Valuation} (h : NativeNumeric v)
    (cOrd : ∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1)
    (gMax : ∀ t : Good, 5 ≤ t.val → v 3 t ≤ v 3 5)
    (dGuard : ∀ t ∈ ({3,4,6,7,8} : Finset Good),
      value v 3 (({3,4,6,7,8} : Finset Good).erase t) ≤ v 3 2 + v 3 5)
    (omit3 : NativeTwoFiveMinimumTarget 3)
    (omit4 : NativeTwoFiveMinimumTarget 4)
    (omit6 : NativeTwoFiveMinimumTarget 6)
    (omit7 : NativeTwoFiveMinimumTarget 7)
    (omit8 : NativeTwoFiveMinimumTarget 8) :
    HasCompleteEFX v := by
  classical
  by_cases cGuard : ∀ t ∈ ({3,4,6,7,8} : Finset Good),
      value v 2 (({3,4,6,7,8} : Finset Good).erase t) ≤ v 2 1
  · exact native_two_five_guarded_complete h cOrd dGuard cGuard
  push Not at cGuard
  obtain ⟨bad,hbad,debt⟩ := cGuard
  let negativeC : Valuation := fun _ t => -v 2 t
  obtain ⟨t,firstC⟩ := exists_firstMax negativeC 2
    ({3,4,6,7,8} : Finset Good) (by decide)
  have ht : t ∈ ({3,4,6,7,8} : Finset Good) := firstC.mem
  have minimumC (r : Good) (hr : r ∈ ({3,4,6,7,8} : Finset Good)) :
      v 2 t ≤ v 2 r := by
    have hh := firstC.greatest r hr
    change -v 2 r ≤ -v 2 t at hh
    linarith only [hh]
  have cPaid : v 2 1 < value v 2 (({3,4,6,7,8} : Finset Good).erase t) := by
    have old := value_erase v 2 bad ({3,4,6,7,8} : Finset Good) hbad
    have whole := value_erase v 2 t ({3,4,6,7,8} : Finset Good) ht
    have least := minimumC bad hbad
    linarith only [old, whole, least, debt]
  fin_cases t
  · norm_num at ht
  · norm_num at ht
  · norm_num at ht
  · exact omit3 h cOrd gMax dGuard minimumC cPaid
  · exact omit4 h cOrd gMax dGuard minimumC cPaid
  · norm_num at ht
  · exact omit6 h cOrd gMax dGuard minimumC cPaid
  · exact omit7 h cOrd gMax dGuard minimumC cPaid
  · exact omit8 h cOrd gMax dGuard minimumC cPaid

end Pro211HigherCap
