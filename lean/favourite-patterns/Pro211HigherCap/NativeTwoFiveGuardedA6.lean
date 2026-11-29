import Pro211HigherCap.NativeTwoFiveLiteral
import Pro211HigherCap.NativeNumeric

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation
set_option maxHeartbeats 0
set_option linter.unusedTactic false

theorem native_two_five_guarded_a6
    {v : Valuation} (h : NativeNumeric v)
    (cOrd : ∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1)
    (dGuard : ∀ t ∈ ({3,4,6,7,8} : Finset Good),
      value v 3 (({3,4,6,7,8} : Finset Good).erase t) ≤ v 3 2 + v 3 5)
    (cGuard : ∀ t ∈ ({3,4,6,7,8} : Finset Good),
      value v 2 (({3,4,6,7,8} : Finset Good).erase t) ≤ v 2 1)
    (aPaid : v 0 0 < value v 0 (({3,4,6,7,8} : Finset Good).erase 6)) :
    HasCompleteEFX v := by
  classical
  native_numeric_facts h
  native_ordinary_facts cOrd
  have d3 := dGuard 3 (by decide)
  have c3 := cGuard 3 (by decide)
  have d4 := dGuard 4 (by decide)
  have c4 := cGuard 4 (by decide)
  have d6 := dGuard 6 (by decide)
  have c6 := cGuard 6 (by decide)
  have d7 := dGuard 7 (by decide)
  have c7 := cGuard 7 (by decide)
  have d8 := dGuard 8 (by decide)
  have c8 := cGuard 8 (by decide)
  simp [value] at d3 d4 d6 d7 d8 c3 c4 c6 c7 c8
  have reserve : v 3 3 + v 3 4 ≤ v 3 2 + v 3 5 := by
    linarith
  by_cases bGuard : ∀ u ∈ ({3,4,7,8} : Finset Good), value v 1 (({3,4,7,8} : Finset Good).erase u) ≤ v 1 0 + v 1 6
  · have b3 := bGuard 3 (by decide)
    have b4 := bGuard 4 (by decide)
    have b7 := bGuard 7 (by decide)
    have b8 := bGuard 8 (by decide)
    simp [value] at b3 b4 b7 b8
    try norm_num [value] at debt
    try norm_num [value] at choice
    try norm_num [value] at paid'
    try norm_num [value] at paidF
    try norm_num [value] at paidU
    try norm_num [value] at price
    try norm_num [value] at aPaid
    try norm_num [value] at chooseW
    try norm_num [value] at chooseT
    try norm_num [value] at cWhole
    try norm_num [value] at bWpaid
    try norm_num [value] at bYtpaid
    native_two_five_literal h using (![({3,4,7,8} : Finset Good),({0,6} : Finset Good),({1} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
  push Not at bGuard
  obtain ⟨u,hu,bPaid⟩ := bGuard
  fin_cases u
  · norm_num at hu
  · norm_num at hu
  · norm_num at hu
  · change v 1 0 + v 1 6 < value v 1 (({3,4,7,8} : Finset Good).erase (3 : Good)) at bPaid
    norm_num [value] at bPaid
    try norm_num [value] at debt
    try norm_num [value] at choice
    try norm_num [value] at paid'
    try norm_num [value] at paidF
    try norm_num [value] at paidU
    try norm_num [value] at price
    try norm_num [value] at aPaid
    try norm_num [value] at chooseW
    try norm_num [value] at chooseT
    try norm_num [value] at cWhole
    try norm_num [value] at bWpaid
    try norm_num [value] at bYtpaid
    native_two_five_literal h using (![({0,3} : Finset Good),({4,7,8} : Finset Good),({1} : Finset Good),({2,5,6} : Finset Good)] : Agent → Finset Good)
  · change v 1 0 + v 1 6 < value v 1 (({3,4,7,8} : Finset Good).erase (4 : Good)) at bPaid
    norm_num [value] at bPaid
    try norm_num [value] at debt
    try norm_num [value] at choice
    try norm_num [value] at paid'
    try norm_num [value] at paidF
    try norm_num [value] at paidU
    try norm_num [value] at price
    try norm_num [value] at aPaid
    try norm_num [value] at chooseW
    try norm_num [value] at chooseT
    try norm_num [value] at cWhole
    try norm_num [value] at bWpaid
    try norm_num [value] at bYtpaid
    native_two_five_literal h using (![({0,4} : Finset Good),({3,7,8} : Finset Good),({1} : Finset Good),({2,5,6} : Finset Good)] : Agent → Finset Good)
  · norm_num at hu
  · norm_num at hu
  · change v 1 0 + v 1 6 < value v 1 (({3,4,7,8} : Finset Good).erase (7 : Good)) at bPaid
    norm_num [value] at bPaid
    try norm_num [value] at debt
    try norm_num [value] at choice
    try norm_num [value] at paid'
    try norm_num [value] at paidF
    try norm_num [value] at paidU
    try norm_num [value] at price
    try norm_num [value] at aPaid
    try norm_num [value] at chooseW
    try norm_num [value] at chooseT
    try norm_num [value] at cWhole
    try norm_num [value] at bWpaid
    try norm_num [value] at bYtpaid
    native_two_five_literal h using (![({0,7} : Finset Good),({3,4,8} : Finset Good),({1} : Finset Good),({2,5,6} : Finset Good)] : Agent → Finset Good)
  · change v 1 0 + v 1 6 < value v 1 (({3,4,7,8} : Finset Good).erase (8 : Good)) at bPaid
    norm_num [value] at bPaid
    try norm_num [value] at debt
    try norm_num [value] at choice
    try norm_num [value] at paid'
    try norm_num [value] at paidF
    try norm_num [value] at paidU
    try norm_num [value] at price
    try norm_num [value] at aPaid
    try norm_num [value] at chooseW
    try norm_num [value] at chooseT
    try norm_num [value] at cWhole
    try norm_num [value] at bWpaid
    try norm_num [value] at bYtpaid
    native_two_five_literal h using (![({0,8} : Finset Good),({3,4,7} : Finset Good),({1} : Finset Good),({2,5,6} : Finset Good)] : Agent → Finset Good)

end Pro211HigherCap
