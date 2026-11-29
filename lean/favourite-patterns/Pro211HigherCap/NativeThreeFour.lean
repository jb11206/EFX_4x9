import Pro211HigherCap.NativeThreeFourOmit3
import Pro211HigherCap.NativeThreeFourOmit4
import Pro211HigherCap.NativeThreeFourOmit7
import Pro211HigherCap.NativeThreeFourOmit8
import Pro211HigherCap.NativePaddedRoute

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation
set_option maxHeartbeats 0

theorem native_three_four_scalar_complete
    {v : Valuation} (h : NativeNumeric v)
    (cOrd : ∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1)
    (gMax : ∀ t : Good, 5 ≤ t.val → v 3 t ≤ v 3 5)
    (scalar : ScalarIsEFX v 3 ({2,5,6} : Finset Good) ({3,4,7,8} : Finset Good)) :
    HasCompleteEFX v := by
  classical
  native_numeric_facts h
  native_ordinary_facts cOrd
  have g6 := gMax 6 (by decide)
  have g7 := gMax 7 (by decide)
  have g8 := gMax 8 (by decide)
  have d2 := scalar.1 2 (by decide)
  have d5 := scalar.1 5 (by decide)
  have d6 := scalar.1 6 (by decide)
  have d3 := scalar.2 3 (by decide)
  have d4 := scalar.2 4 (by decide)
  have d7 := scalar.2 7 (by decide)
  have d8 := scalar.2 8 (by decide)
  simp [value] at d2 d3 d4 d5 d6 d7 d8
  by_cases aDebt : ∃ t ∈ ({3,4,7,8} : Finset Good),
      v 0 0 < value v 0 (({3,4,7,8} : Finset Good).erase t)
  · obtain ⟨t,ht,debt⟩ := aDebt
    fin_cases t
    · norm_num at ht
    · norm_num at ht
    · norm_num at ht
    · try norm_num [value] at debt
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
      native_padded_allocation h using (![({4,7,8} : Finset Good),({0,3} : Finset Good),({1} : Finset Good),({2,5,6} : Finset Good)] : Agent → Finset Good)
    · try norm_num [value] at debt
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
      native_padded_allocation h using (![({3,7,8} : Finset Good),({0,4} : Finset Good),({1} : Finset Good),({2,5,6} : Finset Good)] : Agent → Finset Good)
    · norm_num at ht
    · norm_num at ht
    · try norm_num [value] at debt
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
      native_padded_allocation h using (![({3,4,8} : Finset Good),({0,7} : Finset Good),({1} : Finset Good),({2,5,6} : Finset Good)] : Agent → Finset Good)
    · try norm_num [value] at debt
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
      native_padded_allocation h using (![({3,4,7} : Finset Good),({0,8} : Finset Good),({1} : Finset Good),({2,5,6} : Finset Good)] : Agent → Finset Good)
  have aGuard : ∀ t ∈ ({3,4,7,8} : Finset Good),
      value v 0 (({3,4,7,8} : Finset Good).erase t) ≤ v 0 0 := by
    intro t ht
    by_contra! bad
    exact aDebt ⟨t,ht,bad⟩
  have a3 := aGuard 3 (by decide)
  have a4 := aGuard 4 (by decide)
  have a7 := aGuard 7 (by decide)
  have a8 := aGuard 8 (by decide)
  simp [value] at a3 a4 a7 a8
  by_cases cGuard : ∀ t ∈ ({3,4,7,8} : Finset Good),
      value v 2 (({3,4,7,8} : Finset Good).erase t) ≤ v 2 1
  · have c3 := cGuard 3 (by decide)
    have c4 := cGuard 4 (by decide)
    have c7 := cGuard 7 (by decide)
    have c8 := cGuard 8 (by decide)
    simp [value] at c3 c4 c7 c8
    by_cases choice : value v 1 ({2,5,6} : Finset Good) ≤
        value v 1 ({3,4,7,8} : Finset Good)
    · try norm_num [value] at debt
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
      native_padded_allocation h using (![({0} : Finset Good),({3,4,7,8} : Finset Good),({1} : Finset Good),({2,5,6} : Finset Good)] : Agent → Finset Good)
    · try norm_num [value] at debt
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
      native_padded_allocation h using (![({0} : Finset Good),({2,5,6} : Finset Good),({1} : Finset Good),({3,4,7,8} : Finset Good)] : Agent → Finset Good)
  push Not at cGuard
  obtain ⟨bad,hbad,debt⟩ := cGuard
  let negative : Valuation := fun _ t => -v 2 t
  obtain ⟨t,first⟩ := exists_firstMax negative 2
    ({3,4,7,8} : Finset Good) (by decide)
  have ht : t ∈ ({3,4,7,8} : Finset Good) := first.mem
  have minimum (r : Good) (hr : r ∈ ({3,4,7,8} : Finset Good)) : v 2 t ≤ v 2 r := by
    have hh := first.greatest r hr
    change -v 2 r ≤ -v 2 t at hh
    linarith
  have paid : v 2 1 < value v 2 (({3,4,7,8} : Finset Good).erase t) := by
    have whole := value_erase v 2 t ({3,4,7,8} : Finset Good) ht
    have old := value_erase v 2 bad ({3,4,7,8} : Finset Good) hbad
    have less := minimum bad hbad
    linarith
  have min3 := minimum 3 (by decide)
  have min4 := minimum 4 (by decide)
  have min7 := minimum 7 (by decide)
  have min8 := minimum 8 (by decide)
  have tariffK : v 1 2 + v 1 5 ≤
      max (v 1 2 + v 1 5) (max (v 1 2 + v 1 6) (v 1 5 + v 1 6)) :=
    le_max_left _ _
  have tariff2 : v 1 2 + v 1 6 ≤
      max (v 1 2 + v 1 5) (max (v 1 2 + v 1 6) (v 1 5 + v 1 6)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have tariff5 : v 1 5 + v 1 6 ≤
      max (v 1 2 + v 1 5) (max (v 1 2 + v 1 6) (v 1 5 + v 1 6)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have headWhole :
      max (v 1 2 + v 1 5) (max (v 1 2 + v 1 6) (v 1 5 + v 1 6)) ≤
        v 1 2 + v 1 5 + v 1 6 := by
    apply max_le
    · linarith
    · apply max_le <;> linarith
  fin_cases t
  · norm_num at ht
  · norm_num at ht
  · norm_num at ht
  · exact native_three_four_minimum_3 h cOrd gMax scalar aGuard minimum paid
  · exact native_three_four_minimum_4 h cOrd gMax scalar aGuard minimum paid
  · norm_num at ht
  · norm_num at ht
  · exact native_three_four_minimum_7 h cOrd gMax scalar aGuard minimum paid
  · exact native_three_four_minimum_8 h cOrd gMax scalar aGuard minimum paid

end Pro211HigherCap
