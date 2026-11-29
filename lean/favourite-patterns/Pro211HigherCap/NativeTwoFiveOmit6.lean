import Pro211HigherCap.NativeTwoFiveLiteral
import Pro211HigherCap.NativeNumeric
import Pro211HigherCap.NativeTwoFiveOmit6CVeto3
import Pro211HigherCap.NativeTwoFiveOmit6CVeto4
import Pro211HigherCap.NativeTwoFiveOmit6CVeto7
import Pro211HigherCap.NativeTwoFiveOmit6CVeto8

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation
set_option maxHeartbeats 0

theorem native_two_five_minimum_6
    {v : Valuation} (h : NativeNumeric v)
    (cOrd : ∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1)
    (gMax : ∀ t : Good, 5 ≤ t.val → v 3 t ≤ v 3 5)
    (dGuard : ∀ t ∈ ({3,4,6,7,8} : Finset Good),
      value v 3 (({3,4,6,7,8} : Finset Good).erase t) ≤ v 3 2 + v 3 5)
    (minChoice : ∀ r ∈ ({3,4,6,7,8} : Finset Good), v 2 6 ≤ v 2 r)
    (cPaid : v 2 1 < value v 2 (({3,4,6,7,8} : Finset Good).erase 6)) :
    HasCompleteEFX v := by
  classical
  native_numeric_facts h
  native_ordinary_facts cOrd
  have g6 := gMax 6 (by decide)
  have g7 := gMax 7 (by decide)
  have g8 := gMax 8 (by decide)
  have d3 := dGuard 3 (by decide)
  have d4 := dGuard 4 (by decide)
  have d6 := dGuard 6 (by decide)
  have d7 := dGuard 7 (by decide)
  have d8 := dGuard 8 (by decide)
  have reserve : v 3 3 + v 3 4 ≤ v 3 2 + v 3 5 := by
    simp [value] at d6
    linarith
  simp [value] at d3 d4 d6 d7 d8
  have min3 := minChoice 3 (by decide)
  have min4 := minChoice 4 (by decide)
  have min6 := minChoice 6 (by decide)
  have min7 := minChoice 7 (by decide)
  have min8 := minChoice 8 (by decide)
  have paidF : v 2 1 < value v 2 ({3,4,7,8} : Finset Good) := by
    have hs : ({3,4,6,7,8} : Finset Good).erase 6 = {3,4,7,8} := by decide
    simpa only [hs] using cPaid
  by_cases aF : ∀ b ∈ ({3,4,7,8} : Finset Good), value v 0 (({3,4,7,8} : Finset Good).erase b) ≤ v 0 0
  · have af3 := aF 3 (by decide)
    have af4 := aF 4 (by decide)
    have af7 := aF 7 (by decide)
    have af8 := aF 8 (by decide)
    simp [value] at af3 af4 af7 af8
    by_cases bF : ∀ b ∈ ({3,4,7,8} : Finset Good), value v 1 (({3,4,7,8} : Finset Good).erase b) ≤ v 1 1 + v 1 6
    · have bf3 := bF 3 (by decide)
      have bf4 := bF 4 (by decide)
      have bf7 := bF 7 (by decide)
      have bf8 := bF 8 (by decide)
      simp [value] at bf3 bf4 bf7 bf8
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
      native_two_five_literal h using (![({0} : Finset Good),({1,6} : Finset Good),({3,4,7,8} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
    push Not at bF
    obtain ⟨badB,hbadB,bDebt⟩ := bF
    let negativeB : Valuation := fun _ b => -v 1 b
    obtain ⟨u,firstB⟩ := exists_firstMax negativeB 1 ({3,4,7,8} : Finset Good) (by decide)
    have hu : u ∈ ({3,4,7,8} : Finset Good) := firstB.mem
    have maximumB (b : Good) (hb : b ∈ ({3,4,7,8} : Finset Good)) : value v 1 (({3,4,7,8} : Finset Good).erase b) ≤ value v 1 (({3,4,7,8} : Finset Good).erase u) := by
      have least := firstB.greatest b hb
      change -v 1 b ≤ -v 1 u at least
      have wb := value_erase v 1 b ({3,4,7,8} : Finset Good) hb
      have wu := value_erase v 1 u ({3,4,7,8} : Finset Good) hu
      linarith
    have bPaid : v 1 1 + v 1 6 < value v 1 (({3,4,7,8} : Finset Good).erase u) := bDebt.trans_le (maximumB badB hbadB)
    have bh3 := maximumB 3 (by decide)
    have bh4 := maximumB 4 (by decide)
    have bh7 := maximumB 7 (by decide)
    have bh8 := maximumB 8 (by decide)
    by_cases reachesK : v 1 2 + v 1 5 ≤ value v 1 (({3,4,7,8} : Finset Good).erase u)
    · fin_cases u
      · norm_num at hu
      · norm_num at hu
      · norm_num at hu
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
        change v 1 2 + v 1 5 ≤ value v 1 (({3,4,7,8} : Finset Good).erase (3 : Good)) at reachesK
        change v 1 1 + v 1 6 < value v 1 (({3,4,7,8} : Finset Good).erase (3 : Good)) at bPaid
        simp [value] at reachesK bPaid
        native_two_five_literal h using (![({0} : Finset Good),({4,7,8} : Finset Good),({1,3} : Finset Good),({2,5,6} : Finset Good)] : Agent → Finset Good)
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
        change v 1 2 + v 1 5 ≤ value v 1 (({3,4,7,8} : Finset Good).erase (4 : Good)) at reachesK
        change v 1 1 + v 1 6 < value v 1 (({3,4,7,8} : Finset Good).erase (4 : Good)) at bPaid
        simp [value] at reachesK bPaid
        native_two_five_literal h using (![({0} : Finset Good),({3,7,8} : Finset Good),({1,4} : Finset Good),({2,5,6} : Finset Good)] : Agent → Finset Good)
      · norm_num at hu
      · norm_num at hu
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
        change v 1 2 + v 1 5 ≤ value v 1 (({3,4,7,8} : Finset Good).erase (7 : Good)) at reachesK
        change v 1 1 + v 1 6 < value v 1 (({3,4,7,8} : Finset Good).erase (7 : Good)) at bPaid
        simp [value] at reachesK bPaid
        native_two_five_literal h using (![({0} : Finset Good),({3,4,8} : Finset Good),({1,7} : Finset Good),({2,5,6} : Finset Good)] : Agent → Finset Good)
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
        change v 1 2 + v 1 5 ≤ value v 1 (({3,4,7,8} : Finset Good).erase (8 : Good)) at reachesK
        change v 1 1 + v 1 6 < value v 1 (({3,4,7,8} : Finset Good).erase (8 : Good)) at bPaid
        simp [value] at reachesK bPaid
        native_two_five_literal h using (![({0} : Finset Good),({3,4,7} : Finset Good),({1,8} : Finset Good),({2,5,6} : Finset Good)] : Agent → Finset Good)
    have bBase : v 1 1 + v 1 6 < v 1 2 + v 1 5 := bPaid.trans (lt_of_not_ge reachesK)
    have bAll (b : Good) (hb : b ∈ ({3,4,7,8} : Finset Good)) : value v 1 (({3,4,7,8} : Finset Good).erase b) < v 1 2 + v 1 5 :=
      (maximumB b hb).trans_lt (lt_of_not_ge reachesK)
    have ba3 := bAll 3 (by decide)
    have ba4 := bAll 4 (by decide)
    have ba7 := bAll 7 (by decide)
    have ba8 := bAll 8 (by decide)
    simp [value] at ba3 ba4 ba7 ba8
    by_cases cF : ∀ b ∈ ({3,4,7,8} : Finset Good), value v 2 (({3,4,7,8} : Finset Good).erase b) ≤ v 2 1 + v 2 6
    · have cf3 := cF 3 (by decide)
      have cf4 := cF 4 (by decide)
      have cf7 := cF 7 (by decide)
      have cf8 := cF 8 (by decide)
      simp [value] at cf3 cf4 cf7 cf8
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
      native_two_five_literal h using (![({0} : Finset Good),({2,5} : Finset Good),({1,6} : Finset Good),({3,4,7,8} : Finset Good)] : Agent → Finset Good)
    push Not at cF
    obtain ⟨veto,hv,expense⟩ := cF
    fin_cases veto
    · norm_num at hv
    · norm_num at hv
    · norm_num at hv
    · exact native_two_five_minimum_6_cveto_3 h cOrd gMax dGuard minChoice cPaid aF bBase bAll expense
    · exact native_two_five_minimum_6_cveto_4 h cOrd gMax dGuard minChoice cPaid aF bBase bAll expense
    · norm_num at hv
    · norm_num at hv
    · exact native_two_five_minimum_6_cveto_7 h cOrd gMax dGuard minChoice cPaid aF bBase bAll expense
    · exact native_two_five_minimum_6_cveto_8 h cOrd gMax dGuard minChoice cPaid aF bBase bAll expense
  · push Not at aF
    obtain ⟨b,hb,aPaid⟩ := aF
    fin_cases b
    · norm_num at hb
    · norm_num at hb
    · norm_num at hb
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
      native_two_five_literal h using (![({4,7,8} : Finset Good),({0,3} : Finset Good),({1,6} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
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
      native_two_five_literal h using (![({3,7,8} : Finset Good),({0,4} : Finset Good),({1,6} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
    · norm_num at hb
    · norm_num at hb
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
      native_two_five_literal h using (![({3,4,8} : Finset Good),({0,7} : Finset Good),({1,6} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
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
      native_two_five_literal h using (![({3,4,7} : Finset Good),({0,8} : Finset Good),({1,6} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)

end Pro211HigherCap
