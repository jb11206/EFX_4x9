import Pro211HigherCap.NativePaddedRoute

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation
set_option maxHeartbeats 0

theorem native_three_four_minimum_3
    {v : Valuation} (h : NativeNumeric v)
    (cOrd : ∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1)
    (gMax : ∀ t : Good, 5 ≤ t.val → v 3 t ≤ v 3 5)
    (scalar : ScalarIsEFX v 3 ({2,5,6} : Finset Good) ({3,4,7,8} : Finset Good))
    (aGuard : ∀ u ∈ ({3,4,7,8} : Finset Good),
      value v 0 (({3,4,7,8} : Finset Good).erase u) ≤ v 0 0)
    (minChoice : ∀ r ∈ ({3,4,7,8} : Finset Good), v 2 3 ≤ v 2 r)
    (paid : v 2 1 < value v 2 (({3,4,7,8} : Finset Good).erase 3)) :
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
  have a3 := aGuard 3 (by decide)
  have a4 := aGuard 4 (by decide)
  have a7 := aGuard 7 (by decide)
  have a8 := aGuard 8 (by decide)
  simp [value] at a3 a4 a7 a8
  have min3 := minChoice 3 (by decide)
  have min4 := minChoice 4 (by decide)
  have min7 := minChoice 7 (by decide)
  have min8 := minChoice 8 (by decide)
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
  have paid' : v 2 1 < value v 2 ({4,7,8} : Finset Good) := by simpa [value,add_assoc] using paid
  have nativeC : v 2 2 + v 2 3 ≤ v 2 1 := by linarith
  by_cases bChoice : max (v 1 2 + v 1 5) (max (v 1 2 + v 1 6) (v 1 5 + v 1 6)) ≤ max (value v 1 ({4,7,8} : Finset Good)) (v 1 1 + v 1 3)
  · by_cases chooseW : value v 1 ({4,7,8} : Finset Good) ≤ v 1 1 + v 1 3
    · rw [max_eq_right chooseW] at bChoice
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
      native_padded_allocation h using (![({0} : Finset Good),({1,3} : Finset Good),({4,7,8} : Finset Good),({2,5,6} : Finset Good)] : Agent → Finset Good)
    · have chooseT : v 1 1 + v 1 3 ≤ value v 1 ({4,7,8} : Finset Good) := (lt_of_not_ge chooseW).le
      rw [max_eq_left chooseT] at bChoice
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
      native_padded_allocation h using (![({0} : Finset Good),({4,7,8} : Finset Good),({1,3} : Finset Good),({2,5,6} : Finset Good)] : Agent → Finset Good)
  have bFail : max (value v 1 ({4,7,8} : Finset Good)) (v 1 1 + v 1 3) < max (v 1 2 + v 1 5) (max (v 1 2 + v 1 6) (v 1 5 + v 1 6)) := lt_of_not_ge bChoice
  have bW : value v 1 ({4,7,8} : Finset Good) < max (v 1 2 + v 1 5) (max (v 1 2 + v 1 6) (v 1 5 + v 1 6)) := (le_max_left _ _).trans_lt bFail
  have bYt : v 1 1 + v 1 3 < max (v 1 2 + v 1 5) (max (v 1 2 + v 1 6) (v 1 5 + v 1 6)) := (le_max_right _ _).trans_lt bFail
  have bWpaid := bW.trans_le headWhole
  have bYtpaid := bYt.trans_le headWhole
  by_cases strong : v 3 5 ≤ v 3 3 + v 3 4 - v 3 2
  · by_cases pad : v 1 7 ≤ v 1 8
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
      native_padded_allocation h using (![({0} : Finset Good),({2,5,6} : Finset Good),({1,8} : Finset Good),({3,4,7} : Finset Good)] : Agent → Finset Good)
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
      native_padded_allocation h using (![({0} : Finset Good),({2,5,6} : Finset Good),({1,7} : Finset Good),({3,4,8} : Finset Good)] : Agent → Finset Good)
  have reserve : v 3 3 + v 3 4 ≤ v 3 2 + v 3 5 := by linarith
  by_cases bU : max (v 1 2 + v 1 5) (max (v 1 2 + v 1 6) (v 1 5 + v 1 6)) ≤ v 1 1 + v 1 6
  · have bWtrim := bW.trans_le bU
    have bYttrim := bYt.trans_le bU
    norm_num [value] at bWtrim bYttrim
    by_cases aNative : v 0 2 + v 0 3 ≤ v 0 0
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
      native_padded_allocation h using (![({0} : Finset Good),({1,6} : Finset Good),({4,7,8} : Finset Good),({2,5,3} : Finset Good)] : Agent → Finset Good)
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
      native_padded_allocation h using (![({1,3} : Finset Good),({0} : Finset Good),({4,7,8} : Finset Good),({2,5,6} : Finset Good)] : Agent → Finset Good)
  have others : max (v 1 2 + v 1 6) (v 1 5 + v 1 6) ≤ v 1 1 + v 1 6 := by
    apply max_le <;> linarith
  have bKU : v 1 1 + v 1 6 < v 1 2 + v 1 5 := by
    by_contra! bad
    exact bU (max_le bad others)
  have priceEq : max (v 1 2 + v 1 5) (max (v 1 2 + v 1 6) (v 1 5 + v 1 6)) = v 1 2 + v 1 5 :=
    max_eq_left (others.trans bKU.le)
  rw [priceEq] at bW bYt
  by_cases aNative : v 0 2 + v 0 3 ≤ v 0 0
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
    native_padded_allocation h using (![({0} : Finset Good),({1,5} : Finset Good),({4,7,8} : Finset Good),({2,3,6} : Finset Good)] : Agent → Finset Good)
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
    native_padded_allocation h using (![({1,3} : Finset Good),({0} : Finset Good),({4,7,8} : Finset Good),({2,5,6} : Finset Good)] : Agent → Finset Good)

end Pro211HigherCap
