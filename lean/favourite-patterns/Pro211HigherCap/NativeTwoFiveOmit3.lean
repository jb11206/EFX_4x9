import Pro211HigherCap.NativeTwoFiveLiteral
import Pro211HigherCap.NativeNumeric

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation
set_option maxHeartbeats 0

theorem native_two_five_minimum_3
    {v : Valuation} (h : NativeNumeric v)
    (cOrd : ∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1)
    (gMax : ∀ t : Good, 5 ≤ t.val → v 3 t ≤ v 3 5)
    (dGuard : ∀ t ∈ ({3,4,6,7,8} : Finset Good),
      value v 3 (({3,4,6,7,8} : Finset Good).erase t) ≤ v 3 2 + v 3 5)
    (minChoice : ∀ r ∈ ({3,4,6,7,8} : Finset Good), v 2 3 ≤ v 2 r)
    (cPaid : v 2 1 < value v 2 (({3,4,6,7,8} : Finset Good).erase 3)) :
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
  have paidF : v 2 1 < value v 2 ({4,6,7,8} : Finset Good) := by simpa [value,add_assoc] using cPaid
  have nativeC : v 2 2 + v 2 3 ≤ v 2 1 := by linarith
  by_cases aF : ∀ b ∈ ({4,6,7,8} : Finset Good), value v 0 (({4,6,7,8} : Finset Good).erase b) ≤ v 0 0
  · have af4 := aF 4 (by decide)
    have af6 := aF 6 (by decide)
    have af7 := aF 7 (by decide)
    have af8 := aF 8 (by decide)
    simp [value] at af4 af6 af7 af8
    by_cases bF : ∀ b ∈ ({4,6,7,8} : Finset Good), value v 1 (({4,6,7,8} : Finset Good).erase b) ≤ v 1 1 + v 1 3
    · have bf4 := bF 4 (by decide)
      have bf6 := bF 6 (by decide)
      have bf7 := bF 7 (by decide)
      have bf8 := bF 8 (by decide)
      simp [value] at bf4 bf6 bf7 bf8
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
      native_two_five_literal h using (![({0} : Finset Good),({1,3} : Finset Good),({4,6,7,8} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
    push Not at bF
    obtain ⟨badB,hbadB,bDebt⟩ := bF
    let negativeB : Valuation := fun _ b => -v 1 b
    obtain ⟨u,firstB⟩ := exists_firstMax negativeB 1 ({4,6,7,8} : Finset Good) (by decide)
    have hu : u ∈ ({4,6,7,8} : Finset Good) := firstB.mem
    have maximumB (b : Good) (hb : b ∈ ({4,6,7,8} : Finset Good)) : value v 1 (({4,6,7,8} : Finset Good).erase b) ≤ value v 1 (({4,6,7,8} : Finset Good).erase u) := by
      have least := firstB.greatest b hb
      change -v 1 b ≤ -v 1 u at least
      have wb := value_erase v 1 b ({4,6,7,8} : Finset Good) hb
      have wu := value_erase v 1 u ({4,6,7,8} : Finset Good) hu
      linarith
    have bPaid : v 1 1 + v 1 3 < value v 1 (({4,6,7,8} : Finset Good).erase u) := bDebt.trans_le (maximumB badB hbadB)
    have bh4 := maximumB 4 (by decide)
    have bh6 := maximumB 6 (by decide)
    have bh7 := maximumB 7 (by decide)
    have bh8 := maximumB 8 (by decide)
    by_cases reachesX : v 1 0 ≤ value v 1 (({4,6,7,8} : Finset Good).erase u)
    · fin_cases u
      · norm_num at hu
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
        change v 1 0 ≤ value v 1 (({4,6,7,8} : Finset Good).erase (4 : Good)) at reachesX
        norm_num [value] at reachesX
        native_two_five_literal h using (![({0,4} : Finset Good),({6,7,8} : Finset Good),({1,3} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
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
        change v 1 0 ≤ value v 1 (({4,6,7,8} : Finset Good).erase (6 : Good)) at reachesX
        norm_num [value] at reachesX
        native_two_five_literal h using (![({0,6} : Finset Good),({4,7,8} : Finset Good),({1,3} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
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
        change v 1 0 ≤ value v 1 (({4,6,7,8} : Finset Good).erase (7 : Good)) at reachesX
        norm_num [value] at reachesX
        native_two_five_literal h using (![({0,7} : Finset Good),({4,6,8} : Finset Good),({1,3} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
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
        change v 1 0 ≤ value v 1 (({4,6,7,8} : Finset Good).erase (8 : Good)) at reachesX
        norm_num [value] at reachesX
        native_two_five_literal h using (![({0,8} : Finset Good),({4,6,7} : Finset Good),({1,3} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
    by_cases reachesK : v 1 2 + v 1 5 ≤ value v 1 (({4,6,7,8} : Finset Good).erase u)
    · by_cases aNative : v 0 2 + v 0 3 ≤ v 0 0
      · fin_cases u
        · norm_num at hu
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
          change v 1 2 + v 1 5 ≤ value v 1 (({4,6,7,8} : Finset Good).erase (4 : Good)) at reachesK
          change v 1 1 + v 1 3 < value v 1 (({4,6,7,8} : Finset Good).erase (4 : Good)) at bPaid
          norm_num [value] at reachesK bPaid
          native_two_five_literal h using (![({0} : Finset Good),({6,7,8} : Finset Good),({1,4} : Finset Good),({2,5,3} : Finset Good)] : Agent → Finset Good)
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
          change v 1 2 + v 1 5 ≤ value v 1 (({4,6,7,8} : Finset Good).erase (6 : Good)) at reachesK
          change v 1 1 + v 1 3 < value v 1 (({4,6,7,8} : Finset Good).erase (6 : Good)) at bPaid
          norm_num [value] at reachesK bPaid
          native_two_five_literal h using (![({0} : Finset Good),({4,7,8} : Finset Good),({1,6} : Finset Good),({2,5,3} : Finset Good)] : Agent → Finset Good)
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
          change v 1 2 + v 1 5 ≤ value v 1 (({4,6,7,8} : Finset Good).erase (7 : Good)) at reachesK
          change v 1 1 + v 1 3 < value v 1 (({4,6,7,8} : Finset Good).erase (7 : Good)) at bPaid
          norm_num [value] at reachesK bPaid
          native_two_five_literal h using (![({0} : Finset Good),({4,6,8} : Finset Good),({1,7} : Finset Good),({2,5,3} : Finset Good)] : Agent → Finset Good)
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
          change v 1 2 + v 1 5 ≤ value v 1 (({4,6,7,8} : Finset Good).erase (8 : Good)) at reachesK
          change v 1 1 + v 1 3 < value v 1 (({4,6,7,8} : Finset Good).erase (8 : Good)) at bPaid
          norm_num [value] at reachesK bPaid
          native_two_five_literal h using (![({0} : Finset Good),({4,6,7} : Finset Good),({1,8} : Finset Good),({2,5,3} : Finset Good)] : Agent → Finset Good)
      · have bX (k : Good) (hk : k ∈ ({4,6,7,8} : Finset Good)) :
            value v 1 (({4,6,7,8} : Finset Good).erase k) ≤ v 1 0 :=
          ((maximumB k hk).trans_lt (lt_of_not_ge reachesX)).le
        have x4 := bX 4 (by decide)
        have x6 := bX 6 (by decide)
        have x7 := bX 7 (by decide)
        have x8 := bX 8 (by decide)
        simp [value] at x4 x6 x7 x8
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
        native_two_five_literal h using (![({1,3} : Finset Good),({0} : Finset Good),({4,6,7,8} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
    · have bLow (k : Good) (hk : k ∈ ({4,6,7,8} : Finset Good)) :
          value v 1 (({4,6,7,8} : Finset Good).erase k) < v 1 2 + v 1 5 :=
        (maximumB k hk).trans_lt (lt_of_not_ge reachesK)
      have low4 := bLow 4 (by decide)
      have low6 := bLow 6 (by decide)
      have low7 := bLow 7 (by decide)
      have low8 := bLow 8 (by decide)
      simp [value] at low4 low6 low7 low8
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
      native_two_five_literal h using (![({0} : Finset Good),({1,5} : Finset Good),({4,6,7,8} : Finset Good),({2,3} : Finset Good)] : Agent → Finset Good)
  · push Not at aF
    obtain ⟨b,hb,aPaid⟩ := aF
    fin_cases b
    · norm_num at hb
    · norm_num at hb
    · norm_num at hb
    · norm_num at hb
    · try norm_num [value] at debt
      try norm_num [value] at choice
      try norm_num [value] at paid'
      try norm_num [value] at paidF
      try norm_num [value] at paidU
      try norm_num [value] at price
      try norm_num [value] at chooseW
      try norm_num [value] at chooseT
      try norm_num [value] at cWhole
      try norm_num [value] at bWpaid
      try norm_num [value] at bYtpaid
      change v 0 0 < value v 0 (({4,6,7,8} : Finset Good).erase (4 : Good)) at aPaid
      norm_num [value] at aPaid
      native_two_five_literal h using (![({6,7,8} : Finset Good),({0,4} : Finset Good),({1,3} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
    · norm_num at hb
    · try norm_num [value] at debt
      try norm_num [value] at choice
      try norm_num [value] at paid'
      try norm_num [value] at paidF
      try norm_num [value] at paidU
      try norm_num [value] at price
      try norm_num [value] at chooseW
      try norm_num [value] at chooseT
      try norm_num [value] at cWhole
      try norm_num [value] at bWpaid
      try norm_num [value] at bYtpaid
      change v 0 0 < value v 0 (({4,6,7,8} : Finset Good).erase (6 : Good)) at aPaid
      norm_num [value] at aPaid
      native_two_five_literal h using (![({4,7,8} : Finset Good),({0,6} : Finset Good),({1,3} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
    · try norm_num [value] at debt
      try norm_num [value] at choice
      try norm_num [value] at paid'
      try norm_num [value] at paidF
      try norm_num [value] at paidU
      try norm_num [value] at price
      try norm_num [value] at chooseW
      try norm_num [value] at chooseT
      try norm_num [value] at cWhole
      try norm_num [value] at bWpaid
      try norm_num [value] at bYtpaid
      change v 0 0 < value v 0 (({4,6,7,8} : Finset Good).erase (7 : Good)) at aPaid
      norm_num [value] at aPaid
      native_two_five_literal h using (![({4,6,8} : Finset Good),({0,7} : Finset Good),({1,3} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
    · try norm_num [value] at debt
      try norm_num [value] at choice
      try norm_num [value] at paid'
      try norm_num [value] at paidF
      try norm_num [value] at paidU
      try norm_num [value] at price
      try norm_num [value] at chooseW
      try norm_num [value] at chooseT
      try norm_num [value] at cWhole
      try norm_num [value] at bWpaid
      try norm_num [value] at bYtpaid
      change v 0 0 < value v 0 (({4,6,7,8} : Finset Good).erase (8 : Good)) at aPaid
      norm_num [value] at aPaid
      native_two_five_literal h using (![({4,6,7} : Finset Good),({0,8} : Finset Good),({1,3} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)

end Pro211HigherCap
