import Pro211HigherCap.NativeTwoFiveLiteral
import Pro211HigherCap.NativeNumeric

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation
set_option maxHeartbeats 0
set_option linter.unusedTactic false

theorem native_two_five_minimum_6_cveto_7
    {v : Valuation} (h : NativeNumeric v)
    (cOrd : ∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1)
    (gMax : ∀ t : Good, 5 ≤ t.val → v 3 t ≤ v 3 5)
    (dGuard : ∀ t ∈ ({3,4,6,7,8} : Finset Good),
      value v 3 (({3,4,6,7,8} : Finset Good).erase t) ≤ v 3 2 + v 3 5)
    (minChoice : ∀ r ∈ ({3,4,6,7,8} : Finset Good), v 2 6 ≤ v 2 r)
    (cPaid : v 2 1 < value v 2 (({3,4,6,7,8} : Finset Good).erase 6))
    (aF : ∀ b ∈ ({3,4,7,8} : Finset Good), value v 0 (({3,4,7,8} : Finset Good).erase b) ≤ v 0 0)
    (bBase : v 1 1 + v 1 6 < v 1 2 + v 1 5)
    (bAll : ∀ b ∈ ({3,4,7,8} : Finset Good), value v 1 (({3,4,7,8} : Finset Good).erase b) < v 1 2 + v 1 5)
    (expense : v 2 1 + v 2 6 < value v 2 (({3,4,7,8} : Finset Good).erase 7)) :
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
  have af3 := aF 3 (by decide)
  have af4 := aF 4 (by decide)
  have af7 := aF 7 (by decide)
  have af8 := aF 8 (by decide)
  have ba3 := bAll 3 (by decide)
  have ba4 := bAll 4 (by decide)
  have ba7 := bAll 7 (by decide)
  have ba8 := bAll 8 (by decide)
  simp [value] at af3 af4 af7 af8 ba3 ba4 ba7 ba8
  have paidU : v 2 1 + v 2 6 < value v 2 ({3,4,8} : Finset Good) := by
    have hs : ({3,4,7,8} : Finset Good).erase 7 = {3,4,8} := by decide
    simpa only [hs] using expense
  by_cases low : value v 2 ({3,4,8} : Finset Good) < v 2 1 + v 2 7
  · simp [value] at low
    by_cases aQ : ∀ b ∈ ({3,4,8,6} : Finset Good), value v 0 (({3,4,8,6} : Finset Good).erase b) ≤ v 0 0
    · have aq3 := aQ 3 (by decide)
      have aq4 := aQ 4 (by decide)
      have aq8 := aQ 8 (by decide)
      have aq6 := aQ 6 (by decide)
      simp [value] at aq3 aq4 aq8 aq6
      by_cases choice : value v 1 ({3,4,8,6} : Finset Good) ≤ v 1 1 + v 1 7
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
        native_two_five_literal h using (![({0} : Finset Good),({1,7} : Finset Good),({3,4,8,6} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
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
        native_two_five_literal h using (![({0} : Finset Good),({3,4,8,6} : Finset Good),({1,7} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
    · push Not at aQ
      obtain ⟨b,hb,aPaid⟩ := aQ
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
        native_two_five_literal h using (![({4,8,6} : Finset Good),({0,3} : Finset Good),({1,7} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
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
        native_two_five_literal h using (![({3,8,6} : Finset Good),({0,4} : Finset Good),({1,7} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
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
        native_two_five_literal h using (![({3,4,8} : Finset Good),({0,6} : Finset Good),({1,7} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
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
        native_two_five_literal h using (![({3,4,6} : Finset Good),({0,8} : Finset Good),({1,7} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
  have high : v 2 1 + v 2 7 ≤ value v 2 ({3,4,8} : Finset Good) := (le_of_not_gt low)
  simp [value] at high
  by_cases dMixed : v 3 1 + v 3 7 ≤ v 3 2 + v 3 5
  · by_cases aV : v 0 1 + v 0 7 ≤ v 0 0
    · by_cases aT : v 0 1 + v 0 6 ≤ v 0 0
      · by_cases choice : value v 1 ({3,4,8} : Finset Good) ≤ value v 1 ({1,7,6} : Finset Good)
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
          native_two_five_literal h using (![({0} : Finset Good),({1,7,6} : Finset Good),({3,4,8} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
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
          native_two_five_literal h using (![({0} : Finset Good),({3,4,8} : Finset Good),({1,7,6} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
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
        native_two_five_literal h using (![({1,6} : Finset Good),({0,7} : Finset Good),({3,4,8} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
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
      native_two_five_literal h using (![({1,7} : Finset Good),({0,6} : Finset Good),({3,4,8} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
  by_cases bMixed : v 1 1 + v 1 7 ≤ v 1 2 + v 1 5
  · by_cases aV : v 0 1 + v 0 7 ≤ v 0 0
    · by_cases aT : v 0 1 + v 0 6 ≤ v 0 0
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
        native_two_five_literal h using (![({0} : Finset Good),({2,5} : Finset Good),({3,4,8} : Finset Good),({1,7,6} : Finset Good)] : Agent → Finset Good)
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
        native_two_five_literal h using (![({1,6} : Finset Good),({0,7} : Finset Good),({3,4,8} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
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
      native_two_five_literal h using (![({1,7} : Finset Good),({0,6} : Finset Good),({3,4,8} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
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
    native_two_five_literal h using (![({0} : Finset Good),({1,7} : Finset Good),({3,4,8} : Finset Good),({2,5,6} : Finset Good)] : Agent → Finset Good)

end Pro211HigherCap
