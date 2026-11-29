import Pro211HigherCap.NativePaddedRoute

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation
set_option maxHeartbeats 0

theorem native_three_four_minimum_7
    {v : Valuation} (h : NativeNumeric v)
    (cOrd : ∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1)
    (gMax : ∀ t : Good, 5 ≤ t.val → v 3 t ≤ v 3 5)
    (scalar : ScalarIsEFX v 3 ({2,5,6} : Finset Good) ({3,4,7,8} : Finset Good))
    (aGuard : ∀ u ∈ ({3,4,7,8} : Finset Good),
      value v 0 (({3,4,7,8} : Finset Good).erase u) ≤ v 0 0)
    (minChoice : ∀ r ∈ ({3,4,7,8} : Finset Good), v 2 7 ≤ v 2 r)
    (paid : v 2 1 < value v 2 (({3,4,7,8} : Finset Good).erase 7)) :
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
  have paid' : v 2 1 < value v 2 ({3,4,8} : Finset Good) := by
    have eq : (({3,4,7,8} : Finset Good).erase 7) = {3,4,8} := by decide
    simpa only [eq] using paid
  by_cases bChoice : max (v 1 2 + v 1 5) (max (v 1 2 + v 1 6) (v 1 5 + v 1 6)) ≤ max (value v 1 ({3,4,8} : Finset Good)) (v 1 1 + v 1 7)
  · by_cases chooseW : value v 1 ({3,4,8} : Finset Good) ≤ v 1 1 + v 1 7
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
      native_padded_allocation h using (![({0} : Finset Good),({1,7} : Finset Good),({3,4,8} : Finset Good),({2,5,6} : Finset Good)] : Agent → Finset Good)
    · have chooseT : v 1 1 + v 1 7 ≤ value v 1 ({3,4,8} : Finset Good) := (lt_of_not_ge chooseW).le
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
      native_padded_allocation h using (![({0} : Finset Good),({3,4,8} : Finset Good),({1,7} : Finset Good),({2,5,6} : Finset Good)] : Agent → Finset Good)
  have bFail : max (value v 1 ({3,4,8} : Finset Good)) (v 1 1 + v 1 7) < max (v 1 2 + v 1 5) (max (v 1 2 + v 1 6) (v 1 5 + v 1 6)) := lt_of_not_ge bChoice
  have bW : value v 1 ({3,4,8} : Finset Good) < max (v 1 2 + v 1 5) (max (v 1 2 + v 1 6) (v 1 5 + v 1 6)) := (le_max_left _ _).trans_lt bFail
  have bYt : v 1 1 + v 1 7 < max (v 1 2 + v 1 5) (max (v 1 2 + v 1 6) (v 1 5 + v 1 6)) := (le_max_right _ _).trans_lt bFail
  have bWpaid := bW.trans_le headWhole
  have bYtpaid := bYt.trans_le headWhole
  by_cases strong : v 3 5 ≤ v 3 3 + v 3 4 - v 3 2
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
    native_padded_allocation h using (![({0} : Finset Good),({1,6} : Finset Good),({3,4,8} : Finset Good),({2,5,7} : Finset Good)] : Agent → Finset Good)
  have others : max (v 1 2 + v 1 6) (v 1 5 + v 1 6) ≤ v 1 1 + v 1 6 := by
    apply max_le <;> linarith
  have bKU : v 1 1 + v 1 6 < v 1 2 + v 1 5 := by
    by_contra! bad
    exact bU (max_le bad others)
  have priceEq : max (v 1 2 + v 1 5) (max (v 1 2 + v 1 6) (v 1 5 + v 1 6)) = v 1 2 + v 1 5 :=
    max_eq_left (others.trans bKU.le)
  rw [priceEq] at bW bYt
  by_cases cOrder : v 2 7 ≤ v 2 6
  ·
    by_cases cWhole : v 2 1 + v 2 6 ≤ value v 2 ({3,4,8} : Finset Good)
    · by_cases aM : v 0 1 + v 0 6 ≤ v 0 0
      · by_cases aN : v 0 1 + v 0 7 ≤ v 0 0
        · by_cases choice : value v 1 ({3,4,8} : Finset Good) ≤ value v 1 ({1,6,7} : Finset Good)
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
            native_padded_allocation h using (![({0} : Finset Good),({1,6,7} : Finset Good),({3,4,8} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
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
            native_padded_allocation h using (![({0} : Finset Good),({3,4,8} : Finset Good),({1,6,7} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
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
          native_padded_allocation h using (![({1,7} : Finset Good),({0,6} : Finset Good),({3,4,8} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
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
        native_padded_allocation h using (![({1,6} : Finset Good),({0,7} : Finset Good),({3,4,8} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
    by_cases aWide : ∀ b ∈ ({3,4,8,7} : Finset Good), value v 0 (({3,4,8,7} : Finset Good).erase b) ≤ v 0 0
    · by_cases bWide : ∀ b ∈ ({3,4,8,7} : Finset Good), value v 1 (({3,4,8,7} : Finset Good).erase b) ≤ v 1 2 + v 1 5
      · have a3 := aWide 3 (by decide)
        have a4 := aWide 4 (by decide)
        have a8 := aWide 8 (by decide)
        have a7 := aWide 7 (by decide)
        have b3 := bWide 3 (by decide)
        have b4 := bWide 4 (by decide)
        have b8 := bWide 8 (by decide)
        have b7 := bWide 7 (by decide)
        norm_num [value] at a3 a4 a8 a7 b3 b4 b8 b7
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
        native_padded_allocation h using (![({0} : Finset Good),({2,5} : Finset Good),({1,6} : Finset Good),({3,4,8,7} : Finset Good)] : Agent → Finset Good)
      · push Not at bWide
        obtain ⟨b,hb,price⟩ := bWide
        have a3 := aWide 3 (by decide)
        have a4 := aWide 4 (by decide)
        have a8 := aWide 8 (by decide)
        have a7 := aWide 7 (by decide)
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
          native_padded_allocation h using (![({0} : Finset Good),({4,8,7} : Finset Good),({1,3} : Finset Good),({2,5,6} : Finset Good)] : Agent → Finset Good)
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
          native_padded_allocation h using (![({0} : Finset Good),({3,8,7} : Finset Good),({1,4} : Finset Good),({2,5,6} : Finset Good)] : Agent → Finset Good)
        · norm_num at hb
        · norm_num at hb
        · simp [value,add_assoc] at price
          simp [value,add_assoc] at bW
          linarith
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
          native_padded_allocation h using (![({0} : Finset Good),({3,4,7} : Finset Good),({1,6} : Finset Good),({2,5,8} : Finset Good)] : Agent → Finset Good)
    · push Not at aWide
      obtain ⟨b,hb,price⟩ := aWide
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
        native_padded_allocation h using (![({4,8,7} : Finset Good),({0,3} : Finset Good),({1,6} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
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
        native_padded_allocation h using (![({3,8,7} : Finset Good),({0,4} : Finset Good),({1,6} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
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
        native_padded_allocation h using (![({3,4,8} : Finset Good),({0,7} : Finset Good),({1,6} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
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
        native_padded_allocation h using (![({3,4,7} : Finset Good),({0,8} : Finset Good),({1,6} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
  · have cOrder' : v 2 6 ≤ v 2 7 := (lt_of_not_ge cOrder).le
    by_cases cWhole : v 2 1 + v 2 7 ≤ value v 2 ({3,4,8} : Finset Good)
    · by_cases aM : v 0 1 + v 0 7 ≤ v 0 0
      · by_cases aN : v 0 1 + v 0 6 ≤ v 0 0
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
            native_padded_allocation h using (![({0} : Finset Good),({1,7,6} : Finset Good),({3,4,8} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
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
            native_padded_allocation h using (![({0} : Finset Good),({3,4,8} : Finset Good),({1,7,6} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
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
          native_padded_allocation h using (![({1,6} : Finset Good),({0,7} : Finset Good),({3,4,8} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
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
        native_padded_allocation h using (![({1,7} : Finset Good),({0,6} : Finset Good),({3,4,8} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
    by_cases aWide : ∀ b ∈ ({3,4,8,6} : Finset Good), value v 0 (({3,4,8,6} : Finset Good).erase b) ≤ v 0 0
    · by_cases bWide : ∀ b ∈ ({3,4,8,6} : Finset Good), value v 1 (({3,4,8,6} : Finset Good).erase b) ≤ v 1 2 + v 1 5
      · have a3 := aWide 3 (by decide)
        have a4 := aWide 4 (by decide)
        have a8 := aWide 8 (by decide)
        have a6 := aWide 6 (by decide)
        have b3 := bWide 3 (by decide)
        have b4 := bWide 4 (by decide)
        have b8 := bWide 8 (by decide)
        have b6 := bWide 6 (by decide)
        norm_num [value] at a3 a4 a8 a6 b3 b4 b8 b6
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
        native_padded_allocation h using (![({0} : Finset Good),({2,5} : Finset Good),({1,7} : Finset Good),({3,4,8,6} : Finset Good)] : Agent → Finset Good)
      · push Not at bWide
        obtain ⟨b,hb,price⟩ := bWide
        have a3 := aWide 3 (by decide)
        have a4 := aWide 4 (by decide)
        have a8 := aWide 8 (by decide)
        have a6 := aWide 6 (by decide)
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
          native_padded_allocation h using (![({0} : Finset Good),({4,8,6} : Finset Good),({1,3} : Finset Good),({2,5,7} : Finset Good)] : Agent → Finset Good)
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
          native_padded_allocation h using (![({0} : Finset Good),({3,8,6} : Finset Good),({1,4} : Finset Good),({2,5,7} : Finset Good)] : Agent → Finset Good)
        · norm_num at hb
        · simp [value,add_assoc] at price
          simp [value,add_assoc] at bW
          linarith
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
          native_padded_allocation h using (![({0} : Finset Good),({3,4,6} : Finset Good),({1,7} : Finset Good),({2,5,8} : Finset Good)] : Agent → Finset Good)
    · push Not at aWide
      obtain ⟨b,hb,price⟩ := aWide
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
        native_padded_allocation h using (![({4,8,6} : Finset Good),({0,3} : Finset Good),({1,7} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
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
        native_padded_allocation h using (![({3,8,6} : Finset Good),({0,4} : Finset Good),({1,7} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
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
        native_padded_allocation h using (![({3,4,8} : Finset Good),({0,6} : Finset Good),({1,7} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)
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
        native_padded_allocation h using (![({3,4,6} : Finset Good),({0,8} : Finset Good),({1,7} : Finset Good),({2,5} : Finset Good)] : Agent → Finset Good)

end Pro211HigherCap
