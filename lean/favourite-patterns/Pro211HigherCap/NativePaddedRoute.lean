import Pro211HigherCap.NativePureVeto

/-! Literal entry routing for a native P+one / z+three scalar cut.
The only internal continuation is the actual mixed C-head simultaneous veto;
completed upper/weak branches supply it with a proved theorem.
                                                      -/
namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

set_option maxHeartbeats 0

macro "native_padded_allocation " h:term " using " X:term : tactic =>
  `(tactic| (
    refine ⟨$X, (by unfold EFXThirdMethod.Foundation.Complete ExistsUnique; decide), ?_⟩
    all_goals native_closed_value_facts
    intro i j g hg
    by_cases hij : i = j
    · subst j
      exact value_erase_le _ ($h).nonnegative i _ g hg
    · fin_cases i <;> fin_cases j
      all_goals try exact (hij rfl).elim
      all_goals simp at hg
      all_goals (repeat' first | subst g | rcases hg with hg | hg)
      all_goals simp [EFXThirdMethod.Foundation.value,EFXFourThird.threeAnchors]
      all_goals first
        | native_row_linarith $h
        | linarith
  ))


theorem native_padded_scalar_route
    {v : Valuation} (h : NativeNumeric v)
    (cOrd : ∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1)
    (scalar : ScalarIsEFX v 3 ({3,4,5} : Finset Good) ({2,6,7,8} : Finset Good))
    (mixed : ∀ t ∈ ({6,7,8} : Finset Good),
      (∀ r ∈ ({2,6,7,8} : Finset Good),
        value v 0 (({2,6,7,8} : Finset Good).erase r) ≤ v 0 0) →
      (∀ r ∈ ({2,6,7,8} : Finset Good), v 2 t ≤ v 2 r) →
      v 2 1 < value v 2 (({2,6,7,8} : Finset Good).erase t) →
      max (value v 1 (({2,6,7,8} : Finset Good).erase t)) (v 1 1 + v 1 t) <
        max (v 1 3 + v 1 4) (max (v 1 3 + v 1 5) (v 1 4 + v 1 5)) →
      value v 3 (({2,6,7,8} : Finset Good).erase t) < v 3 3 + v 3 4 →
      HasCompleteEFX v) :
    HasCompleteEFX v := by
  classical
  native_numeric_facts h
  native_ordinary_facts cOrd
  have d3 := scalar.1 3 (by decide)
  have d4 := scalar.1 4 (by decide)
  have d5 := scalar.1 5 (by decide)
  have d2 := scalar.2 2 (by decide)
  have d6 := scalar.2 6 (by decide)
  have d7 := scalar.2 7 (by decide)
  have d8 := scalar.2 8 (by decide)
  simp [value] at d2 d3 d4 d5 d6 d7 d8
  by_cases aDebt : ∃ t ∈ ({2,6,7,8} : Finset Good),
      v 0 0 < value v 0 (({2,6,7,8} : Finset Good).erase t)
  · obtain ⟨t,ht,debt⟩ := aDebt
    fin_cases t
    · norm_num at ht
    · norm_num at ht
    · (try norm_num [value] at debt)
      (try norm_num [value] at choice)
      (try norm_num [value] at paid')
      (try norm_num [value] at chooseW)
      (try norm_num [value] at chooseT)
      (try norm_num [value] at transfer)
      (try norm_num [value] at bChoice)
      (try norm_num [value] at bTpaid)
      (try norm_num [value] at bWpaid)
      (try norm_num [value] at min2)
      (try norm_num [value] at min6)
      (try norm_num [value] at min7)
      (try norm_num [value] at min8)
      native_padded_allocation h using (![({6,7,8} : Finset Good),({0,2} : Finset Good),({1} : Finset Good),({3,4,5} : Finset Good)] : Agent → Finset Good)
    · norm_num at ht
    · norm_num at ht
    · norm_num at ht
    · (try norm_num [value] at debt)
      (try norm_num [value] at choice)
      (try norm_num [value] at paid')
      (try norm_num [value] at chooseW)
      (try norm_num [value] at chooseT)
      (try norm_num [value] at transfer)
      (try norm_num [value] at bChoice)
      (try norm_num [value] at bTpaid)
      (try norm_num [value] at bWpaid)
      (try norm_num [value] at min2)
      (try norm_num [value] at min6)
      (try norm_num [value] at min7)
      (try norm_num [value] at min8)
      native_padded_allocation h using (![({2,7,8} : Finset Good),({0,6} : Finset Good),({1} : Finset Good),({3,4,5} : Finset Good)] : Agent → Finset Good)
    · (try norm_num [value] at debt)
      (try norm_num [value] at choice)
      (try norm_num [value] at paid')
      (try norm_num [value] at chooseW)
      (try norm_num [value] at chooseT)
      (try norm_num [value] at transfer)
      (try norm_num [value] at bChoice)
      (try norm_num [value] at bTpaid)
      (try norm_num [value] at bWpaid)
      (try norm_num [value] at min2)
      (try norm_num [value] at min6)
      (try norm_num [value] at min7)
      (try norm_num [value] at min8)
      native_padded_allocation h using (![({2,6,8} : Finset Good),({0,7} : Finset Good),({1} : Finset Good),({3,4,5} : Finset Good)] : Agent → Finset Good)
    · (try norm_num [value] at debt)
      (try norm_num [value] at choice)
      (try norm_num [value] at paid')
      (try norm_num [value] at chooseW)
      (try norm_num [value] at chooseT)
      (try norm_num [value] at transfer)
      (try norm_num [value] at bChoice)
      (try norm_num [value] at bTpaid)
      (try norm_num [value] at bWpaid)
      (try norm_num [value] at min2)
      (try norm_num [value] at min6)
      (try norm_num [value] at min7)
      (try norm_num [value] at min8)
      native_padded_allocation h using (![({2,6,7} : Finset Good),({0,8} : Finset Good),({1} : Finset Good),({3,4,5} : Finset Good)] : Agent → Finset Good)
  have aGuard : ∀ t ∈ ({2,6,7,8} : Finset Good),
      value v 0 (({2,6,7,8} : Finset Good).erase t) ≤ v 0 0 := by
    intro t ht
    by_contra! debt
    exact aDebt ⟨t,ht,debt⟩
  have a2 := aGuard 2 (by decide)
  have a6 := aGuard 6 (by decide)
  have a7 := aGuard 7 (by decide)
  have a8 := aGuard 8 (by decide)
  simp [value] at a2 a6 a7 a8
  by_cases cGuard : ∀ t ∈ ({2,6,7,8} : Finset Good),
      value v 2 (({2,6,7,8} : Finset Good).erase t) ≤ v 2 1
  · have c2 := cGuard 2 (by decide)
    have c6 := cGuard 6 (by decide)
    have c7 := cGuard 7 (by decide)
    have c8 := cGuard 8 (by decide)
    simp [value] at c2 c6 c7 c8
    by_cases choice : value v 1 ({3,4,5} : Finset Good) ≤
        value v 1 ({2,6,7,8} : Finset Good)
    · (try norm_num [value] at debt)
      (try norm_num [value] at choice)
      (try norm_num [value] at paid')
      (try norm_num [value] at chooseW)
      (try norm_num [value] at chooseT)
      (try norm_num [value] at transfer)
      (try norm_num [value] at bChoice)
      (try norm_num [value] at bTpaid)
      (try norm_num [value] at bWpaid)
      (try norm_num [value] at min2)
      (try norm_num [value] at min6)
      (try norm_num [value] at min7)
      (try norm_num [value] at min8)
      native_padded_allocation h using (![({0} : Finset Good),({2,6,7,8} : Finset Good),({1} : Finset Good),({3,4,5} : Finset Good)] : Agent → Finset Good)
    · (try norm_num [value] at debt)
      (try norm_num [value] at choice)
      (try norm_num [value] at paid')
      (try norm_num [value] at chooseW)
      (try norm_num [value] at chooseT)
      (try norm_num [value] at transfer)
      (try norm_num [value] at bChoice)
      (try norm_num [value] at bTpaid)
      (try norm_num [value] at bWpaid)
      (try norm_num [value] at min2)
      (try norm_num [value] at min6)
      (try norm_num [value] at min7)
      (try norm_num [value] at min8)
      native_padded_allocation h using (![({0} : Finset Good),({3,4,5} : Finset Good),({1} : Finset Good),({2,6,7,8} : Finset Good)] : Agent → Finset Good)
  push Not at cGuard
  obtain ⟨bad,hbad,debt⟩ := cGuard
  let negative : Valuation := fun _ t => -v 2 t
  obtain ⟨t,first⟩ := exists_firstMax negative 2
    ({2,6,7,8} : Finset Good) (by decide)
  have ht : t ∈ ({2,6,7,8} : Finset Good) := first.mem
  have minimum (r : Good) (hr : r ∈ ({2,6,7,8} : Finset Good)) : v 2 t ≤ v 2 r := by
    have hh := first.greatest r hr
    change -v 2 r ≤ -v 2 t at hh
    linarith
  have paid : v 2 1 < value v 2 (({2,6,7,8} : Finset Good).erase t) := by
    have whole := value_erase v 2 t ({2,6,7,8} : Finset Good) ht
    have old := value_erase v 2 bad ({2,6,7,8} : Finset Good) hbad
    have less := minimum bad hbad
    linarith
  have min2 := minimum 2 (by decide)
  have min6 := minimum 6 (by decide)
  have min7 := minimum 7 (by decide)
  have min8 := minimum 8 (by decide)
  have tariffP : v 1 3 + v 1 4 ≤
      max (v 1 3 + v 1 4) (max (v 1 3 + v 1 5) (v 1 4 + v 1 5)) :=
    le_max_left _ _
  have tariff3 : v 1 3 + v 1 5 ≤
      max (v 1 3 + v 1 4) (max (v 1 3 + v 1 5) (v 1 4 + v 1 5)) :=
    (le_max_left _ _).trans (le_max_right _ _)
  have tariff4 : v 1 4 + v 1 5 ≤
      max (v 1 3 + v 1 4) (max (v 1 3 + v 1 5) (v 1 4 + v 1 5)) :=
    (le_max_right _ _).trans (le_max_right _ _)
  have headWhole :
      max (v 1 3 + v 1 4) (max (v 1 3 + v 1 5) (v 1 4 + v 1 5)) ≤
        v 1 3 + v 1 4 + v 1 5 := by
    apply max_le
    · linarith
    · apply max_le <;> linarith
  fin_cases t
  · norm_num at ht
  · norm_num at ht
  · have paid' : v 2 1 < value v 2 ({6,7,8} : Finset Good) := by
      change v 2 1 < value v 2 (({2,6,7,8} : Finset Good).erase 2) at paid
      have split : (({2,6,7,8} : Finset Good).erase 2) = {6,7,8} := by decide
      rwa [split] at paid
    by_cases bChoice : max (v 1 3 + v 1 4) (max (v 1 3 + v 1 5) (v 1 4 + v 1 5)) ≤ max (value v 1 ({6,7,8} : Finset Good)) (v 1 1 + v 1 2)
    · by_cases chooseW : value v 1 ({6,7,8} : Finset Good) ≤ v 1 1 + v 1 2
      · rw [max_eq_right chooseW] at bChoice
        (try norm_num [value] at debt)
        (try norm_num [value] at choice)
        (try norm_num [value] at paid')
        (try norm_num [value] at chooseW)
        (try norm_num [value] at chooseT)
        (try norm_num [value] at transfer)
        (try norm_num [value] at bChoice)
        (try norm_num [value] at bTpaid)
        (try norm_num [value] at bWpaid)
        (try norm_num [value] at min2)
        (try norm_num [value] at min6)
        (try norm_num [value] at min7)
        (try norm_num [value] at min8)
        native_padded_allocation h using (![({0} : Finset Good),({1,2} : Finset Good),({6,7,8} : Finset Good),({3,4,5} : Finset Good)] : Agent → Finset Good)
      · have chooseT : v 1 1 + v 1 2 ≤ value v 1 ({6,7,8} : Finset Good) := (lt_of_not_ge chooseW).le
        rw [max_eq_left chooseT] at bChoice
        (try norm_num [value] at debt)
        (try norm_num [value] at choice)
        (try norm_num [value] at paid')
        (try norm_num [value] at chooseW)
        (try norm_num [value] at chooseT)
        (try norm_num [value] at transfer)
        (try norm_num [value] at bChoice)
        (try norm_num [value] at bTpaid)
        (try norm_num [value] at bWpaid)
        (try norm_num [value] at min2)
        (try norm_num [value] at min6)
        (try norm_num [value] at min7)
        (try norm_num [value] at min8)
        native_padded_allocation h using (![({0} : Finset Good),({6,7,8} : Finset Good),({1,2} : Finset Good),({3,4,5} : Finset Good)] : Agent → Finset Good)
    have bFail : max (value v 1 ({6,7,8} : Finset Good)) (v 1 1 + v 1 2) < max (v 1 3 + v 1 4) (max (v 1 3 + v 1 5) (v 1 4 + v 1 5)) := lt_of_not_ge bChoice
    have bT : value v 1 ({6,7,8} : Finset Good) < max (v 1 3 + v 1 4) (max (v 1 3 + v 1 5) (v 1 4 + v 1 5)) := (le_max_left _ _).trans_lt bFail
    have bW : v 1 1 + v 1 2 < max (v 1 3 + v 1 4) (max (v 1 3 + v 1 5) (v 1 4 + v 1 5)) := (le_max_right _ _).trans_lt bFail
    have bTpaid := bT.trans_le headWhole
    have bWpaid := bW.trans_le headWhole
    by_cases transfer : v 3 3 + v 3 4 ≤ value v 3 ({6,7,8} : Finset Good)
    · (try norm_num [value] at debt)
      (try norm_num [value] at choice)
      (try norm_num [value] at paid')
      (try norm_num [value] at chooseW)
      (try norm_num [value] at chooseT)
      (try norm_num [value] at transfer)
      (try norm_num [value] at bChoice)
      (try norm_num [value] at bTpaid)
      (try norm_num [value] at bWpaid)
      (try norm_num [value] at min2)
      (try norm_num [value] at min6)
      (try norm_num [value] at min7)
      (try norm_num [value] at min8)
      native_padded_allocation h using (![({0} : Finset Good),({3,4,5} : Finset Good),({1,2} : Finset Good),({6,7,8} : Finset Good)] : Agent → Finset Good)
    apply native_pure_veto_complete h cOrd
    · intro r hr
      simp only [Finset.mem_insert,Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl <;> assumption
    · simpa [value,add_assoc] using paid'
    · simpa [value,add_assoc] using bFail
  · norm_num at ht
  · norm_num at ht
  · norm_num at ht
  · have paid' : v 2 1 < value v 2 ({2,7,8} : Finset Good) := by
      change v 2 1 < value v 2 (({2,6,7,8} : Finset Good).erase 6) at paid
      have split : (({2,6,7,8} : Finset Good).erase 6) = {2,7,8} := by decide
      rwa [split] at paid
    by_cases bChoice : max (v 1 3 + v 1 4) (max (v 1 3 + v 1 5) (v 1 4 + v 1 5)) ≤ max (value v 1 ({2,7,8} : Finset Good)) (v 1 1 + v 1 6)
    · by_cases chooseW : value v 1 ({2,7,8} : Finset Good) ≤ v 1 1 + v 1 6
      · rw [max_eq_right chooseW] at bChoice
        (try norm_num [value] at debt)
        (try norm_num [value] at choice)
        (try norm_num [value] at paid')
        (try norm_num [value] at chooseW)
        (try norm_num [value] at chooseT)
        (try norm_num [value] at transfer)
        (try norm_num [value] at bChoice)
        (try norm_num [value] at bTpaid)
        (try norm_num [value] at bWpaid)
        (try norm_num [value] at min2)
        (try norm_num [value] at min6)
        (try norm_num [value] at min7)
        (try norm_num [value] at min8)
        native_padded_allocation h using (![({0} : Finset Good),({1,6} : Finset Good),({2,7,8} : Finset Good),({3,4,5} : Finset Good)] : Agent → Finset Good)
      · have chooseT : v 1 1 + v 1 6 ≤ value v 1 ({2,7,8} : Finset Good) := (lt_of_not_ge chooseW).le
        rw [max_eq_left chooseT] at bChoice
        (try norm_num [value] at debt)
        (try norm_num [value] at choice)
        (try norm_num [value] at paid')
        (try norm_num [value] at chooseW)
        (try norm_num [value] at chooseT)
        (try norm_num [value] at transfer)
        (try norm_num [value] at bChoice)
        (try norm_num [value] at bTpaid)
        (try norm_num [value] at bWpaid)
        (try norm_num [value] at min2)
        (try norm_num [value] at min6)
        (try norm_num [value] at min7)
        (try norm_num [value] at min8)
        native_padded_allocation h using (![({0} : Finset Good),({2,7,8} : Finset Good),({1,6} : Finset Good),({3,4,5} : Finset Good)] : Agent → Finset Good)
    have bFail : max (value v 1 ({2,7,8} : Finset Good)) (v 1 1 + v 1 6) < max (v 1 3 + v 1 4) (max (v 1 3 + v 1 5) (v 1 4 + v 1 5)) := lt_of_not_ge bChoice
    have bT : value v 1 ({2,7,8} : Finset Good) < max (v 1 3 + v 1 4) (max (v 1 3 + v 1 5) (v 1 4 + v 1 5)) := (le_max_left _ _).trans_lt bFail
    have bW : v 1 1 + v 1 6 < max (v 1 3 + v 1 4) (max (v 1 3 + v 1 5) (v 1 4 + v 1 5)) := (le_max_right _ _).trans_lt bFail
    have bTpaid := bT.trans_le headWhole
    have bWpaid := bW.trans_le headWhole
    by_cases transfer : v 3 3 + v 3 4 ≤ value v 3 ({2,7,8} : Finset Good)
    · (try norm_num [value] at debt)
      (try norm_num [value] at choice)
      (try norm_num [value] at paid')
      (try norm_num [value] at chooseW)
      (try norm_num [value] at chooseT)
      (try norm_num [value] at transfer)
      (try norm_num [value] at bChoice)
      (try norm_num [value] at bTpaid)
      (try norm_num [value] at bWpaid)
      (try norm_num [value] at min2)
      (try norm_num [value] at min6)
      (try norm_num [value] at min7)
      (try norm_num [value] at min8)
      native_padded_allocation h using (![({0} : Finset Good),({3,4,5} : Finset Good),({1,6} : Finset Good),({2,7,8} : Finset Good)] : Agent → Finset Good)
    have eraseExact : (({2,6,7,8} : Finset Good).erase 6) = {2,7,8} := by decide
    apply mixed 6 (by decide) aGuard minimum
    · simpa only [eraseExact] using paid'
    · simpa only [eraseExact] using bFail
    · simpa only [eraseExact] using (lt_of_not_ge transfer)
  · have paid' : v 2 1 < value v 2 ({2,6,8} : Finset Good) := by
      change v 2 1 < value v 2 (({2,6,7,8} : Finset Good).erase 7) at paid
      have split : (({2,6,7,8} : Finset Good).erase 7) = {2,6,8} := by decide
      rwa [split] at paid
    by_cases bChoice : max (v 1 3 + v 1 4) (max (v 1 3 + v 1 5) (v 1 4 + v 1 5)) ≤ max (value v 1 ({2,6,8} : Finset Good)) (v 1 1 + v 1 7)
    · by_cases chooseW : value v 1 ({2,6,8} : Finset Good) ≤ v 1 1 + v 1 7
      · rw [max_eq_right chooseW] at bChoice
        (try norm_num [value] at debt)
        (try norm_num [value] at choice)
        (try norm_num [value] at paid')
        (try norm_num [value] at chooseW)
        (try norm_num [value] at chooseT)
        (try norm_num [value] at transfer)
        (try norm_num [value] at bChoice)
        (try norm_num [value] at bTpaid)
        (try norm_num [value] at bWpaid)
        (try norm_num [value] at min2)
        (try norm_num [value] at min6)
        (try norm_num [value] at min7)
        (try norm_num [value] at min8)
        native_padded_allocation h using (![({0} : Finset Good),({1,7} : Finset Good),({2,6,8} : Finset Good),({3,4,5} : Finset Good)] : Agent → Finset Good)
      · have chooseT : v 1 1 + v 1 7 ≤ value v 1 ({2,6,8} : Finset Good) := (lt_of_not_ge chooseW).le
        rw [max_eq_left chooseT] at bChoice
        (try norm_num [value] at debt)
        (try norm_num [value] at choice)
        (try norm_num [value] at paid')
        (try norm_num [value] at chooseW)
        (try norm_num [value] at chooseT)
        (try norm_num [value] at transfer)
        (try norm_num [value] at bChoice)
        (try norm_num [value] at bTpaid)
        (try norm_num [value] at bWpaid)
        (try norm_num [value] at min2)
        (try norm_num [value] at min6)
        (try norm_num [value] at min7)
        (try norm_num [value] at min8)
        native_padded_allocation h using (![({0} : Finset Good),({2,6,8} : Finset Good),({1,7} : Finset Good),({3,4,5} : Finset Good)] : Agent → Finset Good)
    have bFail : max (value v 1 ({2,6,8} : Finset Good)) (v 1 1 + v 1 7) < max (v 1 3 + v 1 4) (max (v 1 3 + v 1 5) (v 1 4 + v 1 5)) := lt_of_not_ge bChoice
    have bT : value v 1 ({2,6,8} : Finset Good) < max (v 1 3 + v 1 4) (max (v 1 3 + v 1 5) (v 1 4 + v 1 5)) := (le_max_left _ _).trans_lt bFail
    have bW : v 1 1 + v 1 7 < max (v 1 3 + v 1 4) (max (v 1 3 + v 1 5) (v 1 4 + v 1 5)) := (le_max_right _ _).trans_lt bFail
    have bTpaid := bT.trans_le headWhole
    have bWpaid := bW.trans_le headWhole
    by_cases transfer : v 3 3 + v 3 4 ≤ value v 3 ({2,6,8} : Finset Good)
    · (try norm_num [value] at debt)
      (try norm_num [value] at choice)
      (try norm_num [value] at paid')
      (try norm_num [value] at chooseW)
      (try norm_num [value] at chooseT)
      (try norm_num [value] at transfer)
      (try norm_num [value] at bChoice)
      (try norm_num [value] at bTpaid)
      (try norm_num [value] at bWpaid)
      (try norm_num [value] at min2)
      (try norm_num [value] at min6)
      (try norm_num [value] at min7)
      (try norm_num [value] at min8)
      native_padded_allocation h using (![({0} : Finset Good),({3,4,5} : Finset Good),({1,7} : Finset Good),({2,6,8} : Finset Good)] : Agent → Finset Good)
    have eraseExact : (({2,6,7,8} : Finset Good).erase 7) = {2,6,8} := by decide
    apply mixed 7 (by decide) aGuard minimum
    · simpa only [eraseExact] using paid'
    · simpa only [eraseExact] using bFail
    · simpa only [eraseExact] using (lt_of_not_ge transfer)
  · have paid' : v 2 1 < value v 2 ({2,6,7} : Finset Good) := by
      change v 2 1 < value v 2 (({2,6,7,8} : Finset Good).erase 8) at paid
      have split : (({2,6,7,8} : Finset Good).erase 8) = {2,6,7} := by decide
      rwa [split] at paid
    by_cases bChoice : max (v 1 3 + v 1 4) (max (v 1 3 + v 1 5) (v 1 4 + v 1 5)) ≤ max (value v 1 ({2,6,7} : Finset Good)) (v 1 1 + v 1 8)
    · by_cases chooseW : value v 1 ({2,6,7} : Finset Good) ≤ v 1 1 + v 1 8
      · rw [max_eq_right chooseW] at bChoice
        (try norm_num [value] at debt)
        (try norm_num [value] at choice)
        (try norm_num [value] at paid')
        (try norm_num [value] at chooseW)
        (try norm_num [value] at chooseT)
        (try norm_num [value] at transfer)
        (try norm_num [value] at bChoice)
        (try norm_num [value] at bTpaid)
        (try norm_num [value] at bWpaid)
        (try norm_num [value] at min2)
        (try norm_num [value] at min6)
        (try norm_num [value] at min7)
        (try norm_num [value] at min8)
        native_padded_allocation h using (![({0} : Finset Good),({1,8} : Finset Good),({2,6,7} : Finset Good),({3,4,5} : Finset Good)] : Agent → Finset Good)
      · have chooseT : v 1 1 + v 1 8 ≤ value v 1 ({2,6,7} : Finset Good) := (lt_of_not_ge chooseW).le
        rw [max_eq_left chooseT] at bChoice
        (try norm_num [value] at debt)
        (try norm_num [value] at choice)
        (try norm_num [value] at paid')
        (try norm_num [value] at chooseW)
        (try norm_num [value] at chooseT)
        (try norm_num [value] at transfer)
        (try norm_num [value] at bChoice)
        (try norm_num [value] at bTpaid)
        (try norm_num [value] at bWpaid)
        (try norm_num [value] at min2)
        (try norm_num [value] at min6)
        (try norm_num [value] at min7)
        (try norm_num [value] at min8)
        native_padded_allocation h using (![({0} : Finset Good),({2,6,7} : Finset Good),({1,8} : Finset Good),({3,4,5} : Finset Good)] : Agent → Finset Good)
    have bFail : max (value v 1 ({2,6,7} : Finset Good)) (v 1 1 + v 1 8) < max (v 1 3 + v 1 4) (max (v 1 3 + v 1 5) (v 1 4 + v 1 5)) := lt_of_not_ge bChoice
    have bT : value v 1 ({2,6,7} : Finset Good) < max (v 1 3 + v 1 4) (max (v 1 3 + v 1 5) (v 1 4 + v 1 5)) := (le_max_left _ _).trans_lt bFail
    have bW : v 1 1 + v 1 8 < max (v 1 3 + v 1 4) (max (v 1 3 + v 1 5) (v 1 4 + v 1 5)) := (le_max_right _ _).trans_lt bFail
    have bTpaid := bT.trans_le headWhole
    have bWpaid := bW.trans_le headWhole
    by_cases transfer : v 3 3 + v 3 4 ≤ value v 3 ({2,6,7} : Finset Good)
    · (try norm_num [value] at debt)
      (try norm_num [value] at choice)
      (try norm_num [value] at paid')
      (try norm_num [value] at chooseW)
      (try norm_num [value] at chooseT)
      (try norm_num [value] at transfer)
      (try norm_num [value] at bChoice)
      (try norm_num [value] at bTpaid)
      (try norm_num [value] at bWpaid)
      (try norm_num [value] at min2)
      (try norm_num [value] at min6)
      (try norm_num [value] at min7)
      (try norm_num [value] at min8)
      native_padded_allocation h using (![({0} : Finset Good),({3,4,5} : Finset Good),({1,8} : Finset Good),({2,6,7} : Finset Good)] : Agent → Finset Good)
    have eraseExact : (({2,6,7,8} : Finset Good).erase 8) = {2,6,7} := by decide
    apply mixed 8 (by decide) aGuard minimum
    · simpa only [eraseExact] using paid'
    · simpa only [eraseExact] using bFail
    · simpa only [eraseExact] using (lt_of_not_ge transfer)

end Pro211HigherCap
