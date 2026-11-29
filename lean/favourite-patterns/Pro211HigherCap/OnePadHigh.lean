import Pro211HigherCap.OnePadScalar
import Pro211HigherCap.UpperHighQuartet

/-!
# The high D rank band of the upper C gap

Pinned route: "The high D rank band" of
three-anchors-upper-c-gap-native-d-bands.md at
21ec19824fc1bc2f7b8c2d1597c4aaee30ecfc24.

Every leaf constructs a complete allocation of the nine physical labels.
The native_allocation tactic enumerates every available physical deletion,
including deletions whose value at the observer is zero. All arithmetic is
proved inside Lean by simplification and linarith. There are no temporary
endpoint parameters in this module.

UNCHECKED source for Lean 4.36.0 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
-/

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

macro "native_high_allocation " h:term " using " X:term : tactic =>
  `(tactic| (
    refine ⟨$X, by unfold EFXThirdMethod.Foundation.Complete ExistsUnique; decide, ?_⟩
    intro i j g hg
    by_cases hij : i = j
    · subst j
      exact value_erase_le _ ($h).nonnegative i _ g hg
    · fin_cases i <;> fin_cases j
      all_goals try exact (hij rfl).elim
      all_goals simp at hg
      all_goals (repeat' first | subst g | rcases hg with hg | hg)
      all_goals simp [EFXThirdMethod.Foundation.value,EFXFourThird.threeAnchors]
      all_goals first | native_row_linarith $h | linarith
  ))

/- Complete the high D band in the C upper gap, without any B purchase
hypothesis. The high-band hypothesis is on all physical outside triples. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem one_pad_high_complete
    {v : Valuation} (h : NativeNumeric v) (one : NativeOnePad v)
    (rank : COutsideRank v)
    (upper : v 2 5 + v 2 6 - v 2 7 < v 2 1 - v 2 2)
    (high : ∀ T : Finset Good,
      T ⊆ ({5,6,7,8} : Finset Good) → T.card = 3 →
      value v 3 T ≤ v 3 3 + v 3 4 - v 3 2) :
    HasCompleteEFX v := by
  classical
  native_numeric_facts h
  rcases rank with ⟨r56,r67,r78⟩
  have d5 := one 5 (by decide)
  have d6 := one 6 (by decide)
  have d7 := one 7 (by decide)
  have d8 := one 8 (by decide)
  have dh567 : v 3 5 + v 3 6 + v 3 7 ≤ v 3 3 + v 3 4 - v 3 2 := by
    simpa [value,add_assoc] using high ({5,6,7} : Finset Good) (by decide) (by decide)
  have dh568 : v 3 5 + v 3 6 + v 3 8 ≤ v 3 3 + v 3 4 - v 3 2 := by
    simpa [value,add_assoc] using high ({5,6,8} : Finset Good) (by decide) (by decide)
  have dh578 : v 3 5 + v 3 7 + v 3 8 ≤ v 3 3 + v 3 4 - v 3 2 := by
    simpa [value,add_assoc] using high ({5,7,8} : Finset Good) (by decide) (by decide)
  have dh678 : v 3 6 + v 3 7 + v 3 8 ≤ v 3 3 + v 3 4 - v 3 2 := by
    simpa [value,add_assoc] using high ({6,7,8} : Finset Good) (by decide) (by decide)
  have cz5 : v 2 2 + v 2 5 ≤ v 2 1 := by linarith
  have cz6 : v 2 2 + v 2 6 ≤ v 2 1 := by linarith
  have cz7 : v 2 2 + v 2 7 ≤ v 2 1 := by linarith
  have cz8 : v 2 2 + v 2 8 ≤ v 2 1 := by linarith

  -- Same physical triplet witness as in OnePadUpper. The complement's
  -- two labels pad the other shared row and C; D retains its native pair.
  have ordinary : ∀ t : Good, 5≤t.val → v 2 2+v 2 t≤v 2 1 := by
    intro t ht
    have physical : ∀ a : Good, 5≤a.val → a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by decide
    rcases physical t ht with rfl|rfl|rfl|rfl <;> assumption
  by_cases aDebt : ∃ T : Finset Good, T⊆upperStock ∧ T.card=3 ∧ v 0 0<value v 0 T
  · obtain ⟨T,hs,hc,hp⟩ := aDebt
    exact upper_paid_triplet h one ordinary 0 1 (Or.inl rfl) (Or.inr rfl) (by decide) T hs hc hp
  by_cases bDebt : ∃ T : Finset Good, T⊆upperStock ∧ T.card=3 ∧ v 1 0<value v 1 T
  · obtain ⟨T,hs,hc,hp⟩ := bDebt
    exact upper_paid_triplet h one ordinary 1 0 (Or.inr rfl) (Or.inl rfl) (by decide) T hs hc hp
  have aCap : NativeZThreeCap v 0 := by
    intro T sub card
    by_contra! raw
    exact aDebt ⟨T,sub,card,raw⟩
  have bCap : NativeZThreeCap v 1 := by
    intro T sub card
    by_contra! raw
    exact bDebt ⟨T,sub,card,raw⟩
  have a256 : v 0 2+v 0 5+v 0 6≤v 0 0 := by
    simpa [value,add_assoc] using aCap ({2,5,6}:Finset Good) (by decide) (by decide)
  have a257 : v 0 2+v 0 5+v 0 7≤v 0 0 := by
    simpa [value,add_assoc] using aCap ({2,5,7}:Finset Good) (by decide) (by decide)
  have a258 : v 0 2+v 0 5+v 0 8≤v 0 0 := by
    simpa [value,add_assoc] using aCap ({2,5,8}:Finset Good) (by decide) (by decide)
  have a267 : v 0 2+v 0 6+v 0 7≤v 0 0 := by
    simpa [value,add_assoc] using aCap ({2,6,7}:Finset Good) (by decide) (by decide)
  have a268 : v 0 2+v 0 6+v 0 8≤v 0 0 := by
    simpa [value,add_assoc] using aCap ({2,6,8}:Finset Good) (by decide) (by decide)
  have a278 : v 0 2+v 0 7+v 0 8≤v 0 0 := by
    simpa [value,add_assoc] using aCap ({2,7,8}:Finset Good) (by decide) (by decide)
  have a567 : v 0 5+v 0 6+v 0 7≤v 0 0 := by
    simpa [value,add_assoc] using aCap ({5,6,7}:Finset Good) (by decide) (by decide)
  have a568 : v 0 5+v 0 6+v 0 8≤v 0 0 := by
    simpa [value,add_assoc] using aCap ({5,6,8}:Finset Good) (by decide) (by decide)
  have a578 : v 0 5+v 0 7+v 0 8≤v 0 0 := by
    simpa [value,add_assoc] using aCap ({5,7,8}:Finset Good) (by decide) (by decide)
  have a678 : v 0 6+v 0 7+v 0 8≤v 0 0 := by
    simpa [value,add_assoc] using aCap ({6,7,8}:Finset Good) (by decide) (by decide)
  have b256 : v 1 2+v 1 5+v 1 6≤v 1 0 := by
    simpa [value,add_assoc] using bCap ({2,5,6}:Finset Good) (by decide) (by decide)
  have b257 : v 1 2+v 1 5+v 1 7≤v 1 0 := by
    simpa [value,add_assoc] using bCap ({2,5,7}:Finset Good) (by decide) (by decide)
  have b258 : v 1 2+v 1 5+v 1 8≤v 1 0 := by
    simpa [value,add_assoc] using bCap ({2,5,8}:Finset Good) (by decide) (by decide)
  have b267 : v 1 2+v 1 6+v 1 7≤v 1 0 := by
    simpa [value,add_assoc] using bCap ({2,6,7}:Finset Good) (by decide) (by decide)
  have b268 : v 1 2+v 1 6+v 1 8≤v 1 0 := by
    simpa [value,add_assoc] using bCap ({2,6,8}:Finset Good) (by decide) (by decide)
  have b278 : v 1 2+v 1 7+v 1 8≤v 1 0 := by
    simpa [value,add_assoc] using bCap ({2,7,8}:Finset Good) (by decide) (by decide)
  have b567 : v 1 5+v 1 6+v 1 7≤v 1 0 := by
    simpa [value,add_assoc] using bCap ({5,6,7}:Finset Good) (by decide) (by decide)
  have b568 : v 1 5+v 1 6+v 1 8≤v 1 0 := by
    simpa [value,add_assoc] using bCap ({5,6,8}:Finset Good) (by decide) (by decide)
  have b578 : v 1 5+v 1 7+v 1 8≤v 1 0 := by
    simpa [value,add_assoc] using bCap ({5,7,8}:Finset Good) (by decide) (by decide)
  have b678 : v 1 6+v 1 7+v 1 8≤v 1 0 := by
    simpa [value,add_assoc] using bCap ({6,7,8}:Finset Good) (by decide) (by decide)

  have erase2 : upperStock.erase 2=({5,6,7,8}:Finset Good) := by
    unfold upperStock
    decide
  have erase5 : upperStock.erase 5=({2,6,7,8}:Finset Good) := by
    unfold upperStock
    decide
  have erase6 : upperStock.erase 6=({2,5,7,8}:Finset Good) := by
    unfold upperStock
    decide
  have erase7 : upperStock.erase 7=({2,5,6,8}:Finset Good) := by
    unfold upperStock
    decide
  have erase8 : upperStock.erase 8=({2,5,6,7}:Finset Good) := by
    unfold upperStock
    decide
  have dAll : ∀ T : Finset Good, T⊆upperStock → T.card=3 →
      value v 3 T≤v 3 3+v 3 4 := by
    intro T sub card
    rcases native_Z3_cases T sub card with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp [value] <;> linarith

  -- The ordinary upper-gap scalar cut pays every wide head directly.
  by_cases scalar : v 2 1 - v 2 2 ≤ v 2 5 + v 2 6 + v 2 8
  ·
    refine upper_high_C_chooser h 7 (by unfold upperStock; decide) ?_ ?_ aCap dAll
    · rw [erase7]
      simp [value]
      linarith
    · rw [erase7]
      intro g gg
      simp only [Finset.mem_insert,Finset.mem_singleton] at gg
      rcases gg with rfl|rfl|rfl|rfl <;> simp [value] <;> linarith
  have mixed : v 2 2 + v 2 5 + v 2 6 ≤ v 2 1 := by linarith

  -- If C buys the greatest pure Z triple, it buys all Z triples.
  by_cases pure : v 2 5 + v 2 6 + v 2 7 ≤ v 2 1
  · have cAll : ∀ T : Finset Good, T⊆upperStock → T.card=3 → value v 2 T≤v 2 1 := by
      intro T sub card
      rcases native_Z3_cases T sub card with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals simp [value] <;> linarith
    by_cases aWide : ∃ s∈upperStock, v 0 0<value v 0 (upperStock.erase s)
    · obtain ⟨s,hs,dp⟩ := aWide
      exact upper_high_present_A h s hs dp bCap cAll dAll
    by_cases cWide : ∃ s∈upperStock, v 2 1<value v 2 (upperStock.erase s)
    · obtain ⟨s,hs,dp⟩ := cWide
      refine upper_high_C_chooser h s hs dp.le ?_ aCap dAll
      intro g hg
      have hc : ((upperStock.erase s).erase g).card=3 := by
        rw [Finset.card_erase_of_mem hg,Finset.card_erase_of_mem hs,
          show upperStock.card=5 by unfold upperStock; decide]
      have b := cAll _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) hc
      have ps : value v 2 ({1,s}:Finset Good)=v 2 1+v 2 s :=
        value_physical_pair v 2 (Ne.symm ((upper_stock_avoids s hs).2.1))
      rw [ps]
      linarith [h.nonnegative 2 s]
    have aWide2 : v 0 5+v 0 6+v 0 7+v 0 8≤v 0 0 := by
      have raw : value v 0 (upperStock.erase 2)≤v 0 0 := by
        apply le_of_not_gt
        intro fee
        exact aWide ⟨2,by unfold upperStock; decide,fee⟩
      rw [erase2] at raw
      simpa [value,add_assoc] using raw
    have aWide5 : v 0 2+v 0 6+v 0 7+v 0 8≤v 0 0 := by
      have raw : value v 0 (upperStock.erase 5)≤v 0 0 := by
        apply le_of_not_gt
        intro fee
        exact aWide ⟨5,by unfold upperStock; decide,fee⟩
      rw [erase5] at raw
      simpa [value,add_assoc] using raw
    have aWide6 : v 0 2+v 0 5+v 0 7+v 0 8≤v 0 0 := by
      have raw : value v 0 (upperStock.erase 6)≤v 0 0 := by
        apply le_of_not_gt
        intro fee
        exact aWide ⟨6,by unfold upperStock; decide,fee⟩
      rw [erase6] at raw
      simpa [value,add_assoc] using raw
    have aWide7 : v 0 2+v 0 5+v 0 6+v 0 8≤v 0 0 := by
      have raw : value v 0 (upperStock.erase 7)≤v 0 0 := by
        apply le_of_not_gt
        intro fee
        exact aWide ⟨7,by unfold upperStock; decide,fee⟩
      rw [erase7] at raw
      simpa [value,add_assoc] using raw
    have aWide8 : v 0 2+v 0 5+v 0 6+v 0 7≤v 0 0 := by
      have raw : value v 0 (upperStock.erase 8)≤v 0 0 := by
        apply le_of_not_gt
        intro fee
        exact aWide ⟨8,by unfold upperStock; decide,fee⟩
      rw [erase8] at raw
      simpa [value,add_assoc] using raw
    have cWide2 : v 2 5+v 2 6+v 2 7+v 2 8≤v 2 1 := by
      have raw : value v 2 (upperStock.erase 2)≤v 2 1 := by
        apply le_of_not_gt
        intro fee
        exact cWide ⟨2,by unfold upperStock; decide,fee⟩
      rw [erase2] at raw
      simpa [value,add_assoc] using raw
    have cWide5 : v 2 2+v 2 6+v 2 7+v 2 8≤v 2 1 := by
      have raw : value v 2 (upperStock.erase 5)≤v 2 1 := by
        apply le_of_not_gt
        intro fee
        exact cWide ⟨5,by unfold upperStock; decide,fee⟩
      rw [erase5] at raw
      simpa [value,add_assoc] using raw
    have cWide6 : v 2 2+v 2 5+v 2 7+v 2 8≤v 2 1 := by
      have raw : value v 2 (upperStock.erase 6)≤v 2 1 := by
        apply le_of_not_gt
        intro fee
        exact cWide ⟨6,by unfold upperStock; decide,fee⟩
      rw [erase6] at raw
      simpa [value,add_assoc] using raw
    have cWide7 : v 2 2+v 2 5+v 2 6+v 2 8≤v 2 1 := by
      have raw : value v 2 (upperStock.erase 7)≤v 2 1 := by
        apply le_of_not_gt
        intro fee
        exact cWide ⟨7,by unfold upperStock; decide,fee⟩
      rw [erase7] at raw
      simpa [value,add_assoc] using raw
    have cWide8 : v 2 2+v 2 5+v 2 6+v 2 7≤v 2 1 := by
      have raw : value v 2 (upperStock.erase 8)≤v 2 1 := by
        apply le_of_not_gt
        intro fee
        exact cWide ⟨8,by unfold upperStock; decide,fee⟩
      rw [erase8] at raw
      simpa [value,add_assoc] using raw
    by_cases choose : v 1 3 + v 1 4 ≤ v 1 2 + v 1 5 + v 1 6 + v 1 7 + v 1 8
    · native_high_allocation h using
        (![{0}, {2,5,6,7,8}, {1}, {3,4}] : Agent → Finset Good)
    · native_high_allocation h using
        (![{0}, {3,4}, {1}, {2,5,6,7,8}] : Agent → Finset Good)

  -- Only a strictly paid pure triple remains. Its cheapest atom exceeds z.
  have paidT : v 2 1 < v 2 5 + v 2 6 + v 2 7 := lt_of_not_ge pure
  have cOverZ : v 2 2 < v 2 7 := by linarith
  have native3 : v 2 2 + v 2 3 ≤ v 2 1 := by linarith
  have native4 : v 2 2 + v 2 4 ≤ v 2 1 := by linarith

  -- Theta is T_C - y_C. Each affordable pad gives a C scalar cut.
  by_cases thetaD : v 2 5 + v 2 6 + v 2 7 - v 2 1 ≤ v 2 8
  ·
    refine upper_high_C_chooser h 8 (by unfold upperStock; decide) ?_ ?_ aCap dAll
    · rw [erase8]
      simp [value]
      linarith
    · rw [erase8]
      intro g gg
      simp only [Finset.mem_insert,Finset.mem_singleton] at gg
      rcases gg with rfl|rfl|rfl|rfl <;> simp [value] <;> linarith
  by_cases thetaZ : v 2 5 + v 2 6 + v 2 7 - v 2 1 ≤ v 2 2
  ·
    refine upper_high_C_chooser h 2 (by unfold upperStock; decide) ?_ ?_ aCap dAll
    · rw [erase2]
      simp [value]
      linarith
    · rw [erase2]
      intro g gg
      simp only [Finset.mem_insert,Finset.mem_singleton] at gg
      rcases gg with rfl|rfl|rfl|rfl <;> simp [value] <;> linarith

  -- The T | y+z+d scalar is available when D buys the actual y+z head.
  by_cases dYZ : v 3 1 + v 3 2 ≤ v 3 3 + v 3 4
  · by_cases aYZ : v 0 0 < v 0 1 + v 0 2
    · native_high_allocation h using
        (![{1,2}, {0,8}, {5,6,7}, {3,4}] : Agent → Finset Good)
    by_cases aYD : v 0 0 < v 0 1 + v 0 8
    · native_high_allocation h using
        (![{1,8}, {0,2}, {5,6,7}, {3,4}] : Agent → Finset Good)
    by_cases choose : v 1 5 + v 1 6 + v 1 7 ≤ v 1 1 + v 1 2 + v 1 8
    · native_high_allocation h using
        (![{0}, {1,2,8}, {5,6,7}, {3,4}] : Agent → Finset Good)
    · native_high_allocation h using
        (![{0}, {5,6,7}, {1,2,8}, {3,4}] : Agent → Finset Good)

  -- D's refusal makes its bare z floor buy every pure head of T.
  have dPure : v 3 5 + v 3 6 + v 3 7 ≤ v 3 2 := by linarith
  by_cases nativeOrder : v 1 3 ≤ v 1 4
  · -- Here q=4 and p=3. Test the actual z+d head before the scalar choice.
    by_cases tariff : v 1 1 + v 1 4 < v 1 2 + v 1 8
    · native_high_allocation h using
        (![{0}, {2,8,5}, {1,6}, {3,4,7}] : Agent → Finset Good)
    by_cases aNative : v 0 0 < v 0 2 + v 0 3
    · native_high_allocation h using
        (![{1,3}, {0,4}, {5,6,7}, {2,8}] : Agent → Finset Good)
    by_cases choose : v 1 5 + v 1 6 + v 1 7 ≤ v 1 1 + v 1 4
    · native_high_allocation h using
        (![{0}, {1,4}, {5,6,7}, {2,3,8}] : Agent → Finset Good)
    · native_high_allocation h using
        (![{0}, {5,6,7}, {1,4}, {2,3,8}] : Agent → Finset Good)
  · -- Here q=3 and p=4; the physical allocations are the symmetric tariff.
    by_cases tariff : v 1 1 + v 1 3 < v 1 2 + v 1 8
    · native_high_allocation h using
        (![{0}, {2,8,5}, {1,6}, {3,4,7}] : Agent → Finset Good)
    by_cases aNative : v 0 0 < v 0 2 + v 0 4
    · native_high_allocation h using
        (![{1,4}, {0,3}, {5,6,7}, {2,8}] : Agent → Finset Good)
    by_cases choose : v 1 5 + v 1 6 + v 1 7 ≤ v 1 1 + v 1 3
    · native_high_allocation h using
        (![{0}, {1,3}, {5,6,7}, {2,4,8}] : Agent → Finset Good)
    · native_high_allocation h using
        (![{0}, {5,6,7}, {1,3}, {2,4,8}] : Agent → Finset Good)

end Pro211HigherCap
