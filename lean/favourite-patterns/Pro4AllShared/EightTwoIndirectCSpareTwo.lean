import Pro4AllShared.EightTwoIndirectBank

/-! Exact C-side cashing after an indirect A→D→C crossing.
Given A's actual 5+1 and a real C-paid pair F from the four-good bank, pad
the released original 4+8 pair for B with the actual unused T mark 2.
No positivity of 3 is used, and no refunds outside the inventory occur. -/
namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation
set_option maxHeartbeats 4000000

theorem complete_safe_two_indirect_C_charged_pad_spare_two
    {v : Valuation} {f : Agent → ℝ} {F : Finset Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hmix : SafeMixed v)
    (hF : F ⊆ indirectRefundBank 1) (h2 : F.card = 2) (h2F : (2 : Good) ∉ F)
    (hA0 : v 0 0 ≤ value v 0 (safeOld 0))
    (hA : value v 0 (safeOld 0) < value v 0 ({5,1} : Finset Good))
    (hPA : value v 0 (safeOld 1) ≤ value v 0 (safeOld 0))
    (hXA : v 0 8 ≤ v 0 2)
    (hC0 : v 2 0 ≤ value v 2 ({4,8} : Finset Good))
    (hC : value v 2 ({4,8} : Finset Good) < value v 2 F)
    (hCpad : v 2 4 + v 2 2 ≤ value v 2 F)
    (hB : min (value v 1 (safeOld 1)) (v 1 0) ≤ value v 1 {4,8,2})
    (hDlow : value v 3 (safeOld 3) < v 3 0) :
    HasCompleteEFX v := by
  by_contra hNo
  have hdF (H : Finset Good) (hd : Disjoint (indirectRefundBank 1) H)
      (hAH : Disjoint ({5,1} : Finset Good) H)
      (hEH : Disjoint ({0} : Finset Good) H) (hcard : H.card = 2) :
      value v 3 H ≤ value v 3 (safeOld 3) := by
    by_contra! hv
    let Y : Agent → Finset Good := ![{5,1},{0},F,H]
    have hF0 : Disjoint F {0} := by
      exact Finset.disjoint_left.mpr (fun g hg h0 => Finset.disjoint_left.mp
        (show Disjoint (indirectRefundBank 1) {0} by decide) (hF hg) h0)
    have hAF : Disjoint ({5,1} : Finset Good) F := by
      exact Finset.disjoint_left.mpr (fun g hg hf' => Finset.disjoint_left.mp
        (show Disjoint ({5,1} : Finset Good) (indirectRefundBank 1) by decide) hg (hF hf'))
    have hFH : Disjoint F H :=
      Finset.disjoint_left.mpr (fun g hg hH => Finset.disjoint_left.mp hd (hF hg) hH)
    have hdis := safe_four_vector_disjoint (show Disjoint ({5,1} : Finset Good) {0} by decide)
        hAF hAH hF0.symm hEH hFH
    have hsz : ∀ i, i ≠ 1 → (Y i).card = 2 := by
      intro i hi
      fin_cases i
      · exact (show ({5,1} : Finset Good).card = 2 from by decide)
      · exact False.elim (hi rfl)
      · exact h2
      · exact hcard
    have h0 : v 0 0 ≤ value v 0 (Y 0) := hA0.trans hA.le
    have h1 : v 1 0 ≤ value v 1 (Y 1) := by simp [Y,value]
    have h2' : v 2 0 ≤ value v 2 (Y 2) := hC0.trans hC.le
    have hfloor : ∀ i, f i ≤ value v i (Y i) := by
      intro i
      fin_cases i
      · exact (localFloor_below_common he hf 0).trans h0
      · exact (localFloor_below_common he hf 1).trans h1
      · exact (localFloor_below_common he hf 2).trans h2'
      · exact (hm.state.floor 3).trans hv.le
    have h7 := seven_of_disjoint_pair_floors hn hf hdis (show Y 1 = {0} from rfl) hsz hfloor
    apply hNo
    apply hm.complete_of_deficient_seven hn he hf h7 hDlow
    · intro i hi
      fin_cases i
      · exact h0
      · exact h1
      · exact h2'
      · exact False.elim (hi rfl)
    · exact hv
  have hD48 := hdF {4,8} (by decide) (by decide) (by decide) (by decide)
  -- The second candidate D pair is disjoint from F because the pad is
  -- the literal unused 2, not merely equal in price to an unused item.
  have hD43 : value v 3 ({4,2} : Finset Good) ≤ value v 3 (safeOld 3) := by
    by_contra! hbad
    let Z : Agent → Finset Good := ![{5,1},{0},F,{4,2}]
    have hAF : Disjoint ({5,1} : Finset Good) F := by
      exact Finset.disjoint_left.mpr (fun g hg hf' => Finset.disjoint_left.mp
        (show Disjoint ({5,1} : Finset Good) (indirectRefundBank 1) by decide) hg (hF hf'))
    have h0F : Disjoint ({0} : Finset Good) F := by
      exact Finset.disjoint_left.mpr (fun g hg hf' => Finset.disjoint_left.mp
        (show Disjoint ({0} : Finset Good) (indirectRefundBank 1) by decide) hg (hF hf'))
    have hF43 : Disjoint F ({4,2} : Finset Good) := by
      apply Finset.disjoint_left.mpr
      intro g hg hh
      have hh' : g = 4 ∨ g = 2 := by simpa using hh
      rcases hh' with h | h
      · subst g; exact (show (4 : Good) ∉ indirectRefundBank 1 by decide) (hF hg)
      · subst g; exact h2F hg
    have hdis : ∀ i j, i ≠ j → Disjoint (Z i) (Z j) :=
      safe_four_vector_disjoint (by decide) hAF (by decide) h0F (by decide) hF43
    have hsz : ∀ i, i ≠ 1 → (Z i).card = 2 := by
      intro i hi
      fin_cases i
      · exact (show ({5,1} : Finset Good).card = 2 from by decide)
      · exact False.elim (hi rfl)
      · exact h2
      · exact (show ({4,2} : Finset Good).card = 2 from by decide)
    have h0 : v 0 0 ≤ value v 0 (Z 0) := hA0.trans hA.le
    have h1 : v 1 0 ≤ value v 1 (Z 1) := by simp [Z,value]
    have h2' : v 2 0 ≤ value v 2 (Z 2) := hC0.trans hC.le
    have hfloor : ∀ i, f i ≤ value v i (Z i) := by
      intro i
      fin_cases i
      · exact (localFloor_below_common he hf 0).trans h0
      · exact (localFloor_below_common he hf 1).trans h1
      · exact (localFloor_below_common he hf 2).trans h2'
      · exact (hm.state.floor 3).trans hbad.le
    have h7 := seven_of_disjoint_pair_floors hn hf hdis (show Z 1 = {0} from rfl) hsz hfloor
    apply hNo
    apply hm.complete_of_deficient_seven hn he hf h7 hDlow
    · intro i hi
      fin_cases i
      · exact h0
      · exact h1
      · exact h2'
      · exact False.elim (hi rfl)
    · exact hbad
  let Y : Agent → Finset Good := ![{5,1},{4,8,2},F,{0}]
  have hD : v 3 0 ≤ value v 3 (Y 3) := by simp [Y,value]
  have hD3 := hmix 3 2 (by decide)
  have hC3 := hmix 2 2 (by decide)
  have hA3 := hmix 0 2 (by decide)
  have hN2 := hn 0 3
  have hfloor : ∀ i, f i ≤ value v i (Y i) := by
    intro i
    fin_cases i
    · exact (hm.state.floor 0).trans hA.le
    · exact (le_min (hm.state.floor 1) (localFloor_below_common he hf 1)).trans hB
    · exact (localFloor_below_common he hf 2).trans (hC0.trans hC.le)
    · exact (localFloor_below_common he hf 3).trans hD
  have hheads : ∀ i, i ≠ 1 → HeadBound v i (Y 1) (value v i (Y i)) := by
    intro i hi g hg
    fin_cases i <;> norm_num at hi
    all_goals fin_cases g <;> norm_num [Y] at hg
    all_goals
      norm_num [Y,safeOld,value] at hPA hA hC hC0 hCpad hD48 hD43 hDlow hD3 hC3 hA3 ⊢ <;>
      linarith
  have hAF : Disjoint ({5,1} : Finset Good) F := by
    exact Finset.disjoint_left.mpr (fun g hg hf' => Finset.disjoint_left.mp
      (show Disjoint ({5,1} : Finset Good) (indirectRefundBank 1) by decide) hg (hF hf'))
  have hF0 : Disjoint F ({0} : Finset Good) := by
    exact Finset.disjoint_left.mpr (fun g hg h0 => Finset.disjoint_left.mp
      (show Disjoint (indirectRefundBank 1) ({0} : Finset Good) by decide) (hF hg) h0)
  have htF : Disjoint ({4,8,2} : Finset Good) F := by
    apply Finset.disjoint_left.mpr
    intro g hg hh
    have hh' : g = 4 ∨ g = 8 ∨ g = 2 := by simpa using hg
    rcases hh' with h | h | h
    · subst g; exact (show (4 : Good) ∉ indirectRefundBank 1 by decide) (hF hh)
    · subst g; exact (show (8 : Good) ∉ indirectRefundBank 1 by decide) (hF hh)
    · subst g; exact h2F hh
  have hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) :=
    safe_four_vector_disjoint (by decide) hAF (by decide) htF (by decide) hF0
  have hsz : ∀ i, i ≠ 3 → (Y i).card = if i = 1 then 3 else 2 := by
    intro i hi
    fin_cases i
    · exact (show ({5,1} : Finset Good).card = 2 from by decide)
    · exact (show ({4,8,2} : Finset Good).card = 3 from by decide)
    · exact h2
    · exact False.elim (hi rfl)
  obtain ⟨y,hY⟩ := safe_eight_of_receipt_heads hn hf hdis
    (show Y 3 = {0} from rfl) (by decide : (1 : Agent) ≠ 3) hsz hfloor hheads
  apply hm.no_clipped_progress hY
  · intro i
    fin_cases i
    · exact min_le_min hA.le le_rfl
    · exact le_min hB (min_le_right _ _)
    · exact (min_le_right _ _).trans (le_min (hC0.trans hC.le) le_rfl)
    · exact (min_le_right _ _).trans (le_min hD le_rfl)
  · exact ⟨3, lt_of_lt_of_le ((min_le_left _ _).trans_lt hDlow) (le_min hD le_rfl)⟩

#print axioms Pro4AllShared.complete_safe_two_indirect_C_charged_pad_spare_two
end Pro4AllShared
