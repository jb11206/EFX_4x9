import Pro4AllShared.EightSoleCBase
import Pro4AllShared.StaticPhysicalProof

/-!
# C-safe physical append with either status at D

This strengthens the pinned Chapter-13 append using the same physical
fee moves and the already established clipped seven revival. A paid
reserve need only retain D's old receipt. If D was deficient, a forced
native R strictly raises its clip; if D was funded, B's physical 2-to-3
tie-break handles a zero-valued append. No W0 or alternate EFX theorem
is assumed. UNCHECKED SOURCE.
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem sole_c_clipped_seven
    {v : Valuation} {f : Agent → ℝ} {Y : Agent → Finset Good} {r : Agent}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hBdef : value v 1 {4,5} < v 1 0)
    (hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j))
    (hbare : Y r = {0}) (hsizes : ∀ i, i ≠ r → (Y i).card = 2)
    (hA : v 0 0 ≤ value v 0 (Y 0))
    (hC : v 2 0 ≤ value v 2 (Y 2))
    (hD : value v 3 {6,7} ≤ value v 3 (Y 3))
    (hBgain : value v 1 {4,5} < value v 1 (Y 1)) : HasCompleteEFX v := by
  have floor : ∀ i, f i ≤ value v i (Y i) := by
    intro i
    fin_cases i
    · exact (localFloor_below_common he hf 0).trans hA
    · exact (hm.state.floor 1).trans hBgain.le
    · exact (localFloor_below_common he hf 2).trans hC
    · exact (hm.state.floor 3).trans hD
  have h7 := seven_of_disjoint_pair_floors hn hf hdis hbare hsizes floor
  apply hm.complete_of_clipped_seven hn he hf h7
  · intro i
    fin_cases i
    · exact (min_le_right _ _).trans (le_min hA le_rfl)
    · exact min_le_min hBgain.le le_rfl
    · exact (min_le_right _ _).trans (le_min hC le_rfl)
    · exact min_le_min hD le_rfl
  · refine ⟨1, ?_⟩
    change min (value v 1 {4,5}) (v 1 0) < min (value v 1 (Y 1)) (v 1 0)
    rw [min_eq_left hBdef.le]
    exact lt_min hBgain hBdef

theorem sole_c_general_safe_splice_complete
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hBdef : value v 1 {4,5} < v 1 0)
    (hCnative : v 2 0 < v 2 1 + v 2 8)
    (hDP : value v 3 {4,5} ≤ value v 3 {6,7})
    (hDT : value v 3 {1,2,3} ≤ value v 3 {6,7})
    (hDfee : value v 3 {6,7} < v 3 4 + v 3 2)
    (hDorder : v 3 3 ≤ v 3 2)
    (cPs : HeadBound v 2 ({4,5,3} : Finset Good) (v 2 1 + v 2 8))
    (cQr : HeadBound v 2 ({6,7,2} : Finset Good) (v 2 1 + v 2 8)) :
    HasCompleteEFX v := by
  classical
  by_contra hNo
  have n00 := hn 0 0
  have n01 := hn 0 1
  have n02 := hn 0 2
  have n03 := hn 0 3
  have n04 := hn 0 4
  have n05 := hn 0 5
  have n06 := hn 0 6
  have n07 := hn 0 7
  have n08 := hn 0 8
  have fl0 := hm.state.floor 0
  have ef0 := localFloor_below_common he hf 0
  have n10 := hn 1 0
  have n11 := hn 1 1
  have n12 := hn 1 2
  have n13 := hn 1 3
  have n14 := hn 1 4
  have n15 := hn 1 5
  have n16 := hn 1 6
  have n17 := hn 1 7
  have n18 := hn 1 8
  have fl1 := hm.state.floor 1
  have ef1 := localFloor_below_common he hf 1
  have n20 := hn 2 0
  have n21 := hn 2 1
  have n22 := hn 2 2
  have n23 := hn 2 3
  have n24 := hn 2 4
  have n25 := hn 2 5
  have n26 := hn 2 6
  have n27 := hn 2 7
  have n28 := hn 2 8
  have fl2 := hm.state.floor 2
  have ef2 := localFloor_below_common he hf 2
  have n30 := hn 3 0
  have n31 := hn 3 1
  have n32 := hn 3 2
  have n33 := hn 3 3
  have n34 := hn 3 4
  have n35 := hn 3 5
  have n36 := hn 3 6
  have n37 := hn 3 7
  have n38 := hn 3 8
  have fl3 := hm.state.floor 3
  have ef3 := localFloor_below_common he hf 3
  have bd := hBdef
  have dp := hDP
  have dt := hDT
  have df := hDfee
  norm_num [safeOld, value] at fl0 fl1 fl2 fl3 bd dp dt df
  have ap45 : v 0 4 + v 0 5 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply sole_c_clipped_seven
      (Y := (![{4,5},{0},{1,8},{6,7}] : Agent → Finset Good))
      (r := 1) hn he hf hm hBdef (by decide) (by decide) (by decide)
    · norm_num [value] <;> linarith
    · norm_num [value] <;> linarith
    · exact le_rfl
    · simpa [value] using hBdef
  have ap43 : v 0 4 + v 0 3 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply sole_c_clipped_seven
      (Y := (![{4,3},{0},{1,8},{6,7}] : Agent → Finset Good))
      (r := 1) hn he hf hm hBdef (by decide) (by decide) (by decide)
    · norm_num [value] <;> linarith
    · norm_num [value] <;> linarith
    · exact le_rfl
    · simpa [value] using hBdef
  have ap53 : v 0 5 + v 0 3 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply sole_c_clipped_seven
      (Y := (![{5,3},{0},{1,8},{6,7}] : Agent → Finset Good))
      (r := 1) hn he hf hm hBdef (by decide) (by decide) (by decide)
    · norm_num [value] <;> linarith
    · norm_num [value] <;> linarith
    · exact le_rfl
    · simpa [value] using hBdef
  have aPs : HeadBound v 0 ({4,5,3} : Finset Good) (v 0 0) := by
    intro g hg
    fin_cases g <;> (try norm_num [value] at hg) <;> norm_num [value] <;> linarith
  have aQ : v 0 6 + v 0 7 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply sole_c_clipped_seven
      (Y := (![{6,7},{0},{1,8},{4,2}] : Agent → Finset Good))
      (r := 1) hn he hf hm hBdef (by decide) (by decide) (by decide)
    · norm_num [value] <;> linarith
    · norm_num [value] <;> linarith
    · simpa [value] using hDfee.le
    · simpa [value] using hBdef
  have bQ : v 1 6 + v 1 7 ≤ v 1 4 + v 1 5 + v 1 3 := by
    by_contra! hbad
    apply hNo
    apply sole_c_clipped_seven
      (Y := (![{0},{6,7},{1,8},{4,2}] : Agent → Finset Good))
      (r := 0) hn he hf hm hBdef (by decide) (by decide) (by decide)
    · simp [value]
    · norm_num [value] <;> linarith
    · simpa [value] using hDfee.le
    · norm_num [value] <;> linarith
  by_cases h06 : v 0 6 + v 0 2 ≤ v 0 0
  swap
  · have hbad : v 0 0 < v 0 6 + v 0 2 := lt_of_not_ge h06
    by_cases hreserve : v 3 6 + v 3 7 ≤ v 3 4 + v 3 7
    · apply hNo
      apply sole_c_clipped_seven
        (Y := (![{6,2},{0},{1,8},{4,7}] : Agent → Finset Good))
        (r := 1) hn he hf hm hBdef
        (by decide) (by decide) (by decide)
      · norm_num [value] <;> linarith
      · norm_num [value] <;> linarith
      · simpa [value] using hreserve
      · norm_num [value] <;> linarith
    · have hreserve' : v 3 4 + v 3 7 < v 3 6 + v 3 7 := lt_of_not_ge hreserve
      have hDgain : value v 3 ({6,7} : Finset Good) < value v 3 {6,2} := by
        norm_num [value] <;> linarith
      let Y : Agent → Finset Good := ![{0},{4,5,3},{1,8},{6,2}]
      have floor : ∀ j, f j ≤ value v j (Y j) := by
        intro j
        fin_cases j <;> norm_num [Y, value] <;> linarith
      have heads : ∀ j, j ≠ (1 : Agent) →
          HeadBound v j (Y 1) (value v j (Y j)) := by
        intro j hj
        fin_cases j
        · simpa [Y, value] using aPs
        · exact False.elim (hj rfl)
        · simpa [Y, value] using cPs
        · intro g hg
          fin_cases g <;> (try norm_num [Y, value] at hg) <;> norm_num [Y, value] <;> linarith
      obtain ⟨x, hY⟩ := safe_eight_of_receipt_heads hn hf (Y := Y) (r := 0) (t := 1)
        (by decide) (by decide) (by decide) (by decide) floor heads
      by_cases hDfund : v 3 0 ≤ value v 3 ({6,7} : Finset Good)
      · apply hm.no_deficient_pad_with_other_rows_funded hY (s := 1)
        · exact hBdef
        · norm_num [Y, safeOld, value] <;> linarith
        · intro j hj
          fin_cases j
          · simp [Y, value]
          · exact False.elim (hj rfl)
          · simpa [Y, value] using hCnative.le
          · exact hDfund.trans hDgain.le
        · decide
      · have hDdef : value v 3 ({6,7} : Finset Good) < v 3 0 := lt_of_not_ge hDfund
        apply hm.no_clipped_progress hY
        · intro j
          fin_cases j
          · have hx : v 0 0 ≤ value v 0 (Y 0) := by simp [Y, value]
            exact (min_le_right _ _).trans (le_min hx le_rfl)
          · apply min_le_min ?_ le_rfl
            norm_num [Y, safeOld, value] <;> linarith
          · have hx : v 2 0 ≤ value v 2 (Y 2) := by simpa [Y, value] using hCnative.le
            exact (min_le_right _ _).trans (le_min hx le_rfl)
          · exact min_le_min hDgain.le le_rfl
        · refine ⟨3, ?_⟩
          change min (value v 3 {6,7}) (v 3 0) < min (value v 3 {6,2}) (v 3 0)
          rw [min_eq_left hDdef.le]
          exact lt_min hDgain hDdef
  by_cases h07 : v 0 7 + v 0 2 ≤ v 0 0
  swap
  · have hbad : v 0 0 < v 0 7 + v 0 2 := lt_of_not_ge h07
    by_cases hreserve : v 3 6 + v 3 7 ≤ v 3 4 + v 3 6
    · apply hNo
      apply sole_c_clipped_seven
        (Y := (![{7,2},{0},{1,8},{4,6}] : Agent → Finset Good))
        (r := 1) hn he hf hm hBdef
        (by decide) (by decide) (by decide)
      · norm_num [value] <;> linarith
      · norm_num [value] <;> linarith
      · simpa [value] using hreserve
      · norm_num [value] <;> linarith
    · have hreserve' : v 3 4 + v 3 6 < v 3 6 + v 3 7 := lt_of_not_ge hreserve
      have hDgain : value v 3 ({6,7} : Finset Good) < value v 3 {7,2} := by
        norm_num [value] <;> linarith
      let Y : Agent → Finset Good := ![{0},{4,5,3},{1,8},{7,2}]
      have floor : ∀ j, f j ≤ value v j (Y j) := by
        intro j
        fin_cases j <;> norm_num [Y, value] <;> linarith
      have heads : ∀ j, j ≠ (1 : Agent) →
          HeadBound v j (Y 1) (value v j (Y j)) := by
        intro j hj
        fin_cases j
        · simpa [Y, value] using aPs
        · exact False.elim (hj rfl)
        · simpa [Y, value] using cPs
        · intro g hg
          fin_cases g <;> (try norm_num [Y, value] at hg) <;> norm_num [Y, value] <;> linarith
      obtain ⟨x, hY⟩ := safe_eight_of_receipt_heads hn hf (Y := Y) (r := 0) (t := 1)
        (by decide) (by decide) (by decide) (by decide) floor heads
      by_cases hDfund : v 3 0 ≤ value v 3 ({6,7} : Finset Good)
      · apply hm.no_deficient_pad_with_other_rows_funded hY (s := 1)
        · exact hBdef
        · norm_num [Y, safeOld, value] <;> linarith
        · intro j hj
          fin_cases j
          · simp [Y, value]
          · exact False.elim (hj rfl)
          · simpa [Y, value] using hCnative.le
          · exact hDfund.trans hDgain.le
        · decide
      · have hDdef : value v 3 ({6,7} : Finset Good) < v 3 0 := lt_of_not_ge hDfund
        apply hm.no_clipped_progress hY
        · intro j
          fin_cases j
          · have hx : v 0 0 ≤ value v 0 (Y 0) := by simp [Y, value]
            exact (min_le_right _ _).trans (le_min hx le_rfl)
          · apply min_le_min ?_ le_rfl
            norm_num [Y, safeOld, value] <;> linarith
          · have hx : v 2 0 ≤ value v 2 (Y 2) := by simpa [Y, value] using hCnative.le
            exact (min_le_right _ _).trans (le_min hx le_rfl)
          · exact min_le_min hDgain.le le_rfl
        · refine ⟨3, ?_⟩
          change min (value v 3 {6,7}) (v 3 0) < min (value v 3 {7,2}) (v 3 0)
          rw [min_eq_left hDdef.le]
          exact lt_min hDgain hDdef
  by_cases h16 : v 1 6 + v 1 2 ≤ v 1 4 + v 1 5 + v 1 3
  swap
  · have hbad : v 1 4 + v 1 5 + v 1 3 < v 1 6 + v 1 2 := lt_of_not_ge h16
    by_cases hreserve : v 3 6 + v 3 7 ≤ v 3 4 + v 3 7
    · apply hNo
      apply sole_c_clipped_seven
        (Y := (![{0},{6,2},{1,8},{4,7}] : Agent → Finset Good))
        (r := 0) hn he hf hm hBdef
        (by decide) (by decide) (by decide)
      · norm_num [value] <;> linarith
      · norm_num [value] <;> linarith
      · simpa [value] using hreserve
      · norm_num [value] <;> linarith
    · have hreserve' : v 3 4 + v 3 7 < v 3 6 + v 3 7 := lt_of_not_ge hreserve
      have hDgain : value v 3 ({6,7} : Finset Good) < value v 3 {6,2} := by
        norm_num [value] <;> linarith
      let Y : Agent → Finset Good := ![{0},{4,5,3},{1,8},{6,2}]
      have floor : ∀ j, f j ≤ value v j (Y j) := by
        intro j
        fin_cases j <;> norm_num [Y, value] <;> linarith
      have heads : ∀ j, j ≠ (1 : Agent) →
          HeadBound v j (Y 1) (value v j (Y j)) := by
        intro j hj
        fin_cases j
        · simpa [Y, value] using aPs
        · exact False.elim (hj rfl)
        · simpa [Y, value] using cPs
        · intro g hg
          fin_cases g <;> (try norm_num [Y, value] at hg) <;> norm_num [Y, value] <;> linarith
      obtain ⟨x, hY⟩ := safe_eight_of_receipt_heads hn hf (Y := Y) (r := 0) (t := 1)
        (by decide) (by decide) (by decide) (by decide) floor heads
      by_cases hDfund : v 3 0 ≤ value v 3 ({6,7} : Finset Good)
      · apply hm.no_deficient_pad_with_other_rows_funded hY (s := 1)
        · exact hBdef
        · norm_num [Y, safeOld, value] <;> linarith
        · intro j hj
          fin_cases j
          · simp [Y, value]
          · exact False.elim (hj rfl)
          · simpa [Y, value] using hCnative.le
          · exact hDfund.trans hDgain.le
        · decide
      · have hDdef : value v 3 ({6,7} : Finset Good) < v 3 0 := lt_of_not_ge hDfund
        apply hm.no_clipped_progress hY
        · intro j
          fin_cases j
          · have hx : v 0 0 ≤ value v 0 (Y 0) := by simp [Y, value]
            exact (min_le_right _ _).trans (le_min hx le_rfl)
          · apply min_le_min ?_ le_rfl
            norm_num [Y, safeOld, value] <;> linarith
          · have hx : v 2 0 ≤ value v 2 (Y 2) := by simpa [Y, value] using hCnative.le
            exact (min_le_right _ _).trans (le_min hx le_rfl)
          · exact min_le_min hDgain.le le_rfl
        · refine ⟨3, ?_⟩
          change min (value v 3 {6,7}) (v 3 0) < min (value v 3 {6,2}) (v 3 0)
          rw [min_eq_left hDdef.le]
          exact lt_min hDgain hDdef
  by_cases h17 : v 1 7 + v 1 2 ≤ v 1 4 + v 1 5 + v 1 3
  swap
  · have hbad : v 1 4 + v 1 5 + v 1 3 < v 1 7 + v 1 2 := lt_of_not_ge h17
    by_cases hreserve : v 3 6 + v 3 7 ≤ v 3 4 + v 3 6
    · apply hNo
      apply sole_c_clipped_seven
        (Y := (![{0},{7,2},{1,8},{4,6}] : Agent → Finset Good))
        (r := 0) hn he hf hm hBdef
        (by decide) (by decide) (by decide)
      · norm_num [value] <;> linarith
      · norm_num [value] <;> linarith
      · simpa [value] using hreserve
      · norm_num [value] <;> linarith
    · have hreserve' : v 3 4 + v 3 6 < v 3 6 + v 3 7 := lt_of_not_ge hreserve
      have hDgain : value v 3 ({6,7} : Finset Good) < value v 3 {7,2} := by
        norm_num [value] <;> linarith
      let Y : Agent → Finset Good := ![{0},{4,5,3},{1,8},{7,2}]
      have floor : ∀ j, f j ≤ value v j (Y j) := by
        intro j
        fin_cases j <;> norm_num [Y, value] <;> linarith
      have heads : ∀ j, j ≠ (1 : Agent) →
          HeadBound v j (Y 1) (value v j (Y j)) := by
        intro j hj
        fin_cases j
        · simpa [Y, value] using aPs
        · exact False.elim (hj rfl)
        · simpa [Y, value] using cPs
        · intro g hg
          fin_cases g <;> (try norm_num [Y, value] at hg) <;> norm_num [Y, value] <;> linarith
      obtain ⟨x, hY⟩ := safe_eight_of_receipt_heads hn hf (Y := Y) (r := 0) (t := 1)
        (by decide) (by decide) (by decide) (by decide) floor heads
      by_cases hDfund : v 3 0 ≤ value v 3 ({6,7} : Finset Good)
      · apply hm.no_deficient_pad_with_other_rows_funded hY (s := 1)
        · exact hBdef
        · norm_num [Y, safeOld, value] <;> linarith
        · intro j hj
          fin_cases j
          · simp [Y, value]
          · exact False.elim (hj rfl)
          · simpa [Y, value] using hCnative.le
          · exact hDfund.trans hDgain.le
        · decide
      · have hDdef : value v 3 ({6,7} : Finset Good) < v 3 0 := lt_of_not_ge hDfund
        apply hm.no_clipped_progress hY
        · intro j
          fin_cases j
          · have hx : v 0 0 ≤ value v 0 (Y 0) := by simp [Y, value]
            exact (min_le_right _ _).trans (le_min hx le_rfl)
          · apply min_le_min ?_ le_rfl
            norm_num [Y, safeOld, value] <;> linarith
          · have hx : v 2 0 ≤ value v 2 (Y 2) := by simpa [Y, value] using hCnative.le
            exact (min_le_right _ _).trans (le_min hx le_rfl)
          · exact min_le_min hDgain.le le_rfl
        · refine ⟨3, ?_⟩
          change min (value v 3 {6,7}) (v 3 0) < min (value v 3 {7,2}) (v 3 0)
          rw [min_eq_left hDdef.le]
          exact lt_min hDgain hDdef
  have aQr : HeadBound v 0 ({6,7,2} : Finset Good) (v 0 0) := by
    intro g hg
    fin_cases g <;> (try norm_num [value] at hg) <;> norm_num [value] <;> linarith
  have bQr : HeadBound v 1 ({6,7,2} : Finset Good) (value v 1 {4,5,3}) := by
    intro g hg
    fin_cases g <;> (try norm_num [value] at hg) <;> norm_num [value] <;> linarith
  have dPs : HeadBound v 3 ({4,5,3} : Finset Good) (value v 3 {6,7,2}) := by
    intro g hg
    fin_cases g <;> (try norm_num [value] at hg) <;> norm_num [value] <;> linarith
  apply hNo
  let Y : Agent → Finset Good := ![{0},{4,5,3},{1,8},{6,7,2}]
  have floor : ∀ i, f i ≤ value v i (Y i) := by
    intro i
    fin_cases i <;> norm_num [Y, value] <;> linarith
  refine ⟨Y, by unfold Y; static_nine_complete, literalEFX_of_external_heads hn ?_⟩
  intro i j hij
  fin_cases j
  · change HeadBound v i {0} (value v i (Y i))
    intro g hg
    have hg0 : g = 0 := Finset.mem_singleton.mp hg
    subst g
    simpa using value_nonnegative v hn i (Y i)
  · fin_cases i
    · simpa [Y, value] using aPs
    · exact False.elim (hij rfl)
    · simpa [Y, value] using cPs
    · exact dPs
  · exact headBound_mono_budget
      (pure_pair_head_le_local hn hf i ({1,8} : Finset Good) (by decide) (by decide))
      (floor i)
  · fin_cases i
    · simpa [Y, value] using aQr
    · exact bQr
    · simpa [Y, value] using cQr
    · exact False.elim (hij rfl)

end Pro4AllShared

