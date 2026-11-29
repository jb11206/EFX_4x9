import Pro4AllShared.EightSafePrices

/-!
# Globally safe two-positive crossing, orientation I

A owns the triple and envies bare C; B owns the pair and envies D.
The cash packet W is the old triple plus the actual omitted pair mark.
All pair and three-head price tests lead to literal seven/eight portals.
UNCHECKED SOURCE; no positivity hypothesis and no completion callback.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

macro "safe_forward_static_complete" : tactic => `(tactic|
  (apply complete_of_disjoint_cover (by decide)
   intro g
   fin_cases g <;> first
   | exact ⟨0, by decide⟩
   | exact ⟨1, by decide⟩
   | exact ⟨2, by decide⟩
   | exact ⟨3, by decide⟩))

theorem safe_forward_crossed_complete
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8) (pr : SafeForwardPrices v) :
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
  have sourceT0 := pr.triple_source 0
  have sourceP0 := pr.pair_source 0
  have floor0 := hm.state.floor 0
  have efloor0 := localFloor_below_common he hf 0
  have n10 := hn 1 0
  have n11 := hn 1 1
  have n12 := hn 1 2
  have n13 := hn 1 3
  have n14 := hn 1 4
  have n15 := hn 1 5
  have n16 := hn 1 6
  have n17 := hn 1 7
  have n18 := hn 1 8
  have sourceT1 := pr.triple_source 1
  have sourceP1 := pr.pair_source 1
  have floor1 := hm.state.floor 1
  have efloor1 := localFloor_below_common he hf 1
  have n20 := hn 2 0
  have n21 := hn 2 1
  have n22 := hn 2 2
  have n23 := hn 2 3
  have n24 := hn 2 4
  have n25 := hn 2 5
  have n26 := hn 2 6
  have n27 := hn 2 7
  have n28 := hn 2 8
  have sourceT2 := pr.triple_source 2
  have sourceP2 := pr.pair_source 2
  have floor2 := hm.state.floor 2
  have efloor2 := localFloor_below_common he hf 2
  have n30 := hn 3 0
  have n31 := hn 3 1
  have n32 := hn 3 2
  have n33 := hn 3 3
  have n34 := hn 3 4
  have n35 := hn 3 5
  have n36 := hn 3 6
  have n37 := hn 3 7
  have n38 := hn 3 8
  have sourceT3 := pr.triple_source 3
  have sourceP3 := pr.pair_source 3
  have floor3 := hm.state.floor 3
  have efloor3 := localFloor_below_common he hf 3
  have hAC := pr.a_to_c
  have hBD := pr.b_to_d
  have hCP := pr.c_pair_debt
  have hDT := pr.d_triple_debt
  obtain ⟨hBF, hDF⟩ := safe_forward_funded hn hf hm pr
  have repl1 := safe_forward_replacement_cap hn hf hm pr 1 (by decide)
  have repl2 := safe_forward_replacement_cap hn hf hm pr 2 (by decide)
  have repl3 := safe_forward_replacement_cap hn hf hm pr 3 (by decide)
  have mix21 := pr.mixed 2 1 (by decide)
  have mix22 := pr.mixed 2 2 (by decide)
  have mix23 := pr.mixed 2 3 (by decide)
  norm_num [safeOld, value] at sourceT0 sourceT1 sourceT2 sourceT3 sourceP0 sourceP1 sourceP2 sourceP3 floor0 floor1 floor2 floor3 hAC hBD hDT hBF hDF repl1 repl2 repl3 mix21 mix22 mix23
  have hqCx : v 2 5 < v 2 8 := by linarith
  have c123 : v 2 1 + v 2 2 + v 2 3 ≤ v 2 0 := by linarith
  have c235 : v 2 2 + v 2 3 + v 2 5 ≤ v 2 0 := by linarith
  have c135 : v 2 1 + v 2 3 + v 2 5 ≤ v 2 0 := by linarith
  have c125 : v 2 1 + v 2 2 + v 2 5 ≤ v 2 0 := by linarith
  have cap0_12 : v 0 1 + v 0 2 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{1,2},{6,7},{4,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap0_13 : v 0 1 + v 0 3 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{1,3},{6,7},{4,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap0_15 : v 0 1 + v 0 5 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{1,5},{6,7},{4,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap0_23 : v 0 2 + v 0 3 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{2,3},{6,7},{4,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap0_25 : v 0 2 + v 0 5 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{2,5},{6,7},{4,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap0_35 : v 0 3 + v 0 5 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{3,5},{6,7},{4,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap1_12 : v 1 1 + v 1 2 ≤ v 1 6 + v 1 7 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{1,2},{4,8},{6,7}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap1_13 : v 1 1 + v 1 3 ≤ v 1 6 + v 1 7 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{1,3},{4,8},{6,7}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap1_15 : v 1 1 + v 1 5 ≤ v 1 6 + v 1 7 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{1,5},{4,8},{6,7}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap1_23 : v 1 2 + v 1 3 ≤ v 1 6 + v 1 7 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{2,3},{4,8},{6,7}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap1_25 : v 1 2 + v 1 5 ≤ v 1 6 + v 1 7 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{2,5},{4,8},{6,7}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap1_35 : v 1 3 + v 1 5 ≤ v 1 6 + v 1 7 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{3,5},{4,8},{6,7}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap3_12 : v 3 1 + v 3 2 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{6,7},{4,8},{1,2}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap3_13 : v 3 1 + v 3 3 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{6,7},{4,8},{1,3}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap3_15 : v 3 1 + v 3 5 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{6,7},{4,8},{1,5}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap3_23 : v 3 2 + v 3 3 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{6,7},{4,8},{2,3}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap3_25 : v 3 2 + v 3 5 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{6,7},{4,8},{2,5}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap3_35 : v 3 3 + v 3 5 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{6,7},{4,8},{3,5}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have head0_235 : v 0 2 + v 0 3 + v 0 5 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f)
      (Y := (![{2,3,5},{6,7},{4,8},{0}] : Agent → Finset Good))
      (r := 3) (t := 0) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have head0_135 : v 0 1 + v 0 3 + v 0 5 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f)
      (Y := (![{1,3,5},{6,7},{4,8},{0}] : Agent → Finset Good))
      (r := 3) (t := 0) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have head0_125 : v 0 1 + v 0 2 + v 0 5 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f)
      (Y := (![{1,2,5},{6,7},{4,8},{0}] : Agent → Finset Good))
      (r := 3) (t := 0) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have head0_123 : v 0 1 + v 0 2 + v 0 3 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f)
      (Y := (![{1,2,3},{6,7},{4,8},{0}] : Agent → Finset Good))
      (r := 3) (t := 0) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have head1_235 : v 1 2 + v 1 3 + v 1 5 ≤ v 1 6 + v 1 7 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f)
      (Y := (![{0},{2,3,5},{4,8},{6,7}] : Agent → Finset Good))
      (r := 0) (t := 1) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have head1_135 : v 1 1 + v 1 3 + v 1 5 ≤ v 1 6 + v 1 7 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f)
      (Y := (![{0},{1,3,5},{4,8},{6,7}] : Agent → Finset Good))
      (r := 0) (t := 1) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have head1_125 : v 1 1 + v 1 2 + v 1 5 ≤ v 1 6 + v 1 7 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f)
      (Y := (![{0},{1,2,5},{4,8},{6,7}] : Agent → Finset Good))
      (r := 0) (t := 1) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have head1_123 : v 1 1 + v 1 2 + v 1 3 ≤ v 1 6 + v 1 7 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f)
      (Y := (![{0},{1,2,3},{4,8},{6,7}] : Agent → Finset Good))
      (r := 0) (t := 1) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have heads0 : HeadBound v 0 ({1,2,3,5} : Finset Good) (v 0 0) := by
    intro g hg
    fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
  have heads1 : HeadBound v 1 ({1,2,3,5} : Finset Good) (value v 1 {6,7}) := by
    intro g hg
    fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
  have heads2 : HeadBound v 2 ({1,2,3,5} : Finset Good) (value v 2 {4,8}) := by
    intro g hg
    fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
  by_cases hpaid : f 3 ≤ value v 3 ({1,2,3,5} : Finset Good)
  · apply hNo
    let Y : Agent → Finset Good := ![{0},{6,7},{4,8},{1,2,3,5}]
    have hfloor : ∀ i, f i ≤ value v i (Y i) := by
      intro i
      fin_cases i
      · simpa [Y, value] using efloor0
      · norm_num [Y, value]
        linarith
      · norm_num [Y, value]
        linarith
      · exact hpaid
    refine ⟨Y, by unfold Y; safe_forward_static_complete, literalEFX_of_external_heads hn ?_⟩
    intro i j hij
    fin_cases j
    · change HeadBound v i {0} (value v i (Y i))
      intro g hg
      have hg0 : g = 0 := Finset.mem_singleton.mp hg
      subst g
      simpa using value_nonnegative v hn i (Y i)
    · exact headBound_mono_budget
        (pure_pair_head_le_local hn hf i ({6,7} : Finset Good) (by decide) (by decide))
        (hfloor i)
    · exact headBound_mono_budget
        (pure_pair_head_le_local hn hf i ({4,8} : Finset Good) (by decide) (by decide))
        (hfloor i)
    · fin_cases i
      · simpa [Y, value] using heads0
      · exact heads1
      · exact heads2
      · exact False.elim (hij rfl)
  · apply hNo
    let Y : Agent → Finset Good := ![{1,2,3,5},{6,7},{4,8},{0}]
    have hfloor : ∀ i, f i ≤ value v i (Y i) := by
      intro i
      fin_cases i
      · norm_num [Y, value]
        linarith
      · norm_num [Y, value]
        linarith
      · norm_num [Y, value]
        linarith
      · simpa [Y, value] using efloor3
    have heads3 : HeadBound v 3 ({1,2,3,5} : Finset Good) (v 3 0) :=
      headBound_of_whole hn 3 ((le_of_not_ge hpaid).trans efloor3)
    refine ⟨Y, by unfold Y; safe_forward_static_complete, literalEFX_of_external_heads hn ?_⟩
    intro i j hij
    fin_cases j
    · fin_cases i
      · exact False.elim (hij rfl)
      · exact heads1
      · exact heads2
      · simpa [Y, value] using heads3
    · exact headBound_mono_budget
        (pure_pair_head_le_local hn hf i ({6,7} : Finset Good) (by decide) (by decide))
        (hfloor i)
    · exact headBound_mono_budget
        (pure_pair_head_le_local hn hf i ({4,8} : Finset Good) (by decide) (by decide))
        (hfloor i)
    · change HeadBound v i {0} (value v i (Y i))
      intro g hg
      have hg0 : g = 0 := Finset.mem_singleton.mp hg
      subst g
      simpa using value_nonnegative v hn i (Y i)

end Pro4AllShared

