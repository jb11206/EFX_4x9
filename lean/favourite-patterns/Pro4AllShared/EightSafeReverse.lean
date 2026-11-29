import Pro4AllShared.EightSafePrices

/-!
# Globally safe two-positive crossing, orientation II

B envies bare C; A envies D. The true triple head is {2,3,8}, and
Z={4,5,1} is the old pair with the actual omitted triple mark. A greatest
physical head at D either yields an all-e eight or leaves the deficient
B with a pair-to-triple increase. The physical objective covers a zero pad.
UNCHECKED SOURCE, without case callbacks or positivity assumptions.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

macro "safe_reverse_static_complete" : tactic => `(tactic|
  (apply complete_of_disjoint_cover (by decide)
   intro g
   fin_cases g <;> first
   | exact ⟨0, by decide⟩
   | exact ⟨1, by decide⟩
   | exact ⟨2, by decide⟩
   | exact ⟨3, by decide⟩))

theorem safe_reverse_crossed_complete
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8) (pr : SafeReversePrices v) :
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
  have hAD := pr.a_to_d
  have hBC := pr.b_to_c
  have hCT := pr.c_triple_debt
  have hDP := pr.d_pair_debt
  obtain ⟨hAF, hDF⟩ := safe_reverse_funded hn hf hm pr
  have cone4 := safe_reverse_pair_cone hn hf hm pr 4 (by decide)
  have cone5 := safe_reverse_pair_cone hn hf hm pr 5 (by decide)
  norm_num [safeOld, value] at sourceT0 sourceT1 sourceT2 sourceT3 sourceP0 sourceP1 sourceP2 sourceP3 floor0 floor1 floor2 floor3 hAD hBC hCT hDP hAF hDF
  have hmx : v 2 1 < v 2 8 := by linarith
  have capC14 : v 2 1 + v 2 4 ≤ v 2 0 := by linarith
  have capC15 : v 2 1 + v 2 5 ≤ v 2 0 := by linarith
  have oldHeads (i : Agent) :
      HeadBound v i ({2,3,8} : Finset Good) (value v i (safeOld i)) := by
    have ht := safe_replacement_triple_heads hm pr.mixed (m := 1) (by decide) i
    have hs : insert (8 : Good) (({1,2,3} : Finset Good).erase 1) = {2,3,8} := by decide
    rwa [hs] at ht
  have capA14 : v 0 1 + v 0 4 ≤ v 0 6 + v 0 7 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f)
      (Y := (![{1,4},{0},{2,3,8},{6,7}] : Agent → Finset Good))
      (r := 1) (t := 2) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi
      apply headBound_mono_budget (oldHeads i)
      fin_cases i <;> norm_num at hi <;> norm_num [safeOld, value] <;> linarith
  have capA15 : v 0 1 + v 0 5 ≤ v 0 6 + v 0 7 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f)
      (Y := (![{1,5},{0},{2,3,8},{6,7}] : Agent → Finset Good))
      (r := 1) (t := 2) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi
      apply headBound_mono_budget (oldHeads i)
      fin_cases i <;> norm_num at hi <;> norm_num [safeOld, value] <;> linarith
  have capB14 : v 1 1 + v 1 4 ≤ v 1 0 := by
    by_contra! hbad
    have d23 : v 3 2 + v 3 3 ≤ v 3 0 := by
      by_contra! hdebt
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f)
        (Y := (![{6,7},{1,4},{0},{2,3}] : Agent → Finset Good))
        (r := 2) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> linarith
    have d28 : v 3 2 + v 3 8 ≤ v 3 0 := by
      by_contra! hdebt
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f)
        (Y := (![{6,7},{1,4},{0},{2,8}] : Agent → Finset Good))
        (r := 2) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> linarith
    have d38 : v 3 3 + v 3 8 ≤ v 3 0 := by
      by_contra! hdebt
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f)
        (Y := (![{6,7},{1,4},{0},{3,8}] : Agent → Finset Good))
        (r := 2) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> linarith
    have dHeads : HeadBound v 3 ({2,3,8} : Finset Good) (v 3 0) := by
      intro g hg
      fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f)
      (Y := (![{6,7},{1,4},{2,3,8},{0}] : Agent → Finset Good))
      (r := 3) (t := 2) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi
      fin_cases i
      · apply headBound_mono_budget (oldHeads 0)
        norm_num [safeOld, value]
        linarith
      · apply headBound_mono_budget (oldHeads 1)
        norm_num [safeOld, value]
        linarith
      · exact False.elim (hi rfl)
      · simpa [value] using dHeads
  have capB15 : v 1 1 + v 1 5 ≤ v 1 0 := by
    by_contra! hbad
    have d23 : v 3 2 + v 3 3 ≤ v 3 0 := by
      by_contra! hdebt
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f)
        (Y := (![{6,7},{1,5},{0},{2,3}] : Agent → Finset Good))
        (r := 2) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> linarith
    have d28 : v 3 2 + v 3 8 ≤ v 3 0 := by
      by_contra! hdebt
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f)
        (Y := (![{6,7},{1,5},{0},{2,8}] : Agent → Finset Good))
        (r := 2) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> linarith
    have d38 : v 3 3 + v 3 8 ≤ v 3 0 := by
      by_contra! hdebt
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f)
        (Y := (![{6,7},{1,5},{0},{3,8}] : Agent → Finset Good))
        (r := 2) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> linarith
    have dHeads : HeadBound v 3 ({2,3,8} : Finset Good) (v 3 0) := by
      intro g hg
      fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f)
      (Y := (![{6,7},{1,5},{2,3,8},{0}] : Agent → Finset Good))
      (r := 3) (t := 2) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi
      fin_cases i
      · apply headBound_mono_budget (oldHeads 0)
        norm_num [safeOld, value]
        linarith
      · apply headBound_mono_budget (oldHeads 1)
        norm_num [safeOld, value]
        linarith
      · exact False.elim (hi rfl)
      · simpa [value] using dHeads
  have zA : HeadBound v 0 ({4,5,1} : Finset Good) (value v 0 {6,7}) := by
    intro g hg
    fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
  have zB : HeadBound v 1 ({4,5,1} : Finset Good) (v 1 0) := by
    intro g hg
    fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
  have zC : HeadBound v 2 ({4,5,1} : Finset Good) (v 2 0) := by
    intro g hg
    fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
  have qF : f 0 ≤ value v 0 ({6,7} : Finset Good) := by norm_num [value]; linarith
  have qE : v 0 0 ≤ value v 0 ({6,7} : Finset Good) := by norm_num [value]; linarith
  have zF : f 1 ≤ value v 1 ({4,5,1} : Finset Good) := by norm_num [value]; linarith
  have tF : f 2 ≤ value v 2 ({2,3,8} : Finset Good) := by norm_num [value]; linarith
  have tE : v 2 0 ≤ value v 2 ({2,3,8} : Finset Good) := by norm_num [value]; linarith
  have oldToQ : value v 0 (safeOld 0) ≤ value v 0 ({6,7} : Finset Good) := by
    norm_num [safeOld, value]
    linarith
  have oldToZ : value v 1 (safeOld 1) ≤ value v 1 ({4,5,1} : Finset Good) := by
    norm_num [safeOld, value]
    linarith
  by_cases dHeads : HeadBound v 3 ({4,5,1} : Finset Good) (v 3 0) ∧
      HeadBound v 3 ({2,3,8} : Finset Good) (v 3 0)
  · apply hNo
    let Y : Agent → Finset Good := ![{6,7},{4,5,1},{2,3,8},{0}]
    have hfloor : ∀ i, f i ≤ value v i (Y i) := by
      intro i
      fin_cases i
      · exact qF
      · exact zF
      · exact tF
      · simpa [Y, value] using efloor3
    refine ⟨Y, by unfold Y; safe_reverse_static_complete, literalEFX_of_external_heads hn ?_⟩
    intro i j hij
    fin_cases j
    · exact headBound_mono_budget
        (pure_pair_head_le_local hn hf i ({6,7} : Finset Good) (by decide) (by decide))
        (hfloor i)
    · fin_cases i
      · exact zA
      · exact False.elim (hij rfl)
      · exact headBound_mono_budget zC tE
      · simpa [Y, value] using dHeads.1
    · fin_cases i
      · exact headBound_mono_budget (oldHeads 0) oldToQ
      · exact headBound_mono_budget (oldHeads 1) oldToZ
      · exact False.elim (hij rfl)
      · simpa [Y, value] using dHeads.2
    · change HeadBound v i {0} (value v i (Y i))
      intro g hg
      have hg0 : g = 0 := Finset.mem_singleton.mp hg
      subst g
      simpa using value_nonnegative v hn i (Y i)
  · obtain ⟨U, hU, hsub, hpaid, hUZ, hUT⟩ :=
      safe_greatest_actual_head (v := v) 3
        (Z := ({4,5,1} : Finset Good)) (T := ({2,3,8} : Finset Good))
        (by decide) (by decide) dHeads
    rcases hsub with hUZsub | hUTsub
    · let Y : Agent → Finset Good := ![{6,7},{0},{2,3,8},U]
      have disj (V : Finset Good) (hV : Disjoint V ({4,5,1} : Finset Good)) :
          Disjoint V U := by
        apply Finset.disjoint_left.mpr
        intro g hg hgU
        exact Finset.disjoint_left.mp hV hg (hUZsub hgU)
      have hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) :=
        safe_four_vector_disjoint (by decide) (by decide) (disj _ (by decide))
          (by decide) (disj _ (by decide)) (disj _ (by decide))
      have hsizes : ∀ i, i ≠ (1 : Agent) → (Y i).card = if i = 2 then 3 else 2 := by
        intro i hi
        fin_cases i <;> norm_num at hi <;> norm_num [Y, hU]
      apply hNo
      apply safe_all_e_eight_of_receipt_heads (r := 1) (t := 2) hn he hf
        hdis (by rfl) (by decide) hsizes
      · intro i
        fin_cases i
        · exact qE
        · simp [Y, value]
        · exact tE
        · exact hpaid.le
      · intro i hi
        fin_cases i
        · exact headBound_mono_budget (oldHeads 0) oldToQ
        · apply headBound_mono_budget (oldHeads 1)
          simpa [Y, safeOld, value] using pr.b_to_c.le
        · exact False.elim (hi rfl)
        · exact hUT
    · let Y : Agent → Finset Good := ![{6,7},{4,5,1},{0},U]
      have disj (V : Finset Good) (hV : Disjoint V ({2,3,8} : Finset Good)) :
          Disjoint V U := by
        apply Finset.disjoint_left.mpr
        intro g hg hgU
        exact Finset.disjoint_left.mp hV hg (hUTsub hgU)
      have hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) :=
        safe_four_vector_disjoint (by decide) (by decide) (disj _ (by decide))
          (by decide) (disj _ (by decide)) (disj _ (by decide))
      have hsizes : ∀ i, i ≠ (2 : Agent) → (Y i).card = if i = 1 then 3 else 2 := by
        intro i hi
        fin_cases i <;> norm_num at hi <;> norm_num [Y, hU]
      have hfloor : ∀ i, f i ≤ value v i (Y i) := by
        intro i
        fin_cases i
        · exact qF
        · exact zF
        · simpa [Y, value] using efloor2
        · exact efloor3.trans hpaid.le
      have hheads : ∀ i, i ≠ (1 : Agent) →
          HeadBound v i (Y 1) (value v i (Y i)) := by
        intro i hi
        fin_cases i
        · exact zA
        · exact False.elim (hi rfl)
        · simpa [Y, value] using zC
        · exact hUZ
      obtain ⟨x, hY⟩ := safe_eight_of_receipt_heads hn hf hdis
        (r := 2) (t := 1) (by rfl) (by decide) hsizes hfloor hheads
      apply hm.no_deficient_pad_with_other_rows_funded hY (s := 1)
      · simpa [safeOld] using pr.b_to_c
      · exact oldToZ
      · intro i hi
        fin_cases i
        · exact qE
        · exact False.elim (hi rfl)
        · simp [Y, value]
        · exact hpaid.le
      · change 2 < 3; decide

end Pro4AllShared

