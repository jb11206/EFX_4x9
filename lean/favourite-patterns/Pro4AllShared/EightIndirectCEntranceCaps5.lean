import Pro4AllShared.EightIndirectCEntranceCaps4
import Pro4AllShared.IndirectCStaticBounds
import Pro4AllShared.EightSafeGeometry
import Pro4AllShared.EightIndirectCEntranceBase

set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Pro4AllShared.IndirectC
open EFXFourThird EFXThirdMethod.Foundation

/-- Complete normalized indirect sole-unsafe-C branch. StartPrices records
only original graph, actual crop-debt, own-refund, and physical choice data.
Every cash invoice and every width used by strong_complete is proved here. -/
structure EntranceCaps5 (v : Valuation) : Prop where
  ba5 : v 1 4 + v 1 2 < v 1 6 + v 1 5
  ba3 : v 1 4 + v 1 2 < v 1 6 + v 1 3
  bap : v 1 4 < v 1 6
  bbq : v 1 7 < v 1 5
  bbs : v 1 7 < v 1 3
  aa2 : v 0 6 + v 0 2 < v 0 0
  aa3 : v 0 6 + v 0 3 < v 0 0
  cm7 : v 2 1 + v 2 7 < v 2 0
  cm5 : v 2 1 + v 2 5 < v 2 0
  cm3 : v 2 1 + v 2 3 < v 2 0
  dpr : v 3 4 + v 3 2 ≤ v 3 6 + v 3 7
  dar2 : v 3 6 + v 3 2 ≤ v 3 6 + v 3 7
  dar3 : v 3 6 + v 3 3 ≤ v 3 6 + v 3 7
  daq : v 3 6 + v 3 5 ≤ v 3 6 + v 3 7
  dbr2 : v 3 7 + v 3 2 ≤ v 3 6 + v 3 7
  dbr3 : v 3 7 + v 3 3 ≤ v 3 6 + v 3 7
  dbq : v 3 7 + v 3 5 ≤ v 3 6 + v 3 7

theorem entrance_caps_5
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f old 2 0 8)
    (pr : StartPrices v) (hNo : ¬ HasCompleteEFX v) : EntranceCaps5 v := by
  classical
  have n00 := hn 0 0
  have n01 := hn 0 1
  have n02 := hn 0 2
  have n03 := hn 0 3
  have n04 := hn 0 4
  have n05 := hn 0 5
  have n06 := hn 0 6
  have n07 := hn 0 7
  have n08 := hn 0 8
  have e01 := he 0 1
  have e02 := he 0 2
  have e03 := he 0 3
  have e04 := he 0 4
  have e05 := he 0 5
  have e06 := he 0 6
  have e07 := he 0 7
  have e08 := he 0 8
  have n10 := hn 1 0
  have n11 := hn 1 1
  have n12 := hn 1 2
  have n13 := hn 1 3
  have n14 := hn 1 4
  have n15 := hn 1 5
  have n16 := hn 1 6
  have n17 := hn 1 7
  have n18 := hn 1 8
  have e11 := he 1 1
  have e12 := he 1 2
  have e13 := he 1 3
  have e14 := he 1 4
  have e15 := he 1 5
  have e16 := he 1 6
  have e17 := he 1 7
  have e18 := he 1 8
  have n20 := hn 2 0
  have n21 := hn 2 1
  have n22 := hn 2 2
  have n23 := hn 2 3
  have n24 := hn 2 4
  have n25 := hn 2 5
  have n26 := hn 2 6
  have n27 := hn 2 7
  have n28 := hn 2 8
  have e21 := he 2 1
  have e22 := he 2 2
  have e23 := he 2 3
  have e24 := he 2 4
  have e25 := he 2 5
  have e26 := he 2 6
  have e27 := he 2 7
  have e28 := he 2 8
  have n30 := hn 3 0
  have n31 := hn 3 1
  have n32 := hn 3 2
  have n33 := hn 3 3
  have n34 := hn 3 4
  have n35 := hn 3 5
  have n36 := hn 3 6
  have n37 := hn 3 7
  have n38 := hn 3 8
  have e31 := he 3 1
  have e32 := he 3 2
  have e33 := he 3 3
  have e34 := he 3 4
  have e35 := he 3 5
  have e36 := he 3 6
  have e37 := he 3 7
  have e38 := he 3 8
  have a_funded := pr.a_funded
  have a_Q := pr.a_Q
  have b_funded := pr.b_funded
  have b_to_d := pr.b_to_d
  have d_deficient := pr.d_deficient
  have a_cash := pr.a_cash
  have c_cash := pr.c_cash
  have c_Q := pr.c_Q
  have r_greatest_B := pr.r_greatest_B
  have a_greatest_B := pr.a_greatest_B
  have tg0 := pr.triple_guard 0
  have pg0 := pr.pair_guard 0
  have tg1 := pr.triple_guard 1
  have pg1 := pr.pair_guard 1
  have tg2 := pr.triple_guard 2
  have pg2 := pr.pair_guard 2
  have tg3 := pr.triple_guard 3
  have pg3 := pr.pair_guard 3
  have ts01 := pr.triple_safe 0 (by decide) 1 (by decide)
  have ts02 := pr.triple_safe 0 (by decide) 2 (by decide)
  have ts03 := pr.triple_safe 0 (by decide) 3 (by decide)
  have ts11 := pr.triple_safe 1 (by decide) 1 (by decide)
  have ts12 := pr.triple_safe 1 (by decide) 2 (by decide)
  have ts13 := pr.triple_safe 1 (by decide) 3 (by decide)
  have ts31 := pr.triple_safe 3 (by decide) 1 (by decide)
  have ts32 := pr.triple_safe 3 (by decide) 2 (by decide)
  have ts33 := pr.triple_safe 3 (by decide) 3 (by decide)
  have pc24 := pr.pair_cones 2 (by decide) 4 (by decide)
  have pc25 := pr.pair_cones 2 (by decide) 5 (by decide)
  have pc34 := pr.pair_cones 3 (by decide) 4 (by decide)
  have pc35 := pr.pair_cones 3 (by decide) 5 (by decide)
  norm_num [old, value] at tg0 pg0 tg1 pg1 tg2 pg2 tg3 pg3 ts01 ts02 ts03 ts11 ts12 ts13 ts31 ts32 ts33 pc24 pc25 pc34 pc35
  rcases pr.b_refunds with ⟨bxp,bxq⟩
  rcases pr.d_refunds with ⟨dxa,dxb⟩
  rcases pr.m_greatest_C with ⟨crm,csm⟩
  have floor0 := hf.le_favorite he 0
  have floor1 := hf.le_favorite he 1
  have floor2 := hf.le_favorite he 2
  have floor3 := hf.le_favorite he 3
  have oldFloorD := hm.state.floor 3
  norm_num [old, value] at oldFloorD

  have ws1 := entrance_caps_1 hn he hf hm pr hNo
  have apm := ws1.apm
  have apr := ws1.apr
  have aps := ws1.aps
  have aqx := ws1.aqx
  have axrs := ws1.axrs
  have cpm := ws1.cpm
  have cqm := ws1.cqm
  have crs := ws1.crs
  have a2x := ws1.a2x
  have a3x := ws1.a3x
  have ap45 := ws1.ap45
  have ap42 := ws1.ap42
  have ap43 := ws1.ap43
  have ap52 := ws1.ap52
  have ap53 := ws1.ap53
  have ap23 := ws1.ap23
  have dp42 := ws1.dp42
  have dp43 := ws1.dp43
  have dp23 := ws1.dp23
  have cp42 := ws1.cp42
  have cp43 := ws1.cp43
  have hR := ws1.hR
  have brq := ws1.brq
  have bpmS := ws1.bpmS
  have cg53 := ws1.cg53
  have ws2 := entrance_caps_2 hn he hf hm pr hNo
  have cg67 := ws2.cg67
  have cg65 := ws2.cg65
  have ws3 := entrance_caps_3 hn he hf hm pr hNo
  have cg63 := ws3.cg63
  have cg75 := ws3.cg75
  have ws4 := entrance_caps_4 hn he hf hm pr hNo
  have cg73 := ws4.cg73
  have ba5 : v 1 4 + v 1 2 < v 1 6 + v 1 5 := by
    by_contra! hbad
    have ac67 : v 0 6 + v 0 7 ≤ v 0 0 := by
      by_contra! hbadA
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{6,7},{4,2},{1,8},{0}] : Agent → Finset Good))
        (r := 3) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> first | indirectC_row_balance v | linarith
    have ac65 : v 0 6 + v 0 5 ≤ v 0 0 := by
      by_contra! hbadA
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{6,5},{4,2},{1,8},{0}] : Agent → Finset Good))
        (r := 3) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> first | indirectC_row_balance v | linarith
    have ac75 : v 0 7 + v 0 5 ≤ v 0 0 := by
      by_contra! hbadA
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{7,5},{4,2},{1,8},{0}] : Agent → Finset Good))
        (r := 3) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> first | indirectC_row_balance v | linarith
    obtain ⟨y, hy⟩ := eight_of_disjoint_triple_heads (Y := (![{0},{4,2},{1,8},{6,7,5}] : Agent → Finset Good)) hn hf
      (r := 0) (t := 3) (by decide) (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num [value] <;> first | indirectC_row_balance v | linarith)
      (by intro i hi g hg; fin_cases i <;> fin_cases g <;>
        norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith)
    apply hm.no_deficient_pad_with_other_rows_funded hy (s := 3)
    · simpa [old, value] using pr.d_deficient
    · norm_num [old, value]
      linarith
    · intro i hi
      fin_cases i <;> norm_num [value] at hi <;> norm_num [value] <;> linarith
    · norm_num [old]

  have ba3 : v 1 4 + v 1 2 < v 1 6 + v 1 3 := by
    by_contra! hbad
    have ac67 : v 0 6 + v 0 7 ≤ v 0 0 := by
      by_contra! hbadA
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{6,7},{4,2},{1,8},{0}] : Agent → Finset Good))
        (r := 3) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> first | indirectC_row_balance v | linarith
    have ac63 : v 0 6 + v 0 3 ≤ v 0 0 := by
      by_contra! hbadA
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{6,3},{4,2},{1,8},{0}] : Agent → Finset Good))
        (r := 3) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> first | indirectC_row_balance v | linarith
    have ac73 : v 0 7 + v 0 3 ≤ v 0 0 := by
      by_contra! hbadA
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{7,3},{4,2},{1,8},{0}] : Agent → Finset Good))
        (r := 3) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> first | indirectC_row_balance v | linarith
    obtain ⟨y, hy⟩ := eight_of_disjoint_triple_heads (Y := (![{0},{4,2},{1,8},{6,7,3}] : Agent → Finset Good)) hn hf
      (r := 0) (t := 3) (by decide) (by decide) (by decide) (by decide)
      (by intro i; fin_cases i <;> norm_num [value] <;> first | indirectC_row_balance v | linarith)
      (by intro i hi g hg; fin_cases i <;> fin_cases g <;>
        norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith)
    apply hm.no_deficient_pad_with_other_rows_funded hy (s := 3)
    · simpa [old, value] using pr.d_deficient
    · norm_num [old, value]
      linarith
    · intro i hi
      fin_cases i <;> norm_num [value] at hi <;> norm_num [value] <;> linarith
    · norm_num [old]

  have bap : v 1 4 < v 1 6 := by linarith
  have bbq : v 1 7 < v 1 5 := by linarith
  have bbs : v 1 7 < v 1 3 := by linarith
  have aa2 : v 0 6 + v 0 2 < v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{6,2},{4,5},{1,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> first | indirectC_row_balance v | linarith
  have aa3 : v 0 6 + v 0 3 < v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{6,3},{4,5},{1,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> first | indirectC_row_balance v | linarith
  have cm7 : v 2 1 + v 2 7 < v 2 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{4,8},{6,2},{1,7},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> first | indirectC_row_balance v | linarith
  have cm5 : v 2 1 + v 2 5 < v 2 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{4,8},{6,2},{1,5},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> first | indirectC_row_balance v | linarith
  have cm3 : v 2 1 + v 2 3 < v 2 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{4,8},{6,2},{1,3},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> first | indirectC_row_balance v | linarith
  have dpr : v 3 4 + v 3 2 ≤ v 3 6 + v 3 7 := by
    have hcap := deficient_pair_cap hn he hf hm pr.d_deficient hNo
      (B := ({6,7} : Finset Good)) (C := ({1,8} : Finset Good))
      (S := ({4,2} : Finset Good))
      (by decide) (by decide) (by decide) (by decide)
      (by norm_num [value]; linarith) (by norm_num [value]; linarith)
    norm_num [value] at hcap
    linarith

  have dar2 : v 3 6 + v 3 2 ≤ v 3 6 + v 3 7 := by
    have hcap := deficient_pair_cap hn he hf hm pr.d_deficient hNo
      (B := ({4,5} : Finset Good)) (C := ({1,8} : Finset Good))
      (S := ({6,2} : Finset Good))
      (by decide) (by decide) (by decide) (by decide)
      (by norm_num [value]; linarith) (by norm_num [value]; linarith)
    norm_num [value] at hcap
    linarith

  have dar3 : v 3 6 + v 3 3 ≤ v 3 6 + v 3 7 := by
    have hcap := deficient_pair_cap hn he hf hm pr.d_deficient hNo
      (B := ({4,5} : Finset Good)) (C := ({1,8} : Finset Good))
      (S := ({6,3} : Finset Good))
      (by decide) (by decide) (by decide) (by decide)
      (by norm_num [value]; linarith) (by norm_num [value]; linarith)
    norm_num [value] at hcap
    linarith

  have daq : v 3 6 + v 3 5 ≤ v 3 6 + v 3 7 := by
    have hcap := deficient_pair_cap hn he hf hm pr.d_deficient hNo
      (B := ({4,2} : Finset Good)) (C := ({1,8} : Finset Good))
      (S := ({6,5} : Finset Good))
      (by decide) (by decide) (by decide) (by decide)
      (by norm_num [value]; linarith) (by norm_num [value]; linarith)
    norm_num [value] at hcap
    linarith

  have dbr2 : v 3 7 + v 3 2 ≤ v 3 6 + v 3 7 := by
    have hcap := deficient_pair_cap hn he hf hm pr.d_deficient hNo
      (B := ({6,5} : Finset Good)) (C := ({1,8} : Finset Good))
      (S := ({7,2} : Finset Good))
      (by decide) (by decide) (by decide) (by decide)
      (by norm_num [value]; linarith) (by norm_num [value]; linarith)
    norm_num [value] at hcap
    linarith

  have dbr3 : v 3 7 + v 3 3 ≤ v 3 6 + v 3 7 := by
    have hcap := deficient_pair_cap hn he hf hm pr.d_deficient hNo
      (B := ({6,5} : Finset Good)) (C := ({1,8} : Finset Good))
      (S := ({7,3} : Finset Good))
      (by decide) (by decide) (by decide) (by decide)
      (by norm_num [value]; linarith) (by norm_num [value]; linarith)
    norm_num [value] at hcap
    linarith

  have dbq : v 3 7 + v 3 5 ≤ v 3 6 + v 3 7 := by
    have hcap := deficient_pair_cap hn he hf hm pr.d_deficient hNo
      (B := ({6,3} : Finset Good)) (C := ({1,8} : Finset Good))
      (S := ({7,5} : Finset Good))
      (by decide) (by decide) (by decide) (by decide)
      (by norm_num [value]; linarith) (by norm_num [value]; linarith)
    norm_num [value] at hcap
    linarith

  exact ⟨ba5, ba3, bap, bbq, bbs, aa2, aa3, cm7, cm5, cm3, dpr, dar2, dar3, daq, dbr2, dbr3, dbq⟩

end Pro4AllShared.IndirectC
