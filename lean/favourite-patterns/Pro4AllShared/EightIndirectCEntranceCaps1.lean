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
structure EntranceCaps1 (v : Valuation) : Prop where
  apm : v 0 1 < v 0 4
  apr : v 0 2 < v 0 4
  aps : v 0 3 < v 0 4
  aqx : v 0 5 < v 0 8
  axrs : v 0 8 ≤ v 0 2 + v 0 3
  cpm : v 2 4 < v 2 1
  cqm : v 2 5 < v 2 1
  crs : v 2 2 + v 2 3 < v 2 8
  a2x : v 0 2 < v 0 8
  a3x : v 0 3 < v 0 8
  ap45 : v 0 4 + v 0 5 < v 0 0
  ap42 : v 0 4 + v 0 2 < v 0 0
  ap43 : v 0 4 + v 0 3 < v 0 0
  ap52 : v 0 5 + v 0 2 < v 0 0
  ap53 : v 0 5 + v 0 3 < v 0 0
  ap23 : v 0 2 + v 0 3 < v 0 0
  dp42 : v 3 4 + v 3 2 ≤ v 3 0
  dp43 : v 3 4 + v 3 3 ≤ v 3 0
  dp23 : v 3 2 + v 3 3 ≤ v 3 0
  cp42 : v 2 4 + v 2 2 ≤ v 2 1 + v 2 8
  cp43 : v 2 4 + v 2 3 ≤ v 2 1 + v 2 8
  hR : v 1 6 + v 1 7 < v 1 4 + v 1 2
  brq : v 1 5 < v 1 2
  bpmS : v 1 1 + v 1 3 < v 1 4
  cg53 : v 2 5 + v 2 3 < v 2 0

theorem entrance_caps_1
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f old 2 0 8)
    (pr : StartPrices v) (hNo : ¬ HasCompleteEFX v) : EntranceCaps1 v := by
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

  have apm : v 0 1 < v 0 4 := by linarith
  have apr : v 0 2 < v 0 4 := by linarith
  have aps : v 0 3 < v 0 4 := by linarith
  have aqx : v 0 5 < v 0 8 := by linarith
  have axrs : v 0 8 ≤ v 0 2 + v 0 3 := by linarith
  have cpm : v 2 4 < v 2 1 := by linarith
  have cqm : v 2 5 < v 2 1 := by linarith
  have crs : v 2 2 + v 2 3 < v 2 8 := by linarith
  have a2x : v 0 2 < v 0 8 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{4,2},{6,7},{1,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> first | indirectC_row_balance v | linarith
  have a3x : v 0 3 < v 0 8 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{4,3},{6,7},{1,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> first | indirectC_row_balance v | linarith
  have ap45 : v 0 4 + v 0 5 < v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{4,5},{6,7},{1,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> first | indirectC_row_balance v | linarith
  have ap42 : v 0 4 + v 0 2 < v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{4,2},{6,7},{1,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> first | indirectC_row_balance v | linarith
  have ap43 : v 0 4 + v 0 3 < v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{4,3},{6,7},{1,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> first | indirectC_row_balance v | linarith
  have ap52 : v 0 5 + v 0 2 < v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{5,2},{6,7},{1,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> first | indirectC_row_balance v | linarith
  have ap53 : v 0 5 + v 0 3 < v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{5,3},{6,7},{1,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> first | indirectC_row_balance v | linarith
  have ap23 : v 0 2 + v 0 3 < v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{2,3},{6,7},{1,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> first | indirectC_row_balance v | linarith
  have dp42 : v 3 4 + v 3 2 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{6,7},{1,8},{4,2}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> first | indirectC_row_balance v | linarith
  have dp43 : v 3 4 + v 3 3 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{6,7},{1,8},{4,3}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> first | indirectC_row_balance v | linarith
  have dp23 : v 3 2 + v 3 3 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{6,7},{1,8},{2,3}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> first | indirectC_row_balance v | linarith
  have cp42 : v 2 4 + v 2 2 ≤ v 2 1 + v 2 8 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{1,8,3},{6,7},{4,2},{0}] : Agent → Finset Good))
      (r := 3) (t := 0) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> first | indirectC_row_balance v | linarith
    · first
      | indirectC_triple_heads v
      | intro i hi g hg
        fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
  have cp43 : v 2 4 + v 2 3 ≤ v 2 1 + v 2 8 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{1,8,2},{6,7},{4,3},{0}] : Agent → Finset Good))
      (r := 3) (t := 0) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> first | indirectC_row_balance v | linarith
    · first
      | indirectC_triple_heads v
      | intro i hi g hg
        fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
  have hR : v 1 6 + v 1 7 < v 1 4 + v 1 2 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{4,2,3},{6,7},{1,8},{0}] : Agent → Finset Good))
      (r := 3) (t := 0) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> first | indirectC_row_balance v | linarith
    · first
      | indirectC_triple_heads v
      | intro i hi g hg
        fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
  have brq : v 1 5 < v 1 2 := by linarith
  have bpmS : v 1 1 + v 1 3 < v 1 4 := by linarith
  have cg53 : v 2 5 + v 2 3 < v 2 0 := by linarith
  exact ⟨apm, apr, aps, aqx, axrs, cpm, cqm, crs, a2x, a3x, ap45, ap42, ap43, ap52, ap53, ap23, dp42, dp43, dp23, cp42, cp43, hR, brq, bpmS, cg53⟩

end Pro4AllShared.IndirectC
