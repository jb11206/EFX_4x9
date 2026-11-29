import Pro4AllShared.EightIndirectCEntranceCaps7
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
abbrev StrongFinish : Prop :=
  ∀ {v : Valuation} {f : Agent → ℝ},
    Nonnegative v → (∀ i, Favorite v i (0 : Good)) →
    IsLocalFloor v 0 f → StrongPrices v → HasCompleteEFX v

theorem start_complete_from_strong (finish : StrongFinish)
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f old 2 0 8)
    (pr : StartPrices v) : HasCompleteEFX v := by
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
  have ws5 := entrance_caps_5 hn he hf hm pr hNo
  have ba5 := ws5.ba5
  have ba3 := ws5.ba3
  have bap := ws5.bap
  have bbq := ws5.bbq
  have bbs := ws5.bbs
  have aa2 := ws5.aa2
  have aa3 := ws5.aa3
  have cm7 := ws5.cm7
  have cm5 := ws5.cm5
  have cm3 := ws5.cm3
  have dpr := ws5.dpr
  have dar2 := ws5.dar2
  have dar3 := ws5.dar3
  have daq := ws5.daq
  have dbr2 := ws5.dbr2
  have dbr3 := ws5.dbr3
  have dbq := ws5.dbq
  have ws6 := entrance_caps_6 hn he hf hm pr hNo
  have fp1_45 := ws6.fp1_45
  have fp1_47 := ws6.fp1_47
  have fp1_43 := ws6.fp1_43
  have fp1_57 := ws6.fp1_57
  have fp1_53 := ws6.fp1_53
  have fp1_73 := ws6.fp1_73
  have fp2_45 := ws6.fp2_45
  have fp2_47 := ws6.fp2_47
  have fp2_43 := ws6.fp2_43
  have fp2_57 := ws6.fp2_57
  have fp2_53 := ws6.fp2_53
  have fp2_73 := ws6.fp2_73
  have fp0_45 := ws6.fp0_45
  have fp0_47 := ws6.fp0_47
  have fp0_43 := ws6.fp0_43
  have fp0_57 := ws6.fp0_57
  have fp0_53 := ws6.fp0_53
  have fp0_73 := ws6.fp0_73
  have fp3_45 := ws6.fp3_45
  have fp3_47 := ws6.fp3_47
  have fp3_43 := ws6.fp3_43
  have fp3_57 := ws6.fp3_57
  have fp3_53 := ws6.fp3_53
  have fp3_73 := ws6.fp3_73
  have ws7 := entrance_caps_7 hn he hf hm pr hNo
  have fwA573 := ws7.fwA573
  have fwA473 := ws7.fwA473
  have fwA453 := ws7.fwA453
  have fwA457 := ws7.fwA457
  have fwD573 := ws7.fwD573
  have fwD473 := ws7.fwD473
  have fwD453 := ws7.fwD453
  have fwD457 := ws7.fwD457
  have hp : StrongPrices v := by
    refine
      { a_funded := pr.a_funded
        a_px := pr.a_cash
        a_p := ⟨apm,apr,aps⟩
        a_refunds := ⟨aqx,a2x,a3x⟩
        a_x := axrs
        a_Q := pr.a_Q
        a_small := ?_
        b_paid := pr.b_funded
        b_Q := pr.b_to_d
        b_R := hR
        b_a := bap
        b_p := bpmS
        b_T := by linarith
        b_r := ⟨brq,pr.r_greatest_B⟩
        b_b := ⟨bbq,bbs⟩
        b_x := ⟨bxp,bxq⟩
        b_append := ⟨ba5,ba3⟩
        b_Tmixed := ?_
        c_paid := pr.c_cash
        c_m := ⟨cpm,cqm,crm,csm⟩
        c_rs := crs
        c_P := pg2
        c_Q := pr.c_Q
        c_T := by linarith
        c_Pmixed := ⟨pc24,pc25⟩
        c_noG := ?_
        c_msmall := ⟨cm7,cm5,cm3⟩
        d_deficient := pr.d_deficient
        d_P := pg3
        d_T := by linarith
        d_mixed := ?_
        d_pr := dpr
        d_x := ⟨dxa,dxb⟩
        d_refunds := ?_
        f_pairs := ?_
        a_width := ?_
        d_width := ?_ }
    · intro p hp q hq
      fin_cases p <;> fin_cases q <;> norm_num at hp <;> norm_num at hq <;> norm_num <;> linarith
    · intro g hg
      fin_cases g <;> norm_num at hg <;> norm_num <;> linarith
    · intro p hp q hq hpq
      fin_cases p <;> fin_cases q <;> norm_num at hp <;> norm_num at hq <;> norm_num at hpq <;> norm_num <;> linarith
    · intro g hg
      fin_cases g <;> norm_num at hg <;> norm_num <;> linarith
    · intro g hg
      fin_cases g <;> norm_num at hg <;> norm_num <;> constructor <;> linarith
    · intro i p hp q hq hpq
      fin_cases i <;> fin_cases p <;> fin_cases q <;>
        norm_num [F, pairBudget] at hp <;> norm_num [F, pairBudget] at hq <;> norm_num [F, pairBudget] at hpq <;> norm_num [F, pairBudget] <;> linarith
    · intro g hg
      fin_cases g <;> norm_num [F, value] at hg <;> norm_num [F, value] <;> linarith
    · intro g hg
      fin_cases g <;> norm_num [F, value] at hg <;> norm_num [F, value] <;> linarith
  exact hNo (finish hn he hf hp)

end Pro4AllShared.IndirectC
