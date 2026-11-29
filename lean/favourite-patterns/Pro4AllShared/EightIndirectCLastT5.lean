import Pro4AllShared.EightIndirectCLastBarWide
import Pro4AllShared.IndirectCStaticBounds
import Pro4AllShared.EightSafeGeometry
import Pro4AllShared.EightIndirectCBase

set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Pro4AllShared.IndirectC
open EFXFourThird EFXThirdMethod.Foundation

theorem last_C_width_t5
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (pr : StrongPrices v)
    (hbwidth : HeadBound v 1 F (v 1 6 + v 1 2))
    (hC : v 2 1 + v 2 8 < v 2 5 + v 2 7 + v 2 3)
    (hmin : v 2 4 ≤ v 2 5 ∧ v 2 4 ≤ v 2 7 ∧ v 2 4 ≤ v 2 3)
    (hB : v 1 6 + v 1 2 < v 1 1 + v 1 4)
    (hS : v 2 5 + v 2 7 + v 2 3 < v 2 6 + v 2 8)
    (hbr : v 2 7 + v 2 2 ≤ v 2 6 + v 2 8)
    (htmin : ∀ g ∈ ({7,2,5,3} : Finset Good), v 2 5 ≤ v 2 g)
    (hpaid : v 2 6 + v 2 8 < value v 2 (({7,2,5,3} : Finset Good).erase 5))
 : HasCompleteEFX v := by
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
  have a_px := pr.a_px
  have a_x := pr.a_x
  have b_paid := pr.b_paid
  have b_Q := pr.b_Q
  have b_R := pr.b_R
  have b_a := pr.b_a
  have b_p := pr.b_p
  have c_paid := pr.c_paid
  have c_rs := pr.c_rs
  have c_P := pr.c_P
  have c_Q := pr.c_Q
  have c_T := pr.c_T
  have d_deficient := pr.d_deficient
  have d_P := pr.d_P
  have d_T := pr.d_T
  have d_pr := pr.d_pr
  rcases pr.a_p with ⟨apm, apr, aps⟩
  rcases pr.a_refunds with ⟨aqx, arx, asx⟩
  rcases pr.b_r with ⟨brq, brs⟩
  rcases pr.b_b with ⟨bbq, bbs⟩
  rcases pr.b_x with ⟨bxp, bxq⟩
  rcases pr.b_append with ⟨baq, bas⟩
  rcases pr.c_m with ⟨cpm, cqm, crm, csm⟩
  rcases pr.c_Pmixed with ⟨cpx, cqx⟩
  rcases pr.c_msmall with ⟨cmb, cmq, cms⟩
  rcases pr.d_x with ⟨dxa, dxb⟩
  have a42 := pr.a_small 4 (by decide) 2 (by decide)
  have a43 := pr.a_small 4 (by decide) 3 (by decide)
  have a62 := pr.a_small 6 (by decide) 2 (by decide)
  have a63 := pr.a_small 6 (by decide) 3 (by decide)
  have bt1 := pr.b_Tmixed 1 (by decide)
  have bt2 := pr.b_Tmixed 2 (by decide)
  have bt3 := pr.b_Tmixed 3 (by decide)
  have dt1 := pr.d_mixed 1 (by decide)
  have dt2 := pr.d_mixed 2 (by decide)
  have dt3 := pr.d_mixed 3 (by decide)
  have dt4 := pr.d_mixed 4 (by decide)
  have dt5 := pr.d_mixed 5 (by decide)
  rcases pr.d_refunds 2 (by decide) with ⟨d2a, d2b⟩
  rcases pr.d_refunds 5 (by decide) with ⟨d5a, d5b⟩
  rcases pr.d_refunds 3 (by decide) with ⟨d3a, d3b⟩
  have cg67 := pr.c_noG 6 (by decide) 7 (by decide) (by decide)
  have cg65 := pr.c_noG 6 (by decide) 5 (by decide) (by decide)
  have cg63 := pr.c_noG 6 (by decide) 3 (by decide) (by decide)
  have cg75 := pr.c_noG 7 (by decide) 5 (by decide) (by decide)
  have cg73 := pr.c_noG 7 (by decide) 3 (by decide) (by decide)
  have cg53 := pr.c_noG 5 (by decide) 3 (by decide) (by decide)
  have f0_45 := pr.f_pairs 0 4 (by decide) 5 (by decide) (by decide)
  have f0_47 := pr.f_pairs 0 4 (by decide) 7 (by decide) (by decide)
  have f0_43 := pr.f_pairs 0 4 (by decide) 3 (by decide) (by decide)
  have f0_57 := pr.f_pairs 0 5 (by decide) 7 (by decide) (by decide)
  have f0_53 := pr.f_pairs 0 5 (by decide) 3 (by decide) (by decide)
  have f0_73 := pr.f_pairs 0 7 (by decide) 3 (by decide) (by decide)
  have f1_45 := pr.f_pairs 1 4 (by decide) 5 (by decide) (by decide)
  have f1_47 := pr.f_pairs 1 4 (by decide) 7 (by decide) (by decide)
  have f1_43 := pr.f_pairs 1 4 (by decide) 3 (by decide) (by decide)
  have f1_57 := pr.f_pairs 1 5 (by decide) 7 (by decide) (by decide)
  have f1_53 := pr.f_pairs 1 5 (by decide) 3 (by decide) (by decide)
  have f1_73 := pr.f_pairs 1 7 (by decide) 3 (by decide) (by decide)
  have f2_45 := pr.f_pairs 2 4 (by decide) 5 (by decide) (by decide)
  have f2_47 := pr.f_pairs 2 4 (by decide) 7 (by decide) (by decide)
  have f2_43 := pr.f_pairs 2 4 (by decide) 3 (by decide) (by decide)
  have f2_57 := pr.f_pairs 2 5 (by decide) 7 (by decide) (by decide)
  have f2_53 := pr.f_pairs 2 5 (by decide) 3 (by decide) (by decide)
  have f2_73 := pr.f_pairs 2 7 (by decide) 3 (by decide) (by decide)
  have f3_45 := pr.f_pairs 3 4 (by decide) 5 (by decide) (by decide)
  have f3_47 := pr.f_pairs 3 4 (by decide) 7 (by decide) (by decide)
  have f3_43 := pr.f_pairs 3 4 (by decide) 3 (by decide) (by decide)
  have f3_57 := pr.f_pairs 3 5 (by decide) 7 (by decide) (by decide)
  have f3_53 := pr.f_pairs 3 5 (by decide) 3 (by decide) (by decide)
  have f3_73 := pr.f_pairs 3 7 (by decide) 3 (by decide) (by decide)
  norm_num [pairBudget] at f0_45 f0_47 f0_43 f0_57 f0_53 f0_73 f1_45 f1_47 f1_43 f1_57 f1_53 f1_73 f2_45 f2_47 f2_43 f2_57 f2_53 f2_73 f3_45 f3_47 f3_43 f3_57 f3_53 f3_73
  have aw4 := pr.a_width 4 (by decide)
  have dw4 := pr.d_width 4 (by decide)
  have aw5 := pr.a_width 5 (by decide)
  have dw5 := pr.d_width 5 (by decide)
  have aw7 := pr.a_width 7 (by decide)
  have dw7 := pr.d_width 7 (by decide)
  have aw3 := pr.a_width 3 (by decide)
  have dw3 := pr.d_width 3 (by decide)
  norm_num [F, value] at aw4 dw4 aw5 dw5 aw7 dw7 aw3 dw3
  have bw4 := hbwidth 4 (by decide)
  have bw5 := hbwidth 5 (by decide)
  have bw7 := hbwidth 7 (by decide)
  have bw3 := hbwidth 3 (by decide)
  norm_num [F, value] at bw4 bw5 bw7 bw3
  rcases hmin with ⟨cmq', cmb', cms'⟩
  have bmr : v 1 2 < v 1 1 := by linarith
  have bp2r : 2 * v 1 2 < v 1 4 := by linarith
  have bm2rs : 2 * v 1 2 - v 1 3 < v 1 1 := by linarith
  have cam : v 2 1 < v 2 6 := by linarith
  have cbr : v 2 2 < v 2 7 := by linarith
  have hmin := And.intro cmq' (And.intro cmb' cms')
  have factsBarPair := last_barpair_facts hn he hf pr hbwidth hC hmin hB hS hbr hNo
  have bmK253 := factsBarPair.bmK253
  have bsK253 := factsBarPair.bsK253
  have bmK753 := factsBarPair.bmK753
  have bsK753 := factsBarPair.bsK753
  have bmK723 := factsBarPair.bmK723
  have bsK723 := factsBarPair.bsK723
  have bmK725 := factsBarPair.bmK725
  have bsK725 := factsBarPair.bsK725
  have csK72 := factsBarPair.csK72
  have csK75 := factsBarPair.csK75
  have csK73 := factsBarPair.csK73
  have csK25 := factsBarPair.csK25
  have csK23 := factsBarPair.csK23
  have csK53 := factsBarPair.csK53
  have kpair0_72 := factsBarPair.kpair0_72
  have kpair0_75 := factsBarPair.kpair0_75
  have kpair0_73 := factsBarPair.kpair0_73
  have kpair0_25 := factsBarPair.kpair0_25
  have kpair0_23 := factsBarPair.kpair0_23
  have kpair0_53 := factsBarPair.kpair0_53
  have kpair3_72 := factsBarPair.kpair3_72
  have kpair3_75 := factsBarPair.kpair3_75
  have kpair3_73 := factsBarPair.kpair3_73
  have kpair3_25 := factsBarPair.kpair3_25
  have kpair3_23 := factsBarPair.kpair3_23
  have kpair3_53 := factsBarPair.kpair3_53
  have factsBarWide := last_barwide_facts hn he hf pr hbwidth hC hmin hB hS hbr hNo
  have kwide0_253 := factsBarWide.kwide0_253
  have kwide0_753 := factsBarWide.kwide0_753
  have kwide0_723 := factsBarWide.kwide0_723
  have kwide0_725 := factsBarWide.kwide0_725
  have kwide3_253 := factsBarWide.kwide3_253
  have kwide3_753 := factsBarWide.kwide3_753
  have kwide3_723 := factsBarWide.kwide3_723
  have kwide3_725 := factsBarWide.kwide3_725
  have mt7 := htmin 7 (by decide)
  have mt2 := htmin 2 (by decide)
  have mt5 := htmin 5 (by decide)
  have mt3 := htmin 3 (by decide)
  norm_num [value] at hpaid
  have ycap0_68 : v 0 6 + v 0 8 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{6,8},{1,4},{7,2,3},{0}] : Agent → Finset Good))
      (r := 3) (t := 2) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · first
      | indirectC_triple_heads v
      | intro i hi g hg
        fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
  have ycap0_65 : v 0 6 + v 0 5 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{6,5},{1,4},{7,2,3},{0}] : Agent → Finset Good))
      (r := 3) (t := 2) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · first
      | indirectC_triple_heads v
      | intro i hi g hg
        fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
  have ycap0_85 : v 0 8 + v 0 5 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{8,5},{1,4},{7,2,3},{0}] : Agent → Finset Good))
      (r := 3) (t := 2) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · first
      | indirectC_triple_heads v
      | intro i hi g hg
        fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
  have ycap3_68 : v 3 6 + v 3 8 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{1,4},{7,2,3},{6,8}] : Agent → Finset Good))
      (r := 0) (t := 2) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · first
      | indirectC_triple_heads v
      | intro i hi g hg
        fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
  have ycap3_65 : v 3 6 + v 3 5 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{1,4},{7,2,3},{6,5}] : Agent → Finset Good))
      (r := 0) (t := 2) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · first
      | indirectC_triple_heads v
      | intro i hi g hg
        fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
  have ycap3_85 : v 3 8 + v 3 5 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{1,4},{7,2,3},{8,5}] : Agent → Finset Good))
      (r := 0) (t := 2) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · first
      | indirectC_triple_heads v
      | intro i hi g hg
        fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
  by_cases hchoiceA : v 0 7 + v 0 2 + v 0 3 ≤ v 0 6 + v 0 8 + v 0 5
  · by_cases hpeak : v 0 4 ≤ v 0 6 + v 0 8 + v 0 5
    · apply hNo
      refine ⟨(![{6,8,5},{1,4},{7,2,3},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
      first
      | indirectC_literal_heads v using hn
      | intro i j g hg
        fin_cases i <;> fin_cases j <;> fin_cases g <;>
          norm_num [value] at hg <;> norm_num [value] <;> linarith
    · have hpeak' : v 0 6 + v 0 8 + v 0 5 < v 0 4 := lt_of_not_ge hpeak
      have hAM : v 0 0 ≤ v 0 1 + v 0 4 := by linarith
      by_cases hchoiceB : v 1 7 + v 1 2 + v 1 3 ≤ v 1 6 + v 1 8 + v 1 5
      · apply hNo
        refine ⟨(![{1,4},{6,8,5},{7,2,3},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
        first
        | indirectC_literal_heads v using hn
        | intro i j g hg
          fin_cases i <;> fin_cases j <;> fin_cases g <;>
            norm_num [value] at hg <;> norm_num [value] <;> linarith
      · have hchoiceB' : v 1 6 + v 1 8 + v 1 5 < v 1 7 + v 1 2 + v 1 3 := lt_of_not_ge hchoiceB
        apply hNo
        refine ⟨(![{1,4},{7,2,3},{6,8,5},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
        first
        | indirectC_literal_heads v using hn
        | intro i j g hg
          fin_cases i <;> fin_cases j <;> fin_cases g <;>
            norm_num [value] at hg <;> norm_num [value] <;> linarith
  · have hchoiceA' : v 0 6 + v 0 8 + v 0 5 < v 0 7 + v 0 2 + v 0 3 := lt_of_not_ge hchoiceA
    by_cases hpeak : v 0 4 ≤ v 0 7 + v 0 2 + v 0 3
    · apply hNo
      refine ⟨(![{7,2,3},{1,4},{6,8,5},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
      first
      | indirectC_literal_heads v using hn
      | intro i j g hg
        fin_cases i <;> fin_cases j <;> fin_cases g <;>
          norm_num [value] at hg <;> norm_num [value] <;> linarith
    · have hpeak' : v 0 7 + v 0 2 + v 0 3 < v 0 4 := lt_of_not_ge hpeak
      have hAM : v 0 0 ≤ v 0 1 + v 0 4 := by linarith
      by_cases hchoiceB : v 1 7 + v 1 2 + v 1 3 ≤ v 1 6 + v 1 8 + v 1 5
      · apply hNo
        refine ⟨(![{1,4},{6,8,5},{7,2,3},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
        first
        | indirectC_literal_heads v using hn
        | intro i j g hg
          fin_cases i <;> fin_cases j <;> fin_cases g <;>
            norm_num [value] at hg <;> norm_num [value] <;> linarith
      · have hchoiceB' : v 1 6 + v 1 8 + v 1 5 < v 1 7 + v 1 2 + v 1 3 := lt_of_not_ge hchoiceB
        apply hNo
        refine ⟨(![{1,4},{7,2,3},{6,8,5},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
        first
        | indirectC_literal_heads v using hn
        | intro i j g hg
          fin_cases i <;> fin_cases j <;> fin_cases g <;>
            norm_num [value] at hg <;> norm_num [value] <;> linarith

end Pro4AllShared.IndirectC
