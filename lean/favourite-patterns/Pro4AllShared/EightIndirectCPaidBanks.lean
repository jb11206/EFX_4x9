import Pro4AllShared.IndirectCStaticBounds
import Pro4AllShared.EightSafeGeometry
import Pro4AllShared.EightIndirectCBasicWidths

set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Pro4AllShared.IndirectC
open EFXFourThird EFXThirdMethod.Foundation

/-- The extra r+q invoice in the width omitting q. The two literal cash
banks and all greatest-head chooser cases are the Chapter 9 recuts. -/
theorem b_width_omit_q_paid_bank_complete
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (pr : StrongPrices v)
    (hPplusS : v 1 4 + v 1 5 + v 1 3 ≤ v 1 6 + v 1 2)
    (hpaid : v 1 6 + v 1 2 < v 1 4 + v 1 7 + v 1 3)
    (hL : v 1 4 + v 1 7 + v 1 3 < v 1 2 + v 1 5) : HasCompleteEFX v := by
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
  have a_Q := pr.a_Q
  have b_T := pr.b_T
  have bqa : v 1 6 < v 1 5 := by first | indirectC_row_balance v | linarith
  have bpsr : v 1 4 + v 1 3 < v 1 2 := by first | indirectC_row_balance v | linarith
  by_cases hCap : v 2 6 + v 2 4 ≤ v 2 1 + v 2 8
  · have bK743 : v 1 7 + v 1 4 + v 1 3 ≤ v 1 2 + v 1 5 := by first | indirectC_row_balance v | linarith
    have bK643 : v 1 6 + v 1 4 + v 1 3 ≤ v 1 2 + v 1 5 := by first | indirectC_row_balance v | linarith
    have bK673 : v 1 6 + v 1 7 + v 1 3 ≤ v 1 2 + v 1 5 := by first | indirectC_row_balance v | linarith
    have bK674 : v 1 6 + v 1 7 + v 1 4 ≤ v 1 2 + v 1 5 := by first | indirectC_row_balance v | linarith
    have cK67 : v 2 6 + v 2 7 ≤ v 2 1 + v 2 8 := by first | indirectC_row_balance v | linarith
    have cK64 : v 2 6 + v 2 4 ≤ v 2 1 + v 2 8 := by first | indirectC_row_balance v | linarith
    have cK63 : v 2 6 + v 2 3 ≤ v 2 1 + v 2 8 := by first | indirectC_row_balance v | linarith
    have cK74 : v 2 7 + v 2 4 ≤ v 2 1 + v 2 8 := by first | indirectC_row_balance v | linarith
    have cK73 : v 2 7 + v 2 3 ≤ v 2 1 + v 2 8 := by first | indirectC_row_balance v | linarith
    have cK43 : v 2 4 + v 2 3 ≤ v 2 1 + v 2 8 := by first | indirectC_row_balance v | linarith
    have kp0_67 : v 0 6 + v 0 7 ≤ v 0 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{6,7},{2,5},{1,8},{0}] : Agent → Finset Good))
        (r := 3) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    have kp0_64 : v 0 6 + v 0 4 ≤ v 0 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{6,4},{2,5},{1,8},{0}] : Agent → Finset Good))
        (r := 3) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    have kp0_63 : v 0 6 + v 0 3 ≤ v 0 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{6,3},{2,5},{1,8},{0}] : Agent → Finset Good))
        (r := 3) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    have kp0_74 : v 0 7 + v 0 4 ≤ v 0 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{7,4},{2,5},{1,8},{0}] : Agent → Finset Good))
        (r := 3) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    have kp0_73 : v 0 7 + v 0 3 ≤ v 0 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{7,3},{2,5},{1,8},{0}] : Agent → Finset Good))
        (r := 3) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    have kp0_43 : v 0 4 + v 0 3 ≤ v 0 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{4,3},{2,5},{1,8},{0}] : Agent → Finset Good))
        (r := 3) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    have kp3_67 : v 3 6 + v 3 7 ≤ v 3 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{2,5},{1,8},{6,7}] : Agent → Finset Good))
        (r := 0) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    have kp3_64 : v 3 6 + v 3 4 ≤ v 3 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{2,5},{1,8},{6,4}] : Agent → Finset Good))
        (r := 0) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    have kp3_63 : v 3 6 + v 3 3 ≤ v 3 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{2,5},{1,8},{6,3}] : Agent → Finset Good))
        (r := 0) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    have kp3_74 : v 3 7 + v 3 4 ≤ v 3 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{2,5},{1,8},{7,4}] : Agent → Finset Good))
        (r := 0) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    have kp3_73 : v 3 7 + v 3 3 ≤ v 3 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{2,5},{1,8},{7,3}] : Agent → Finset Good))
        (r := 0) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    have kp3_43 : v 3 4 + v 3 3 ≤ v 3 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{2,5},{1,8},{4,3}] : Agent → Finset Good))
        (r := 0) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    have kw0_743 : v 0 7 + v 0 4 + v 0 3 ≤ v 0 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{7,4,3},{2,5},{1,8},{0}] : Agent → Finset Good))
        (r := 3) (t := 0) hn he hf
        (by decide) (by decide) (by decide) (by decide)
      · intro i
        fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
      · first
        | indirectC_triple_heads v
        | intro i hi g hg
          fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
    have kw0_643 : v 0 6 + v 0 4 + v 0 3 ≤ v 0 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{6,4,3},{2,5},{1,8},{0}] : Agent → Finset Good))
        (r := 3) (t := 0) hn he hf
        (by decide) (by decide) (by decide) (by decide)
      · intro i
        fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
      · first
        | indirectC_triple_heads v
        | intro i hi g hg
          fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
    have kw0_673 : v 0 6 + v 0 7 + v 0 3 ≤ v 0 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{6,7,3},{2,5},{1,8},{0}] : Agent → Finset Good))
        (r := 3) (t := 0) hn he hf
        (by decide) (by decide) (by decide) (by decide)
      · intro i
        fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
      · first
        | indirectC_triple_heads v
        | intro i hi g hg
          fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
    have kw0_674 : v 0 6 + v 0 7 + v 0 4 ≤ v 0 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{6,7,4},{2,5},{1,8},{0}] : Agent → Finset Good))
        (r := 3) (t := 0) hn he hf
        (by decide) (by decide) (by decide) (by decide)
      · intro i
        fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
      · first
        | indirectC_triple_heads v
        | intro i hi g hg
          fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
    have kw3_743 : v 3 7 + v 3 4 + v 3 3 ≤ v 3 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{1,8},{7,4,3}] : Agent → Finset Good))
        (r := 0) (t := 3) hn he hf
        (by decide) (by decide) (by decide) (by decide)
      · intro i
        fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
      · first
        | indirectC_triple_heads v
        | intro i hi g hg
          fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
    have kw3_643 : v 3 6 + v 3 4 + v 3 3 ≤ v 3 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{1,8},{6,4,3}] : Agent → Finset Good))
        (r := 0) (t := 3) hn he hf
        (by decide) (by decide) (by decide) (by decide)
      · intro i
        fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
      · first
        | indirectC_triple_heads v
        | intro i hi g hg
          fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
    have kw3_673 : v 3 6 + v 3 7 + v 3 3 ≤ v 3 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{1,8},{6,7,3}] : Agent → Finset Good))
        (r := 0) (t := 3) hn he hf
        (by decide) (by decide) (by decide) (by decide)
      · intro i
        fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
      · first
        | indirectC_triple_heads v
        | intro i hi g hg
          fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
    have kw3_674 : v 3 6 + v 3 7 + v 3 4 ≤ v 3 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{1,8},{6,7,4}] : Agent → Finset Good))
        (r := 0) (t := 3) hn he hf
        (by decide) (by decide) (by decide) (by decide)
      · intro i
        fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
      · first
        | indirectC_triple_heads v
        | intro i hi g hg
          fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
    by_cases hstable : HeadBound v 2 ({6,7,4,3} : Finset Good) (v 2 1 + v 2 8)
    · have cw6 := hstable 6 (by decide)
      have cw7 := hstable 7 (by decide)
      have cw4 := hstable 4 (by decide)
      have cw3 := hstable 3 (by decide)
      norm_num [value] at cw6 cw7 cw4 cw3
      apply hNo
      refine ⟨(![{0},{2,5},{1,8},{6,7,4,3}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
      first
      | indirectC_literal_heads v using hn
      | intro i j g hg
        fin_cases i <;> fin_cases j <;> fin_cases g <;>
          norm_num [value] at hg <;> norm_num [value] <;> linarith
    · obtain ⟨t, ht, htmin, hpaidC⟩ := greatest_deletion_of_fee hstable
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · have mt6 := htmin 6 (by decide)
        have mt7 := htmin 7 (by decide)
        have mt4 := htmin 4 (by decide)
        have mt3 := htmin 3 (by decide)
        norm_num [value] at hpaidC
        have dy3_18 : v 3 1 + v 3 8 ≤ v 3 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{7,4,3},{1,8}] : Agent → Finset Good))
            (r := 0) (t := 2) hn he hf
            (by decide) (by decide) (by decide) (by decide)
          · intro i
            fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
          · first
            | indirectC_triple_heads v
            | intro i hi g hg
              fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
        have dy3_16 : v 3 1 + v 3 6 ≤ v 3 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{7,4,3},{1,6}] : Agent → Finset Good))
            (r := 0) (t := 2) hn he hf
            (by decide) (by decide) (by decide) (by decide)
          · intro i
            fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
          · first
            | indirectC_triple_heads v
            | intro i hi g hg
              fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
        have dy3_86 : v 3 8 + v 3 6 ≤ v 3 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{7,4,3},{8,6}] : Agent → Finset Good))
            (r := 0) (t := 2) hn he hf
            (by decide) (by decide) (by decide) (by decide)
          · intro i
            fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
          · first
            | indirectC_triple_heads v
            | intro i hi g hg
              fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
        by_cases hchoice : v 0 7 + v 0 4 + v 0 3 ≤ v 0 1 + v 0 8 + v 0 6
        · apply hNo
          refine ⟨(![{1,8,6},{2,5},{7,4,3},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
          first
          | indirectC_literal_heads v using hn
          | intro i j g hg
            fin_cases i <;> fin_cases j <;> fin_cases g <;>
              norm_num [value] at hg <;> norm_num [value] <;> linarith
        · have hchoice' : v 0 1 + v 0 8 + v 0 6 < v 0 7 + v 0 4 + v 0 3 := lt_of_not_ge hchoice
          apply hNo
          refine ⟨(![{7,4,3},{2,5},{1,8,6},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
          first
          | indirectC_literal_heads v using hn
          | intro i j g hg
            fin_cases i <;> fin_cases j <;> fin_cases g <;>
              norm_num [value] at hg <;> norm_num [value] <;> linarith
      · have mt6 := htmin 6 (by decide)
        have mt7 := htmin 7 (by decide)
        have mt4 := htmin 4 (by decide)
        have mt3 := htmin 3 (by decide)
        norm_num [value] at hpaidC
        have dy3_18 : v 3 1 + v 3 8 ≤ v 3 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{6,4,3},{1,8}] : Agent → Finset Good))
            (r := 0) (t := 2) hn he hf
            (by decide) (by decide) (by decide) (by decide)
          · intro i
            fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
          · first
            | indirectC_triple_heads v
            | intro i hi g hg
              fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
        have dy3_17 : v 3 1 + v 3 7 ≤ v 3 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{6,4,3},{1,7}] : Agent → Finset Good))
            (r := 0) (t := 2) hn he hf
            (by decide) (by decide) (by decide) (by decide)
          · intro i
            fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
          · first
            | indirectC_triple_heads v
            | intro i hi g hg
              fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
        have dy3_87 : v 3 8 + v 3 7 ≤ v 3 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{6,4,3},{8,7}] : Agent → Finset Good))
            (r := 0) (t := 2) hn he hf
            (by decide) (by decide) (by decide) (by decide)
          · intro i
            fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
          · first
            | indirectC_triple_heads v
            | intro i hi g hg
              fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
        by_cases hchoice : v 0 6 + v 0 4 + v 0 3 ≤ v 0 1 + v 0 8 + v 0 7
        · apply hNo
          refine ⟨(![{1,8,7},{2,5},{6,4,3},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
          first
          | indirectC_literal_heads v using hn
          | intro i j g hg
            fin_cases i <;> fin_cases j <;> fin_cases g <;>
              norm_num [value] at hg <;> norm_num [value] <;> linarith
        · have hchoice' : v 0 1 + v 0 8 + v 0 7 < v 0 6 + v 0 4 + v 0 3 := lt_of_not_ge hchoice
          apply hNo
          refine ⟨(![{6,4,3},{2,5},{1,8,7},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
          first
          | indirectC_literal_heads v using hn
          | intro i j g hg
            fin_cases i <;> fin_cases j <;> fin_cases g <;>
              norm_num [value] at hg <;> norm_num [value] <;> linarith
      · have mt6 := htmin 6 (by decide)
        have mt7 := htmin 7 (by decide)
        have mt4 := htmin 4 (by decide)
        have mt3 := htmin 3 (by decide)
        norm_num [value] at hpaidC
        have dy3_18 : v 3 1 + v 3 8 ≤ v 3 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{6,7,3},{1,8}] : Agent → Finset Good))
            (r := 0) (t := 2) hn he hf
            (by decide) (by decide) (by decide) (by decide)
          · intro i
            fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
          · first
            | indirectC_triple_heads v
            | intro i hi g hg
              fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
        have dy3_14 : v 3 1 + v 3 4 ≤ v 3 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{6,7,3},{1,4}] : Agent → Finset Good))
            (r := 0) (t := 2) hn he hf
            (by decide) (by decide) (by decide) (by decide)
          · intro i
            fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
          · first
            | indirectC_triple_heads v
            | intro i hi g hg
              fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
        have dy3_84 : v 3 8 + v 3 4 ≤ v 3 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{6,7,3},{8,4}] : Agent → Finset Good))
            (r := 0) (t := 2) hn he hf
            (by decide) (by decide) (by decide) (by decide)
          · intro i
            fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
          · first
            | indirectC_triple_heads v
            | intro i hi g hg
              fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
        by_cases hchoice : v 0 6 + v 0 7 + v 0 3 ≤ v 0 1 + v 0 8 + v 0 4
        · apply hNo
          refine ⟨(![{1,8,4},{2,5},{6,7,3},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
          first
          | indirectC_literal_heads v using hn
          | intro i j g hg
            fin_cases i <;> fin_cases j <;> fin_cases g <;>
              norm_num [value] at hg <;> norm_num [value] <;> linarith
        · have hchoice' : v 0 1 + v 0 8 + v 0 4 < v 0 6 + v 0 7 + v 0 3 := lt_of_not_ge hchoice
          apply hNo
          refine ⟨(![{6,7,3},{2,5},{1,8,4},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
          first
          | indirectC_literal_heads v using hn
          | intro i j g hg
            fin_cases i <;> fin_cases j <;> fin_cases g <;>
              norm_num [value] at hg <;> norm_num [value] <;> linarith
      · have mt6 := htmin 6 (by decide)
        have mt7 := htmin 7 (by decide)
        have mt4 := htmin 4 (by decide)
        have mt3 := htmin 3 (by decide)
        norm_num [value] at hpaidC
        have dy3_18 : v 3 1 + v 3 8 ≤ v 3 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{6,7,4},{1,8}] : Agent → Finset Good))
            (r := 0) (t := 2) hn he hf
            (by decide) (by decide) (by decide) (by decide)
          · intro i
            fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
          · first
            | indirectC_triple_heads v
            | intro i hi g hg
              fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
        have dy3_13 : v 3 1 + v 3 3 ≤ v 3 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{6,7,4},{1,3}] : Agent → Finset Good))
            (r := 0) (t := 2) hn he hf
            (by decide) (by decide) (by decide) (by decide)
          · intro i
            fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
          · first
            | indirectC_triple_heads v
            | intro i hi g hg
              fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
        have dy3_83 : v 3 8 + v 3 3 ≤ v 3 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{6,7,4},{8,3}] : Agent → Finset Good))
            (r := 0) (t := 2) hn he hf
            (by decide) (by decide) (by decide) (by decide)
          · intro i
            fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
          · first
            | indirectC_triple_heads v
            | intro i hi g hg
              fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
        by_cases hchoice : v 0 6 + v 0 7 + v 0 4 ≤ v 0 1 + v 0 8 + v 0 3
        · apply hNo
          refine ⟨(![{1,8,3},{2,5},{6,7,4},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
          first
          | indirectC_literal_heads v using hn
          | intro i j g hg
            fin_cases i <;> fin_cases j <;> fin_cases g <;>
              norm_num [value] at hg <;> norm_num [value] <;> linarith
        · have hchoice' : v 0 1 + v 0 8 + v 0 3 < v 0 6 + v 0 7 + v 0 4 := lt_of_not_ge hchoice
          apply hNo
          refine ⟨(![{6,7,4},{2,5},{1,8,3},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
          first
          | indirectC_literal_heads v using hn
          | intro i j g hg
            fin_cases i <;> fin_cases j <;> fin_cases g <;>
              norm_num [value] at hg <;> norm_num [value] <;> linarith
  · have hCap' : v 2 1 + v 2 8 < v 2 6 + v 2 4 := lt_of_not_ge hCap
    have cax : v 2 8 < v 2 6 := by first | indirectC_row_balance v | linarith
    have cbp : v 2 7 < v 2 4 := by first | indirectC_row_balance v | linarith
    have cbx : v 2 7 < v 2 8 := by first | indirectC_row_balance v | linarith
    have csp : v 2 3 < v 2 4 := by first | indirectC_row_balance v | linarith
    have bK873 : v 1 8 + v 1 7 + v 1 3 ≤ v 1 2 + v 1 5 := by first | indirectC_row_balance v | linarith
    have bK473 : v 1 4 + v 1 7 + v 1 3 ≤ v 1 2 + v 1 5 := by first | indirectC_row_balance v | linarith
    have bK483 : v 1 4 + v 1 8 + v 1 3 ≤ v 1 2 + v 1 5 := by first | indirectC_row_balance v | linarith
    have bK487 : v 1 4 + v 1 8 + v 1 7 ≤ v 1 2 + v 1 5 := by first | indirectC_row_balance v | linarith
    have cK48 : v 2 4 + v 2 8 ≤ v 2 6 + v 2 1 := by first | indirectC_row_balance v | linarith
    have cK47 : v 2 4 + v 2 7 ≤ v 2 6 + v 2 1 := by first | indirectC_row_balance v | linarith
    have cK43 : v 2 4 + v 2 3 ≤ v 2 6 + v 2 1 := by first | indirectC_row_balance v | linarith
    have cK87 : v 2 8 + v 2 7 ≤ v 2 6 + v 2 1 := by first | indirectC_row_balance v | linarith
    have cK83 : v 2 8 + v 2 3 ≤ v 2 6 + v 2 1 := by first | indirectC_row_balance v | linarith
    have cK73 : v 2 7 + v 2 3 ≤ v 2 6 + v 2 1 := by first | indirectC_row_balance v | linarith
    have kp0_48 : v 0 4 + v 0 8 ≤ v 0 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{4,8},{2,5},{6,1},{0}] : Agent → Finset Good))
        (r := 3) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    have kp0_47 : v 0 4 + v 0 7 ≤ v 0 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{4,7},{2,5},{6,1},{0}] : Agent → Finset Good))
        (r := 3) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    have kp0_43 : v 0 4 + v 0 3 ≤ v 0 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{4,3},{2,5},{6,1},{0}] : Agent → Finset Good))
        (r := 3) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    have kp0_87 : v 0 8 + v 0 7 ≤ v 0 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{8,7},{2,5},{6,1},{0}] : Agent → Finset Good))
        (r := 3) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    have kp0_83 : v 0 8 + v 0 3 ≤ v 0 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{8,3},{2,5},{6,1},{0}] : Agent → Finset Good))
        (r := 3) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    have kp0_73 : v 0 7 + v 0 3 ≤ v 0 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{7,3},{2,5},{6,1},{0}] : Agent → Finset Good))
        (r := 3) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    have kp3_48 : v 3 4 + v 3 8 ≤ v 3 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{2,5},{6,1},{4,8}] : Agent → Finset Good))
        (r := 0) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    have kp3_47 : v 3 4 + v 3 7 ≤ v 3 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{2,5},{6,1},{4,7}] : Agent → Finset Good))
        (r := 0) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    have kp3_43 : v 3 4 + v 3 3 ≤ v 3 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{2,5},{6,1},{4,3}] : Agent → Finset Good))
        (r := 0) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    have kp3_87 : v 3 8 + v 3 7 ≤ v 3 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{2,5},{6,1},{8,7}] : Agent → Finset Good))
        (r := 0) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    have kp3_83 : v 3 8 + v 3 3 ≤ v 3 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{2,5},{6,1},{8,3}] : Agent → Finset Good))
        (r := 0) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    have kp3_73 : v 3 7 + v 3 3 ≤ v 3 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{2,5},{6,1},{7,3}] : Agent → Finset Good))
        (r := 0) hn he hf
        (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    have kw3_873 : v 3 8 + v 3 7 + v 3 3 ≤ v 3 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{6,1},{8,7,3}] : Agent → Finset Good))
        (r := 0) (t := 3) hn he hf
        (by decide) (by decide) (by decide) (by decide)
      · intro i
        fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
      · first
        | indirectC_triple_heads v
        | intro i hi g hg
          fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
    have kw3_473 : v 3 4 + v 3 7 + v 3 3 ≤ v 3 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{6,1},{4,7,3}] : Agent → Finset Good))
        (r := 0) (t := 3) hn he hf
        (by decide) (by decide) (by decide) (by decide)
      · intro i
        fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
      · first
        | indirectC_triple_heads v
        | intro i hi g hg
          fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
    have kw3_483 : v 3 4 + v 3 8 + v 3 3 ≤ v 3 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{6,1},{4,8,3}] : Agent → Finset Good))
        (r := 0) (t := 3) hn he hf
        (by decide) (by decide) (by decide) (by decide)
      · intro i
        fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
      · first
        | indirectC_triple_heads v
        | intro i hi g hg
          fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
    have kw3_487 : v 3 4 + v 3 8 + v 3 7 ≤ v 3 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{6,1},{4,8,7}] : Agent → Finset Good))
        (r := 0) (t := 3) hn he hf
        (by decide) (by decide) (by decide) (by decide)
      · intro i
        fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
      · first
        | indirectC_triple_heads v
        | intro i hi g hg
          fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
    by_cases hstable : HeadBound v 2 ({4,8,7,3} : Finset Good) (v 2 6 + v 2 1)
    · have cw4 := hstable 4 (by decide)
      have cw8 := hstable 8 (by decide)
      have cw7 := hstable 7 (by decide)
      have cw3 := hstable 3 (by decide)
      norm_num [value] at cw4 cw8 cw7 cw3
      apply hNo
      refine ⟨(![{4,8,7,3},{2,5},{6,1},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
      first
      | indirectC_literal_heads v using hn
      | intro i j g hg
        fin_cases i <;> fin_cases j <;> fin_cases g <;>
          norm_num [value] at hg <;> norm_num [value] <;> linarith
    · obtain ⟨t, ht, htmin, hpaidC⟩ := greatest_deletion_of_fee hstable
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · have mt4 := htmin 4 (by decide)
        have mt8 := htmin 8 (by decide)
        have mt7 := htmin 7 (by decide)
        have mt3 := htmin 3 (by decide)
        norm_num [value] at hpaidC
        have dy3_61 : v 3 6 + v 3 1 ≤ v 3 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{8,7,3},{6,1}] : Agent → Finset Good))
            (r := 0) (t := 2) hn he hf
            (by decide) (by decide) (by decide) (by decide)
          · intro i
            fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
          · first
            | indirectC_triple_heads v
            | intro i hi g hg
              fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
        have dy3_64 : v 3 6 + v 3 4 ≤ v 3 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{8,7,3},{6,4}] : Agent → Finset Good))
            (r := 0) (t := 2) hn he hf
            (by decide) (by decide) (by decide) (by decide)
          · intro i
            fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
          · first
            | indirectC_triple_heads v
            | intro i hi g hg
              fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
        have dy3_14 : v 3 1 + v 3 4 ≤ v 3 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{8,7,3},{1,4}] : Agent → Finset Good))
            (r := 0) (t := 2) hn he hf
            (by decide) (by decide) (by decide) (by decide)
          · intro i
            fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
          · first
            | indirectC_triple_heads v
            | intro i hi g hg
              fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
        by_cases hchoice : v 0 8 + v 0 7 + v 0 3 ≤ v 0 6 + v 0 1 + v 0 4
        · apply hNo
          refine ⟨(![{6,1,4},{2,5},{8,7,3},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
          first
          | indirectC_literal_heads v using hn
          | intro i j g hg
            fin_cases i <;> fin_cases j <;> fin_cases g <;>
              norm_num [value] at hg <;> norm_num [value] <;> linarith
        · have hchoice' : v 0 6 + v 0 1 + v 0 4 < v 0 8 + v 0 7 + v 0 3 := lt_of_not_ge hchoice
          apply hNo
          refine ⟨(![{8,7,3},{2,5},{6,1,4},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
          first
          | indirectC_literal_heads v using hn
          | intro i j g hg
            fin_cases i <;> fin_cases j <;> fin_cases g <;>
              norm_num [value] at hg <;> norm_num [value] <;> linarith
      · have mt4 := htmin 4 (by decide)
        have mt8 := htmin 8 (by decide)
        have mt7 := htmin 7 (by decide)
        have mt3 := htmin 3 (by decide)
        norm_num [value] at hpaidC
        have dy3_61 : v 3 6 + v 3 1 ≤ v 3 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{4,7,3},{6,1}] : Agent → Finset Good))
            (r := 0) (t := 2) hn he hf
            (by decide) (by decide) (by decide) (by decide)
          · intro i
            fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
          · first
            | indirectC_triple_heads v
            | intro i hi g hg
              fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
        have dy3_68 : v 3 6 + v 3 8 ≤ v 3 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{4,7,3},{6,8}] : Agent → Finset Good))
            (r := 0) (t := 2) hn he hf
            (by decide) (by decide) (by decide) (by decide)
          · intro i
            fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
          · first
            | indirectC_triple_heads v
            | intro i hi g hg
              fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
        have dy3_18 : v 3 1 + v 3 8 ≤ v 3 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{4,7,3},{1,8}] : Agent → Finset Good))
            (r := 0) (t := 2) hn he hf
            (by decide) (by decide) (by decide) (by decide)
          · intro i
            fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
          · first
            | indirectC_triple_heads v
            | intro i hi g hg
              fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
        by_cases hchoice : v 0 4 + v 0 7 + v 0 3 ≤ v 0 6 + v 0 1 + v 0 8
        · apply hNo
          refine ⟨(![{6,1,8},{2,5},{4,7,3},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
          first
          | indirectC_literal_heads v using hn
          | intro i j g hg
            fin_cases i <;> fin_cases j <;> fin_cases g <;>
              norm_num [value] at hg <;> norm_num [value] <;> linarith
        · have hchoice' : v 0 6 + v 0 1 + v 0 8 < v 0 4 + v 0 7 + v 0 3 := lt_of_not_ge hchoice
          apply hNo
          refine ⟨(![{4,7,3},{2,5},{6,1,8},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
          first
          | indirectC_literal_heads v using hn
          | intro i j g hg
            fin_cases i <;> fin_cases j <;> fin_cases g <;>
              norm_num [value] at hg <;> norm_num [value] <;> linarith
      · have mt4 := htmin 4 (by decide)
        have mt8 := htmin 8 (by decide)
        have mt7 := htmin 7 (by decide)
        have mt3 := htmin 3 (by decide)
        norm_num [value] at hpaidC
        have dy3_61 : v 3 6 + v 3 1 ≤ v 3 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{4,8,3},{6,1}] : Agent → Finset Good))
            (r := 0) (t := 2) hn he hf
            (by decide) (by decide) (by decide) (by decide)
          · intro i
            fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
          · first
            | indirectC_triple_heads v
            | intro i hi g hg
              fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
        have dy3_67 : v 3 6 + v 3 7 ≤ v 3 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{4,8,3},{6,7}] : Agent → Finset Good))
            (r := 0) (t := 2) hn he hf
            (by decide) (by decide) (by decide) (by decide)
          · intro i
            fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
          · first
            | indirectC_triple_heads v
            | intro i hi g hg
              fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
        have dy3_17 : v 3 1 + v 3 7 ≤ v 3 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{4,8,3},{1,7}] : Agent → Finset Good))
            (r := 0) (t := 2) hn he hf
            (by decide) (by decide) (by decide) (by decide)
          · intro i
            fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
          · first
            | indirectC_triple_heads v
            | intro i hi g hg
              fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
        by_cases hchoice : v 0 4 + v 0 8 + v 0 3 ≤ v 0 6 + v 0 1 + v 0 7
        · apply hNo
          refine ⟨(![{6,1,7},{2,5},{4,8,3},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
          first
          | indirectC_literal_heads v using hn
          | intro i j g hg
            fin_cases i <;> fin_cases j <;> fin_cases g <;>
              norm_num [value] at hg <;> norm_num [value] <;> linarith
        · have hchoice' : v 0 6 + v 0 1 + v 0 7 < v 0 4 + v 0 8 + v 0 3 := lt_of_not_ge hchoice
          apply hNo
          refine ⟨(![{4,8,3},{2,5},{6,1,7},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
          first
          | indirectC_literal_heads v using hn
          | intro i j g hg
            fin_cases i <;> fin_cases j <;> fin_cases g <;>
              norm_num [value] at hg <;> norm_num [value] <;> linarith
      · have mt4 := htmin 4 (by decide)
        have mt8 := htmin 8 (by decide)
        have mt7 := htmin 7 (by decide)
        have mt3 := htmin 3 (by decide)
        norm_num [value] at hpaidC
        have dy3_61 : v 3 6 + v 3 1 ≤ v 3 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{4,8,7},{6,1}] : Agent → Finset Good))
            (r := 0) (t := 2) hn he hf
            (by decide) (by decide) (by decide) (by decide)
          · intro i
            fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
          · first
            | indirectC_triple_heads v
            | intro i hi g hg
              fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
        have dy3_63 : v 3 6 + v 3 3 ≤ v 3 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{4,8,7},{6,3}] : Agent → Finset Good))
            (r := 0) (t := 2) hn he hf
            (by decide) (by decide) (by decide) (by decide)
          · intro i
            fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
          · first
            | indirectC_triple_heads v
            | intro i hi g hg
              fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
        have dy3_13 : v 3 1 + v 3 3 ≤ v 3 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,5},{4,8,7},{1,3}] : Agent → Finset Good))
            (r := 0) (t := 2) hn he hf
            (by decide) (by decide) (by decide) (by decide)
          · intro i
            fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
          · first
            | indirectC_triple_heads v
            | intro i hi g hg
              fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
        by_cases hchoice : v 0 4 + v 0 8 + v 0 7 ≤ v 0 6 + v 0 1 + v 0 3
        · apply hNo
          refine ⟨(![{6,1,3},{2,5},{4,8,7},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
          first
          | indirectC_literal_heads v using hn
          | intro i j g hg
            fin_cases i <;> fin_cases j <;> fin_cases g <;>
              norm_num [value] at hg <;> norm_num [value] <;> linarith
        · have hchoice' : v 0 6 + v 0 1 + v 0 3 < v 0 4 + v 0 8 + v 0 7 := lt_of_not_ge hchoice
          apply hNo
          refine ⟨(![{4,8,7},{2,5},{6,1,3},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
          first
          | indirectC_literal_heads v using hn
          | intro i j g hg
            fin_cases i <;> fin_cases j <;> fin_cases g <;>
              norm_num [value] at hg <;> norm_num [value] <;> linarith

#print axioms b_width_omit_q_paid_bank_complete

/-- The last B omission-p paid bank a+p, including stable cash and all
actual C-width choices. This is Chapter 10's completed low-cash exit. -/
theorem b_width_omit_p_paid_bank_complete
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (pr : StrongPrices v)
    (hPplusS : v 1 4 + v 1 5 + v 1 3 ≤ v 1 6 + v 1 2)
    (hpaid : v 1 6 + v 1 2 < v 1 5 + v 1 7 + v 1 3)
    (hL : v 1 5 + v 1 7 + v 1 3 < v 1 6 + v 1 4) : HasCompleteEFX v := by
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
  have a_Q := pr.a_Q
  have b_T := pr.b_T
  have bpr : v 1 2 < v 1 4 := by first | indirectC_row_balance v | linarith
  have bK573 : v 1 5 + v 1 7 + v 1 3 ≤ v 1 6 + v 1 4 := by first | indirectC_row_balance v | linarith
  have bK273 : v 1 2 + v 1 7 + v 1 3 ≤ v 1 6 + v 1 4 := by first | indirectC_row_balance v | linarith
  have bK253 : v 1 2 + v 1 5 + v 1 3 ≤ v 1 6 + v 1 4 := by first | indirectC_row_balance v | linarith
  have bK257 : v 1 2 + v 1 5 + v 1 7 ≤ v 1 6 + v 1 4 := by first | indirectC_row_balance v | linarith
  have cK25 : v 2 2 + v 2 5 ≤ v 2 1 + v 2 8 := by first | indirectC_row_balance v | linarith
  have cK27 : v 2 2 + v 2 7 ≤ v 2 1 + v 2 8 := by first | indirectC_row_balance v | linarith
  have cK23 : v 2 2 + v 2 3 ≤ v 2 1 + v 2 8 := by first | indirectC_row_balance v | linarith
  have cK57 : v 2 5 + v 2 7 ≤ v 2 1 + v 2 8 := by first | indirectC_row_balance v | linarith
  have cK53 : v 2 5 + v 2 3 ≤ v 2 1 + v 2 8 := by first | indirectC_row_balance v | linarith
  have cK73 : v 2 7 + v 2 3 ≤ v 2 1 + v 2 8 := by first | indirectC_row_balance v | linarith
  have kp0_25 : v 0 2 + v 0 5 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{2,5},{6,4},{1,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
  have kp0_27 : v 0 2 + v 0 7 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{2,7},{6,4},{1,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
  have kp0_23 : v 0 2 + v 0 3 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{2,3},{6,4},{1,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
  have kp0_57 : v 0 5 + v 0 7 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{5,7},{6,4},{1,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
  have kp0_53 : v 0 5 + v 0 3 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{5,3},{6,4},{1,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
  have kp0_73 : v 0 7 + v 0 3 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{7,3},{6,4},{1,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
  have kp3_25 : v 3 2 + v 3 5 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{6,4},{1,8},{2,5}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
  have kp3_27 : v 3 2 + v 3 7 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{6,4},{1,8},{2,7}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
  have kp3_23 : v 3 2 + v 3 3 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{6,4},{1,8},{2,3}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
  have kp3_57 : v 3 5 + v 3 7 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{6,4},{1,8},{5,7}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
  have kp3_53 : v 3 5 + v 3 3 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{6,4},{1,8},{5,3}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
  have kp3_73 : v 3 7 + v 3 3 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{6,4},{1,8},{7,3}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
  have kw0_573 : v 0 5 + v 0 7 + v 0 3 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{5,7,3},{6,4},{1,8},{0}] : Agent → Finset Good))
      (r := 3) (t := 0) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    · first
      | indirectC_triple_heads v
      | intro i hi g hg
        fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
  have kw0_273 : v 0 2 + v 0 7 + v 0 3 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{2,7,3},{6,4},{1,8},{0}] : Agent → Finset Good))
      (r := 3) (t := 0) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    · first
      | indirectC_triple_heads v
      | intro i hi g hg
        fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
  have kw0_253 : v 0 2 + v 0 5 + v 0 3 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{2,5,3},{6,4},{1,8},{0}] : Agent → Finset Good))
      (r := 3) (t := 0) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    · first
      | indirectC_triple_heads v
      | intro i hi g hg
        fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
  have kw0_257 : v 0 2 + v 0 5 + v 0 7 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{2,5,7},{6,4},{1,8},{0}] : Agent → Finset Good))
      (r := 3) (t := 0) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    · first
      | indirectC_triple_heads v
      | intro i hi g hg
        fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
  have kw3_573 : v 3 5 + v 3 7 + v 3 3 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{6,4},{1,8},{5,7,3}] : Agent → Finset Good))
      (r := 0) (t := 3) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    · first
      | indirectC_triple_heads v
      | intro i hi g hg
        fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
  have kw3_273 : v 3 2 + v 3 7 + v 3 3 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{6,4},{1,8},{2,7,3}] : Agent → Finset Good))
      (r := 0) (t := 3) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    · first
      | indirectC_triple_heads v
      | intro i hi g hg
        fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
  have kw3_253 : v 3 2 + v 3 5 + v 3 3 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{6,4},{1,8},{2,5,3}] : Agent → Finset Good))
      (r := 0) (t := 3) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    · first
      | indirectC_triple_heads v
      | intro i hi g hg
        fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
  have kw3_257 : v 3 2 + v 3 5 + v 3 7 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{6,4},{1,8},{2,5,7}] : Agent → Finset Good))
      (r := 0) (t := 3) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    · first
      | indirectC_triple_heads v
      | intro i hi g hg
        fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
  by_cases hstable : HeadBound v 2 ({2,5,7,3} : Finset Good) (v 2 1 + v 2 8)
  · have cw2 := hstable 2 (by decide)
    have cw5 := hstable 5 (by decide)
    have cw7 := hstable 7 (by decide)
    have cw3 := hstable 3 (by decide)
    norm_num [value] at cw2 cw5 cw7 cw3
    by_cases hKa : v 0 6 ≤ v 0 2 + v 0 5 + v 0 7 + v 0 3
    · by_cases hKp : v 0 4 ≤ v 0 2 + v 0 5 + v 0 7 + v 0 3
      · apply hNo
        refine ⟨(![{2,5,7,3},{6,4},{1,8},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
        first
        | indirectC_literal_heads v using hn
        | intro i j g hg
          fin_cases i <;> fin_cases j <;> fin_cases g <;>
            norm_num [value] at hg <;> norm_num [value] <;> linarith
      · have hKp' : v 0 2 + v 0 5 + v 0 7 + v 0 3 < v 0 4 := lt_of_not_ge hKp
        apply hNo
        refine ⟨(![{6,4},{2,5,7,3},{1,8},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
        first
        | indirectC_literal_heads v using hn
        | intro i j g hg
          fin_cases i <;> fin_cases j <;> fin_cases g <;>
            norm_num [value] at hg <;> norm_num [value] <;> linarith
    · have hKa' : v 0 2 + v 0 5 + v 0 7 + v 0 3 < v 0 6 := lt_of_not_ge hKa
      apply hNo
      refine ⟨(![{6,4},{2,5,7,3},{1,8},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
      first
      | indirectC_literal_heads v using hn
      | intro i j g hg
        fin_cases i <;> fin_cases j <;> fin_cases g <;>
          norm_num [value] at hg <;> norm_num [value] <;> linarith
  · obtain ⟨t, ht, htmin, hpaidC⟩ := greatest_deletion_of_fee hstable
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · have mt2 := htmin 2 (by decide)
      have mt5 := htmin 5 (by decide)
      have mt7 := htmin 7 (by decide)
      have mt3 := htmin 3 (by decide)
      norm_num [value] at hpaidC
      have dy3_18 : v 3 1 + v 3 8 ≤ v 3 0 := by
        by_contra! hbad
        apply hNo
        apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{6,4},{5,7,3},{1,8}] : Agent → Finset Good))
          (r := 0) (t := 2) hn he hf
          (by decide) (by decide) (by decide) (by decide)
        · intro i
          fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
        · first
          | indirectC_triple_heads v
          | intro i hi g hg
            fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
      have dy3_12 : v 3 1 + v 3 2 ≤ v 3 0 := by
        by_contra! hbad
        apply hNo
        apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{6,4},{5,7,3},{1,2}] : Agent → Finset Good))
          (r := 0) (t := 2) hn he hf
          (by decide) (by decide) (by decide) (by decide)
        · intro i
          fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
        · first
          | indirectC_triple_heads v
          | intro i hi g hg
            fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
      have dy3_82 : v 3 8 + v 3 2 ≤ v 3 0 := by
        by_contra! hbad
        apply hNo
        apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{6,4},{5,7,3},{8,2}] : Agent → Finset Good))
          (r := 0) (t := 2) hn he hf
          (by decide) (by decide) (by decide) (by decide)
        · intro i
          fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
        · first
          | indirectC_triple_heads v
          | intro i hi g hg
            fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
      by_cases hchoice : v 0 5 + v 0 7 + v 0 3 ≤ v 0 1 + v 0 8 + v 0 2
      · apply hNo
        refine ⟨(![{1,8,2},{6,4},{5,7,3},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
        first
        | indirectC_literal_heads v using hn
        | intro i j g hg
          fin_cases i <;> fin_cases j <;> fin_cases g <;>
            norm_num [value] at hg <;> norm_num [value] <;> linarith
      · have hchoice' : v 0 1 + v 0 8 + v 0 2 < v 0 5 + v 0 7 + v 0 3 := lt_of_not_ge hchoice
        apply hNo
        refine ⟨(![{5,7,3},{6,4},{1,8,2},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
        first
        | indirectC_literal_heads v using hn
        | intro i j g hg
          fin_cases i <;> fin_cases j <;> fin_cases g <;>
            norm_num [value] at hg <;> norm_num [value] <;> linarith
    · have mt2 := htmin 2 (by decide)
      have mt5 := htmin 5 (by decide)
      have mt7 := htmin 7 (by decide)
      have mt3 := htmin 3 (by decide)
      norm_num [value] at hpaidC
      have dy3_18 : v 3 1 + v 3 8 ≤ v 3 0 := by
        by_contra! hbad
        apply hNo
        apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{6,4},{2,7,3},{1,8}] : Agent → Finset Good))
          (r := 0) (t := 2) hn he hf
          (by decide) (by decide) (by decide) (by decide)
        · intro i
          fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
        · first
          | indirectC_triple_heads v
          | intro i hi g hg
            fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
      have dy3_15 : v 3 1 + v 3 5 ≤ v 3 0 := by
        by_contra! hbad
        apply hNo
        apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{6,4},{2,7,3},{1,5}] : Agent → Finset Good))
          (r := 0) (t := 2) hn he hf
          (by decide) (by decide) (by decide) (by decide)
        · intro i
          fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
        · first
          | indirectC_triple_heads v
          | intro i hi g hg
            fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
      have dy3_85 : v 3 8 + v 3 5 ≤ v 3 0 := by
        by_contra! hbad
        apply hNo
        apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{6,4},{2,7,3},{8,5}] : Agent → Finset Good))
          (r := 0) (t := 2) hn he hf
          (by decide) (by decide) (by decide) (by decide)
        · intro i
          fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
        · first
          | indirectC_triple_heads v
          | intro i hi g hg
            fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
      by_cases hchoice : v 0 2 + v 0 7 + v 0 3 ≤ v 0 1 + v 0 8 + v 0 5
      · apply hNo
        refine ⟨(![{1,8,5},{6,4},{2,7,3},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
        first
        | indirectC_literal_heads v using hn
        | intro i j g hg
          fin_cases i <;> fin_cases j <;> fin_cases g <;>
            norm_num [value] at hg <;> norm_num [value] <;> linarith
      · have hchoice' : v 0 1 + v 0 8 + v 0 5 < v 0 2 + v 0 7 + v 0 3 := lt_of_not_ge hchoice
        apply hNo
        refine ⟨(![{2,7,3},{6,4},{1,8,5},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
        first
        | indirectC_literal_heads v using hn
        | intro i j g hg
          fin_cases i <;> fin_cases j <;> fin_cases g <;>
            norm_num [value] at hg <;> norm_num [value] <;> linarith
    · have mt2 := htmin 2 (by decide)
      have mt5 := htmin 5 (by decide)
      have mt7 := htmin 7 (by decide)
      have mt3 := htmin 3 (by decide)
      norm_num [value] at hpaidC
      have dy3_18 : v 3 1 + v 3 8 ≤ v 3 0 := by
        by_contra! hbad
        apply hNo
        apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{6,4},{2,5,3},{1,8}] : Agent → Finset Good))
          (r := 0) (t := 2) hn he hf
          (by decide) (by decide) (by decide) (by decide)
        · intro i
          fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
        · first
          | indirectC_triple_heads v
          | intro i hi g hg
            fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
      have dy3_17 : v 3 1 + v 3 7 ≤ v 3 0 := by
        by_contra! hbad
        apply hNo
        apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{6,4},{2,5,3},{1,7}] : Agent → Finset Good))
          (r := 0) (t := 2) hn he hf
          (by decide) (by decide) (by decide) (by decide)
        · intro i
          fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
        · first
          | indirectC_triple_heads v
          | intro i hi g hg
            fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
      have dy3_87 : v 3 8 + v 3 7 ≤ v 3 0 := by
        by_contra! hbad
        apply hNo
        apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{6,4},{2,5,3},{8,7}] : Agent → Finset Good))
          (r := 0) (t := 2) hn he hf
          (by decide) (by decide) (by decide) (by decide)
        · intro i
          fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
        · first
          | indirectC_triple_heads v
          | intro i hi g hg
            fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
      by_cases hchoice : v 0 2 + v 0 5 + v 0 3 ≤ v 0 1 + v 0 8 + v 0 7
      · apply hNo
        refine ⟨(![{1,8,7},{6,4},{2,5,3},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
        first
        | indirectC_literal_heads v using hn
        | intro i j g hg
          fin_cases i <;> fin_cases j <;> fin_cases g <;>
            norm_num [value] at hg <;> norm_num [value] <;> linarith
      · have hchoice' : v 0 1 + v 0 8 + v 0 7 < v 0 2 + v 0 5 + v 0 3 := lt_of_not_ge hchoice
        apply hNo
        refine ⟨(![{2,5,3},{6,4},{1,8,7},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
        first
        | indirectC_literal_heads v using hn
        | intro i j g hg
          fin_cases i <;> fin_cases j <;> fin_cases g <;>
            norm_num [value] at hg <;> norm_num [value] <;> linarith
    · have mt2 := htmin 2 (by decide)
      have mt5 := htmin 5 (by decide)
      have mt7 := htmin 7 (by decide)
      have mt3 := htmin 3 (by decide)
      norm_num [value] at hpaidC
      have dy3_18 : v 3 1 + v 3 8 ≤ v 3 0 := by
        by_contra! hbad
        apply hNo
        apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{6,4},{2,5,7},{1,8}] : Agent → Finset Good))
          (r := 0) (t := 2) hn he hf
          (by decide) (by decide) (by decide) (by decide)
        · intro i
          fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
        · first
          | indirectC_triple_heads v
          | intro i hi g hg
            fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
      have dy3_13 : v 3 1 + v 3 3 ≤ v 3 0 := by
        by_contra! hbad
        apply hNo
        apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{6,4},{2,5,7},{1,3}] : Agent → Finset Good))
          (r := 0) (t := 2) hn he hf
          (by decide) (by decide) (by decide) (by decide)
        · intro i
          fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
        · first
          | indirectC_triple_heads v
          | intro i hi g hg
            fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
      have dy3_83 : v 3 8 + v 3 3 ≤ v 3 0 := by
        by_contra! hbad
        apply hNo
        apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{6,4},{2,5,7},{8,3}] : Agent → Finset Good))
          (r := 0) (t := 2) hn he hf
          (by decide) (by decide) (by decide) (by decide)
        · intro i
          fin_cases i <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
        · first
          | indirectC_triple_heads v
          | intro i hi g hg
            fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
      by_cases hchoice : v 0 2 + v 0 5 + v 0 7 ≤ v 0 1 + v 0 8 + v 0 3
      · apply hNo
        refine ⟨(![{1,8,3},{6,4},{2,5,7},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
        first
        | indirectC_literal_heads v using hn
        | intro i j g hg
          fin_cases i <;> fin_cases j <;> fin_cases g <;>
            norm_num [value] at hg <;> norm_num [value] <;> linarith
      · have hchoice' : v 0 1 + v 0 8 + v 0 3 < v 0 2 + v 0 5 + v 0 7 := lt_of_not_ge hchoice
        apply hNo
        refine ⟨(![{2,5,7},{6,4},{1,8,3},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
        first
        | indirectC_literal_heads v using hn
        | intro i j g hg
          fin_cases i <;> fin_cases j <;> fin_cases g <;>
            norm_num [value] at hg <;> norm_num [value] <;> linarith

#print axioms b_width_omit_p_paid_bank_complete

end Pro4AllShared.IndirectC
