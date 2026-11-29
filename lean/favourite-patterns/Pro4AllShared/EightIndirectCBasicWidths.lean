import Pro4AllShared.EightSafeGeometry
import Pro4AllShared.EightIndirectCBase

set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Pro4AllShared.IndirectC
open EFXFourThird EFXThirdMethod.Foundation

/-- The original P+s width, omitting b, closes before any other B width. -/
theorem b_width_omit_b_complete
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (pr : StrongPrices v)
    (hpaid : v 1 6 + v 1 2 < v 1 4 + v 1 5 + v 1 3) : HasCompleteEFX v := by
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
  have aqr0_67 : v 0 6 + v 0 7 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{6,7},{4,5,3},{1,8},{0}] : Agent → Finset Good))
      (r := 3) (t := 1) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
  have aqr0_62 : v 0 6 + v 0 2 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{6,2},{4,5,3},{1,8},{0}] : Agent → Finset Good))
      (r := 3) (t := 1) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
  have aqr0_72 : v 0 7 + v 0 2 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{7,2},{4,5,3},{1,8},{0}] : Agent → Finset Good))
      (r := 3) (t := 1) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith

  by_cases hsafe : HeadBound v 2 ({6,7,2} : Finset Good) (v 2 1 + v 2 8)
  · have c6 := hsafe 6 (by decide)
    have c7 := hsafe 7 (by decide)
    have c2 := hsafe 2 (by decide)
    norm_num [value] at c6 c7 c2
    apply hNo
    refine ⟨(![{0},{4,5,3},{1,8},{6,7,2}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
    intro i j g hg
    fin_cases i <;> fin_cases j <;> fin_cases g <;>
      norm_num [value] at hg <;> norm_num [value] <;> linarith
  · obtain ⟨g, hg, hfee⟩ := NonsourceCross.exists_head_gt_of_not hsafe
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · norm_num [value] at hfee
      have ay18 : v 0 1 + v 0 8 ≤ v 0 0 := by
        by_contra! hbad
        apply hNo
        apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{1,8},{4,5,3},{7,2},{0}] : Agent → Finset Good))
          (r := 3) (t := 1) hn he hf
          (by decide) (by decide) (by decide) (by decide)
        · intro i
          fin_cases i <;> norm_num [value] <;> linarith
        · intro i hi g hg
          fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
      have ay12 : v 0 1 + v 0 2 ≤ v 0 0 := by
        by_contra! hbad
        apply hNo
        apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{1,2},{4,5,3},{7,8},{0}] : Agent → Finset Good))
          (r := 3) (t := 1) hn he hf
          (by decide) (by decide) (by decide) (by decide)
        · intro i
          fin_cases i <;> norm_num [value] <;> linarith
        · intro i hi g hg
          fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
      have ay82 : v 0 8 + v 0 2 ≤ v 0 0 := by
        by_contra! hbad
        apply hNo
        apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{8,2},{4,5,3},{7,1},{0}] : Agent → Finset Good))
          (r := 3) (t := 1) hn he hf
          (by decide) (by decide) (by decide) (by decide)
        · intro i
          fin_cases i <;> norm_num [value] <;> linarith
        · intro i hi g hg
          fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
      apply hNo
      refine ⟨(![{0},{4,5,3},{1,8,2},{6,7}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
      intro i j g hg
      fin_cases i <;> fin_cases j <;> fin_cases g <;>
        norm_num [value] at hg <;> norm_num [value] <;> linarith
    · norm_num [value] at hfee
      have ay18 : v 0 1 + v 0 8 ≤ v 0 0 := by
        by_contra! hbad
        apply hNo
        apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{1,8},{4,5,3},{6,2},{0}] : Agent → Finset Good))
          (r := 3) (t := 1) hn he hf
          (by decide) (by decide) (by decide) (by decide)
        · intro i
          fin_cases i <;> norm_num [value] <;> linarith
        · intro i hi g hg
          fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
      have ay12 : v 0 1 + v 0 2 ≤ v 0 0 := by
        by_contra! hbad
        apply hNo
        apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{1,2},{4,5,3},{6,8},{0}] : Agent → Finset Good))
          (r := 3) (t := 1) hn he hf
          (by decide) (by decide) (by decide) (by decide)
        · intro i
          fin_cases i <;> norm_num [value] <;> linarith
        · intro i hi g hg
          fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
      have ay82 : v 0 8 + v 0 2 ≤ v 0 0 := by
        by_contra! hbad
        apply hNo
        apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{8,2},{4,5,3},{6,1},{0}] : Agent → Finset Good))
          (r := 3) (t := 1) hn he hf
          (by decide) (by decide) (by decide) (by decide)
        · intro i
          fin_cases i <;> norm_num [value] <;> linarith
        · intro i hi g hg
          fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
      apply hNo
      refine ⟨(![{0},{4,5,3},{1,8,2},{6,7}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
      intro i j g hg
      fin_cases i <;> fin_cases j <;> fin_cases g <;>
        norm_num [value] at hg <;> norm_num [value] <;> linarith
    · norm_num [value] at hfee
      linarith

/-- A's whole-packet choice closes any remaining B width when its actual
Z heads and C's actual Z heads are paid. -/
theorem b_width_safe_chooser
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (pr : StrongPrices v)
    (w : Good) (hw : w = 4 ∨ w = 5 ∨ w = 3)
    (hpaid : v 1 6 + v 1 2 < value v 1 (F.erase w))
    (hb : HeadBound v 1 ({6,2,w} : Finset Good) (value v 1 (F.erase w)))
    (hc : HeadBound v 2 ({6,2,w} : Finset Good) (v 2 1 + v 2 8)) :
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
  rcases hw with rfl | rfl | rfl
  · have bz6 := hb 6 (by decide)
    have cz6 := hc 6 (by decide)
    have bz2 := hb 2 (by decide)
    have cz2 := hc 2 (by decide)
    have bz4 := hb 4 (by decide)
    have cz4 := hc 4 (by decide)
    norm_num [F, value] at hpaid bz6 cz6 bz2 cz2 bz4 cz4
    have dz3_62 : v 3 6 + v 3 2 ≤ v 3 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{5,7,3},{1,8},{6,2}] : Agent → Finset Good))
        (r := 0) (t := 1) hn he hf
        (by decide) (by decide) (by decide) (by decide)
      · intro i
        fin_cases i <;> norm_num [value] <;> linarith
      · intro i hi g hg
        fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
    have dz3_64 : v 3 6 + v 3 4 ≤ v 3 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{5,7,3},{1,8},{6,4}] : Agent → Finset Good))
        (r := 0) (t := 1) hn he hf
        (by decide) (by decide) (by decide) (by decide)
      · intro i
        fin_cases i <;> norm_num [value] <;> linarith
      · intro i hi g hg
        fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
    have dz3_24 : v 3 2 + v 3 4 ≤ v 3 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{5,7,3},{1,8},{2,4}] : Agent → Finset Good))
        (r := 0) (t := 1) hn he hf
        (by decide) (by decide) (by decide) (by decide)
      · intro i
        fin_cases i <;> norm_num [value] <;> linarith
      · intro i hi g hg
        fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
    by_cases hchoice : v 0 5 + v 0 7 + v 0 3 ≤ v 0 6 + v 0 2 + v 0 4
    · apply hNo
      refine ⟨(![{6,2,4},{5,7,3},{1,8},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
      intro i j g hg
      fin_cases i <;> fin_cases j <;> fin_cases g <;>
        norm_num [value] at hg <;> norm_num [value] <;> linarith
    · have hchoice' : v 0 6 + v 0 2 + v 0 4 < v 0 5 + v 0 7 + v 0 3 := lt_of_not_ge hchoice
      apply hNo
      refine ⟨(![{5,7,3},{6,2,4},{1,8},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
      intro i j g hg
      fin_cases i <;> fin_cases j <;> fin_cases g <;>
        norm_num [value] at hg <;> norm_num [value] <;> linarith
  · have bz6 := hb 6 (by decide)
    have cz6 := hc 6 (by decide)
    have bz2 := hb 2 (by decide)
    have cz2 := hc 2 (by decide)
    have bz5 := hb 5 (by decide)
    have cz5 := hc 5 (by decide)
    norm_num [F, value] at hpaid bz6 cz6 bz2 cz2 bz5 cz5
    have dz3_62 : v 3 6 + v 3 2 ≤ v 3 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{4,7,3},{1,8},{6,2}] : Agent → Finset Good))
        (r := 0) (t := 1) hn he hf
        (by decide) (by decide) (by decide) (by decide)
      · intro i
        fin_cases i <;> norm_num [value] <;> linarith
      · intro i hi g hg
        fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
    have dz3_65 : v 3 6 + v 3 5 ≤ v 3 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{4,7,3},{1,8},{6,5}] : Agent → Finset Good))
        (r := 0) (t := 1) hn he hf
        (by decide) (by decide) (by decide) (by decide)
      · intro i
        fin_cases i <;> norm_num [value] <;> linarith
      · intro i hi g hg
        fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
    have dz3_25 : v 3 2 + v 3 5 ≤ v 3 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{4,7,3},{1,8},{2,5}] : Agent → Finset Good))
        (r := 0) (t := 1) hn he hf
        (by decide) (by decide) (by decide) (by decide)
      · intro i
        fin_cases i <;> norm_num [value] <;> linarith
      · intro i hi g hg
        fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
    by_cases hchoice : v 0 4 + v 0 7 + v 0 3 ≤ v 0 6 + v 0 2 + v 0 5
    · apply hNo
      refine ⟨(![{6,2,5},{4,7,3},{1,8},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
      intro i j g hg
      fin_cases i <;> fin_cases j <;> fin_cases g <;>
        norm_num [value] at hg <;> norm_num [value] <;> linarith
    · have hchoice' : v 0 6 + v 0 2 + v 0 5 < v 0 4 + v 0 7 + v 0 3 := lt_of_not_ge hchoice
      apply hNo
      refine ⟨(![{4,7,3},{6,2,5},{1,8},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
      intro i j g hg
      fin_cases i <;> fin_cases j <;> fin_cases g <;>
        norm_num [value] at hg <;> norm_num [value] <;> linarith
  · have bz6 := hb 6 (by decide)
    have cz6 := hc 6 (by decide)
    have bz2 := hb 2 (by decide)
    have cz2 := hc 2 (by decide)
    have bz3 := hb 3 (by decide)
    have cz3 := hc 3 (by decide)
    norm_num [F, value] at hpaid bz6 cz6 bz2 cz2 bz3 cz3
    have dz3_62 : v 3 6 + v 3 2 ≤ v 3 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{4,5,7},{1,8},{6,2}] : Agent → Finset Good))
        (r := 0) (t := 1) hn he hf
        (by decide) (by decide) (by decide) (by decide)
      · intro i
        fin_cases i <;> norm_num [value] <;> linarith
      · intro i hi g hg
        fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
    have dz3_63 : v 3 6 + v 3 3 ≤ v 3 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{4,5,7},{1,8},{6,3}] : Agent → Finset Good))
        (r := 0) (t := 1) hn he hf
        (by decide) (by decide) (by decide) (by decide)
      · intro i
        fin_cases i <;> norm_num [value] <;> linarith
      · intro i hi g hg
        fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
    have dz3_23 : v 3 2 + v 3 3 ≤ v 3 0 := by
      by_contra! hbad
      apply hNo
      apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{4,5,7},{1,8},{2,3}] : Agent → Finset Good))
        (r := 0) (t := 1) hn he hf
        (by decide) (by decide) (by decide) (by decide)
      · intro i
        fin_cases i <;> norm_num [value] <;> linarith
      · intro i hi g hg
        fin_cases i <;> fin_cases g <;> norm_num [value] at hi <;> norm_num [value] at hg <;> norm_num [value] <;> linarith
    by_cases hchoice : v 0 4 + v 0 5 + v 0 7 ≤ v 0 6 + v 0 2 + v 0 3
    · apply hNo
      refine ⟨(![{6,2,3},{4,5,7},{1,8},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
      intro i j g hg
      fin_cases i <;> fin_cases j <;> fin_cases g <;>
        norm_num [value] at hg <;> norm_num [value] <;> linarith
    · have hchoice' : v 0 6 + v 0 2 + v 0 3 < v 0 4 + v 0 5 + v 0 7 := lt_of_not_ge hchoice
      apply hNo
      refine ⟨(![{4,5,7},{6,2,3},{1,8},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
      intro i j g hg
      fin_cases i <;> fin_cases j <;> fin_cases g <;>
        norm_num [value] at hg <;> norm_num [value] <;> linarith

/-- The genuine C a+r invoice closes the B width omitting s. -/
theorem b_width_omit_s_C_fee_complete
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (pr : StrongPrices v)
    (hpaid : v 1 6 + v 1 2 < v 1 4 + v 1 5 + v 1 7)
    (hfee : v 2 1 + v 2 8 < v 2 6 + v 2 2) : HasCompleteEFX v := by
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
  apply hNo
  refine ⟨(![{1,8,3},{4,5,7},{6,2},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
  intro i j g hg
  fin_cases i <;> fin_cases j <;> fin_cases g <;>
    norm_num [value] at hg <;> norm_num [value] <;> linarith

/-- The genuine C a+r invoice for the B width omitting q. The last
m+q invoice uses the literal p+r+x / Q+s recut from Chapter 9. -/
theorem b_width_omit_q_C_fee_complete
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (pr : StrongPrices v)
    (hpaid : v 1 6 + v 1 2 < v 1 4 + v 1 7 + v 1 3)
    (hfee : v 2 1 + v 2 8 < v 2 6 + v 2 2) : HasCompleteEFX v := by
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
  have dmq : v 3 1 + v 3 5 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{4,2},{6,8},{1,5}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  by_cases hA : HeadBound v 0 ({4,7,3} : Finset Good) (v 0 1 + v 0 8 + v 0 5)
  · have a4 := hA 4 (by decide)
    have a7 := hA 7 (by decide)
    have a3 := hA 3 (by decide)
    norm_num [value] at a4 a7 a3
    by_cases hC : v 2 1 + v 2 5 ≤ v 2 6 + v 2 2
    · apply hNo
      refine ⟨(![{1,8,5},{4,7,3},{6,2},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
      intro i j g hg
      fin_cases i <;> fin_cases j <;> fin_cases g <;>
        norm_num [value] at hg <;> norm_num [value] <;> linarith
    · have hC' : v 2 6 + v 2 2 < v 2 1 + v 2 5 := lt_of_not_ge hC
      have ds6 : v 3 6 + v 3 3 ≤ v 3 0 := by
        by_contra! hbad
        apply hNo
        apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{4,5},{1,8},{6,3}] : Agent → Finset Good))
          (r := 0) hn he hf
          (by decide) (by decide) (by decide)
        intro i
        fin_cases i <;> norm_num [value] <;> linarith
      have ds7 : v 3 7 + v 3 3 ≤ v 3 0 := by
        by_contra! hbad
        apply hNo
        apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{6,2},{1,8},{7,3}] : Agent → Finset Good))
          (r := 0) hn he hf
          (by decide) (by decide) (by decide)
        intro i
        fin_cases i <;> norm_num [value] <;> linarith
      have abs : v 0 7 + v 0 3 ≤ v 0 0 := by
        by_contra! hbad
        apply hNo
        apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{7,3},{6,2},{1,8},{0}] : Agent → Finset Good))
          (r := 3) hn he hf
          (by decide) (by decide) (by decide)
        intro i
        fin_cases i <;> norm_num [value] <;> linarith
      apply hNo
      refine ⟨(![{4,2,8},{6,7,3},{1,5},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
      intro i j g hg
      fin_cases i <;> fin_cases j <;> fin_cases g <;>
        norm_num [value] at hg <;> norm_num [value] <;> linarith
  · obtain ⟨g, hg, hgap⟩ := NonsourceCross.exists_head_gt_of_not hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · norm_num [value] at hgap
      apply hNo
      refine ⟨(![{4,7,3},{6,2},{1,8,5},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
      intro i j g hg
      fin_cases i <;> fin_cases j <;> fin_cases g <;>
        norm_num [value] at hg <;> norm_num [value] <;> linarith
    · norm_num [value] at hgap
      apply hNo
      refine ⟨(![{4,7,3},{6,2},{1,8,5},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
      intro i j g hg
      fin_cases i <;> fin_cases j <;> fin_cases g <;>
        norm_num [value] at hg <;> norm_num [value] <;> linarith
    · norm_num [value] at hgap
      apply hNo
      refine ⟨(![{4,7,3},{6,2},{1,8,5},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
      intro i j g hg
      fin_cases i <;> fin_cases j <;> fin_cases g <;>
        norm_num [value] at hg <;> norm_num [value] <;> linarith

end Pro4AllShared.IndirectC
