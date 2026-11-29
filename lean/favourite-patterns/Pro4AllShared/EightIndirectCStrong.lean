import Pro4AllShared.IndirectCStaticBounds
import Pro4AllShared.EightSafeGeometry
import Pro4AllShared.EightIndirectCPaidBanks
import Pro4AllShared.EightIndirectCWidths

set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Pro4AllShared.IndirectC
open EFXFourThird EFXThirdMethod.Foundation

/-- The exact named theorem supplied by the exhaustive C-width route. -/
private def StrongWidthFinish : Prop :=
  ∀ {v : Valuation} {f : Agent → ℝ},
    Nonnegative v → (∀ i, Favorite v i (0 : Good)) → IsLocalFloor v 0 f →
    StrongPrices v → HeadBound v 1 F (v 1 6 + v 1 2) → HasCompleteEFX v

/-- Complete original-price closure of the strong B-only append-fee normal
form. This excludes every actual B F3 fee before applying the exhaustive
C-width route. The only argument is that route’s exact named theorem. -/
private theorem strong_complete_core
    (finishWidth : StrongWidthFinish)
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (pr : StrongPrices v) : HasCompleteEFX v := by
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

  have hb7 : v 1 4 + v 1 5 + v 1 3 ≤ v 1 6 + v 1 2 := by
    by_contra! hpaid
    exact hNo (b_width_omit_b_complete hn he hf pr hpaid)
  have hb3 : v 1 4 + v 1 5 + v 1 7 ≤ v 1 6 + v 1 2 := by
    by_contra! hpaid
    by_cases hC : v 2 6 + v 2 2 ≤ v 2 1 + v 2 8
    · apply hNo
      apply b_width_safe_chooser hn he hf pr 3 (Or.inr (Or.inr rfl))
        (by norm_num [F, value]; linarith)
      · intro g hg
        fin_cases g <;> norm_num [F, value] at hg <;> norm_num [F, value] <;> (first | indirectC_row_balance v | linarith)
      · intro g hg
        fin_cases g <;> norm_num [value] at hg <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
    · exact hNo (b_width_omit_s_C_fee_complete hn he hf pr hpaid
        (lt_of_not_ge hC))
  have hb5 : v 1 4 + v 1 7 + v 1 3 ≤ v 1 6 + v 1 2 := by
    by_contra! hpaid
    by_cases hC : v 2 6 + v 2 2 ≤ v 2 1 + v 2 8
    · by_cases hB : v 1 2 + v 1 5 ≤ v 1 4 + v 1 7 + v 1 3
      · apply hNo
        apply b_width_safe_chooser hn he hf pr 5 (Or.inr (Or.inl rfl))
          (by norm_num [F, value]; linarith)
        · intro g hg
          fin_cases g <;> norm_num [F, value] at hg <;> norm_num [F, value] <;> (first | indirectC_row_balance v | linarith)
        · intro g hg
          fin_cases g <;> norm_num [value] at hg <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
      · exact hNo (b_width_omit_q_paid_bank_complete hn he hf pr hb7 hpaid
          (lt_of_not_ge hB))
    · exact hNo (b_width_omit_q_C_fee_complete hn he hf pr hpaid
        (lt_of_not_ge hC))
  have hb4 : v 1 5 + v 1 7 + v 1 3 ≤ v 1 6 + v 1 2 := by
    by_contra! hpaid
    by_cases hC : HeadBound v 2 ({6,2,4} : Finset Good) (v 2 1 + v 2 8)
    · by_cases hB : v 1 6 + v 1 4 ≤ v 1 5 + v 1 7 + v 1 3
      · apply hNo
        apply b_width_safe_chooser hn he hf pr 4 (Or.inl rfl)
          (by norm_num [F, value]; linarith) ?_ hC
        intro g hg
        fin_cases g <;> norm_num [F, value] at hg <;> norm_num [F, value] <;> (first | indirectC_row_balance v | linarith)
      · exact hNo (b_width_omit_p_paid_bank_complete hn he hf pr hb7 hpaid
          (lt_of_not_ge hB))
    · obtain ⟨g, hg, hfee⟩ := NonsourceCross.exists_head_gt_of_not hC
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl
      · norm_num [value] at hfee
        linarith
      · norm_num [value] at hfee
        apply hNo
        refine ⟨(![{4,2,8},{5,7,3},{6,1},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
        first
        | indirectC_literal_heads v using hn
        | intro i j g hg
          fin_cases i <;> fin_cases j <;> fin_cases g <;>
            norm_num [value] at hg <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)
      · norm_num [value] at hfee
        apply hNo
        refine ⟨(![{4,2,8},{5,7,3},{6,1},{0}] : Agent → Finset Good), by indirectC_static_complete, ?_⟩
        first
        | indirectC_literal_heads v using hn
        | intro i j g hg
          fin_cases i <;> fin_cases j <;> fin_cases g <;>
            norm_num [value] at hg <;> norm_num [value] <;> (first | indirectC_row_balance v | linarith)

  have hbwidth : HeadBound v 1 F (v 1 6 + v 1 2) := by
    intro g hg
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> norm_num [F, value] <;> (first | indirectC_row_balance v | linarith)
  exact hNo (finishWidth hn he hf pr hbwidth)

/-- Complete the strong-price configuration using proved actual-head C widths. -/
theorem strong_complete
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (pr : StrongPrices v) : HasCompleteEFX v :=
  strong_complete_core strong_complete_of_B_width hn he hf pr

#print axioms strong_complete

end Pro4AllShared.IndirectC
