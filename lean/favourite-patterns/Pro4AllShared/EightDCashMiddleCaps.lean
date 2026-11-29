import Pro4AllShared.EightDCashEarlyCaps

/-! Exact physical D-cash comparison block, factored out to bound Lean
replay memory. The price proof and every candidate packet are unchanged. -/
set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

structure DCashMiddleCaps (v : Valuation) : Prop where
  a6_2 : v 0 6 + v 0 2 ≤ v 0 4 + v 0 8
  a6_8 : v 0 6 + v 0 8 ≤ v 0 4 + v 0 8
  a7_2 : v 0 7 + v 0 2 ≤ v 0 4 + v 0 8
  a7_8 : v 0 7 + v 0 8 ≤ v 0 4 + v 0 8
  cmq : v 2 1 + v 2 5 ≤ v 2 0
  dE12 : v 3 1 + v 3 2 ≤ v 3 0
  dE13 : v 3 1 + v 3 3 ≤ v 3 0
  dE15 : v 3 1 + v 3 5 ≤ v 3 0
  dE23 : v 3 2 + v 3 3 ≤ v 3 0
  dE25 : v 3 2 + v 3 5 ≤ v 3 0
  dE35 : v 3 3 + v 3 5 ≤ v 3 0

theorem DCashContext.cashMiddleCaps
    {v : Valuation} {f : Agent → ℝ} {X : Agent → Finset Good} {r : Agent}
    (ctx : DCashContext v f X r) (hNo : ¬ HasCompleteEFX v) : DCashMiddleCaps v := by
  classical
  have hn := ctx.nonnegative
  have he := ctx.common
  have hf := ctx.local_floor
  have pr := ctx.prices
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
  have t0 := pr.triple_source 0
  have p0 := pr.pair_source 0
  have floor0 := ctx.maximum.state.floor 0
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
  have t1 := pr.triple_source 1
  have p1 := pr.pair_source 1
  have floor1 := ctx.maximum.state.floor 1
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
  have t2 := pr.triple_source 2
  have p2 := pr.pair_source 2
  have floor2 := ctx.maximum.state.floor 2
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
  have t3 := pr.triple_source 3
  have p3 := pr.pair_source 3
  have floor3 := ctx.maximum.state.floor 3
  have hAP := pr.a_pair_debt
  have hBQ := pr.b_Q_gain
  have hBR := pr.b_cash_debt
  have hDU := pr.d_unsafe
  have hDP := pr.d_pair_paid
  have hCP := pr.c_pair_paid
  have hBX := pr.b_pair_free_paid
  have hDm6 := pr.d_refunds.1
  have hDm7 := pr.d_refunds.2
  have hBS := pr.b_refund_order
  have hAr := pr.a_refunds.1
  have hAs := pr.a_refunds.2
  have hAQ := pr.a_Q_cap
  have hCv := ctx.verifier_cap
  have ta1 := pr.a_mixed_paid 1 (by decide)
  have ta2 := pr.a_mixed_paid 2 (by decide)
  have ta3 := pr.a_mixed_paid 3 (by decide)
  have tb1 := pr.b_mixed_paid 1 (by decide)
  have tb2 := pr.b_mixed_paid 2 (by decide)
  have tb3 := pr.b_mixed_paid 3 (by decide)
  norm_num [value,ctx.old_A,ctx.old_D] at t0 t1 t2 t3 p0 p1 p2 p3 floor0 floor1 floor2 floor3 hAP hBQ hBR hDU hDP hAQ ta1 ta2 ta3 tb1 tb2 tb3 hCP hBX hCv
  have rk := ctx.ranks hNo
  have hDq := rk.d_q_below_x
  have qb6 := rk.b_Q6_refund_cap
  have qb7 := rk.b_Q7_refund_cap
  norm_num [value] at qb6 qb7
  have bf := ctx.b_floor_eq_peak rk
  have df := ctx.d_floor_eq_peak rk
  have bp1 := rk.b_peak 1 (by decide)
  have dp1 := rk.d_peak 1 (by decide)
  have af1 := (hf 0).2 1 (by decide)
  have bp2 := rk.b_peak 2 (by decide)
  have dp2 := rk.d_peak 2 (by decide)
  have af2 := (hf 0).2 2 (by decide)
  have bp3 := rk.b_peak 3 (by decide)
  have dp3 := rk.d_peak 3 (by decide)
  have af3 := (hf 0).2 3 (by decide)
  have bp4 := rk.b_peak 4 (by decide)
  have dp4 := rk.d_peak 4 (by decide)
  have af4 := (hf 0).2 4 (by decide)
  have bp5 := rk.b_peak 5 (by decide)
  have dp5 := rk.d_peak 5 (by decide)
  have af5 := (hf 0).2 5 (by decide)
  have bp6 := rk.b_peak 6 (by decide)
  have dp6 := rk.d_peak 6 (by decide)
  have af6 := (hf 0).2 6 (by decide)
  have bp7 := rk.b_peak 7 (by decide)
  have dp7 := rk.d_peak 7 (by decide)
  have af7 := (hf 0).2 7 (by decide)
  have bp8 := rk.b_peak 8 (by decide)
  have dp8 := rk.d_peak 8 (by decide)
  have af8 := (hf 0).2 8 (by decide)
  have dpeak_paid : v 3 1 ≤ v 3 6 + v 3 7 := by rw [← df]; exact floor3
  have bpeak_paid : v 1 4 ≤ value v 1 (X 1) := by rw [← bf]; exact floor1
  norm_num [value] at bpeak_paid
  have capsEarly := ctx.cashEarlyCaps hNo
  have cQ := capsEarly.cQ
  have cps := capsEarly.cps
  have cxs := capsEarly.cxs
  have crq := capsEarly.crq
  have csq := capsEarly.csq
  have c6r := capsEarly.c6r
  have c6x := capsEarly.c6x
  have a6x_e := capsEarly.a6x_e
  have c7r := capsEarly.c7r
  have c7x := capsEarly.c7x
  have a7x_e := capsEarly.a7x_e
  have aQ_e := capsEarly.aQ_e
  have a6_2 : v 0 6 + v 0 2 ≤ v 0 4 + v 0 8 := by
    by_contra! hbad
    apply hNo
    apply ctx.monotone_seven
      (Y := (![{6,2},{4,7},{0},{1,8}] : Agent → Finset Good)) (s := 2) (F := {3,5})
      (by static_nine_inventory) (by decide) (by decide) (by decide) <;>
      norm_num [ctx.old_A,ctx.old_D,value] <;> linarith
  have a6_8 : v 0 6 + v 0 8 ≤ v 0 4 + v 0 8 := by
    by_contra! hbad
    apply hNo
    apply ctx.monotone_seven
      (Y := (![{6,8},{4,2},{0},{1,7}] : Agent → Finset Good)) (s := 2) (F := {3,5})
      (by static_nine_inventory) (by decide) (by decide) (by decide) <;>
      norm_num [ctx.old_A,ctx.old_D,value] <;> linarith
  have a7_2 : v 0 7 + v 0 2 ≤ v 0 4 + v 0 8 := by
    by_contra! hbad
    apply hNo
    apply ctx.monotone_seven
      (Y := (![{7,2},{4,6},{0},{1,8}] : Agent → Finset Good)) (s := 2) (F := {3,5})
      (by static_nine_inventory) (by decide) (by decide) (by decide) <;>
      norm_num [ctx.old_A,ctx.old_D,value] <;> linarith
  have a7_8 : v 0 7 + v 0 8 ≤ v 0 4 + v 0 8 := by
    by_contra! hbad
    apply hNo
    apply ctx.monotone_seven
      (Y := (![{7,8},{4,2},{0},{1,6}] : Agent → Finset Good)) (s := 2) (F := {3,5})
      (by static_nine_inventory) (by decide) (by decide) (by decide) <;>
      norm_num [ctx.old_A,ctx.old_D,value] <;> linarith
  have cmq : v 2 1 + v 2 5 ≤ v 2 0 := by
    by_contra! hbad
    apply hNo
    apply ctx.native_eight
      (Y := (![{0},{4,2},{1,5},{6,7,8}] : Agent → Finset Good))
      (s := 0) (u := 3) (y := 3)
      (by static_nine_inventory) (by decide) (by decide) (by decide)
    · norm_num [value] <;> linarith
    · norm_num [value] <;> linarith
    · norm_num [value] <;> linarith
    · norm_num [ctx.old_D,value]; linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have dE12 : v 3 1 + v 3 2 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply ctx.strict_or_funded_seven
      (Y := (![{4,8},{6,7},{0},{1,2}] : Agent → Finset Good)) (s := 2) (F := ({3,5} : Finset Good))
      (by static_nine_inventory) (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [ctx.old_A,ctx.old_D,value] <;>
      first | (left; linarith) | (right; linarith)
  have dE13 : v 3 1 + v 3 3 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply ctx.strict_or_funded_seven
      (Y := (![{4,8},{6,7},{0},{1,3}] : Agent → Finset Good)) (s := 2) (F := ({2,5} : Finset Good))
      (by static_nine_inventory) (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [ctx.old_A,ctx.old_D,value] <;>
      first | (left; linarith) | (right; linarith)
  have dE15 : v 3 1 + v 3 5 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply ctx.strict_or_funded_seven
      (Y := (![{4,8},{6,7},{0},{1,5}] : Agent → Finset Good)) (s := 2) (F := ({2,3} : Finset Good))
      (by static_nine_inventory) (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [ctx.old_A,ctx.old_D,value] <;>
      first | (left; linarith) | (right; linarith)
  have dE23 : v 3 2 + v 3 3 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply ctx.strict_or_funded_seven
      (Y := (![{4,8},{6,7},{0},{2,3}] : Agent → Finset Good)) (s := 2) (F := ({1,5} : Finset Good))
      (by static_nine_inventory) (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [ctx.old_A,ctx.old_D,value] <;>
      first | (left; linarith) | (right; linarith)
  have dE25 : v 3 2 + v 3 5 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply ctx.strict_or_funded_seven
      (Y := (![{4,8},{6,7},{0},{2,5}] : Agent → Finset Good)) (s := 2) (F := ({1,3} : Finset Good))
      (by static_nine_inventory) (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [ctx.old_A,ctx.old_D,value] <;>
      first | (left; linarith) | (right; linarith)
  have dE35 : v 3 3 + v 3 5 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply ctx.strict_or_funded_seven
      (Y := (![{4,8},{6,7},{0},{3,5}] : Agent → Finset Good)) (s := 2) (F := ({1,2} : Finset Good))
      (by static_nine_inventory) (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [ctx.old_A,ctx.old_D,value] <;>
      first | (left; linarith) | (right; linarith)
  exact ⟨a6_2, a6_8, a7_2, a7_8, cmq, dE12, dE13, dE15, dE23, dE25, dE35⟩

end Pro4AllShared
