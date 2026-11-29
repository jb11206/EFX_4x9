import Pro4AllShared.StaticPhysicalProof
import Pro4AllShared.EightDCashGeometry

/-! Actual native-seven price tests for the direct/indirect D cash template.
The same proof permits the cashier's old bundle to be a pair or bare e. -/

set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

structure DCashRanks (v : Valuation) (X : Agent → Finset Good) : Prop where
  d_q_below_x : v 3 5 < v 3 8
  b_Q6_refund_cap : v 1 6 + v 1 2 < value v 1 (X 1)
  b_Q7_refund_cap : v 1 7 + v 1 2 < value v 1 (X 1)
  b_peak : ∀ g : Good, g ≠ 0 → v 1 g ≤ v 1 4
  d_peak : ∀ g : Good, g ≠ 0 → v 3 g ≤ v 3 1

theorem DCashContext.ranks
    {v : Valuation} {f : Agent → ℝ} {X : Agent → Finset Good} {r : Agent}
    (ctx : DCashContext v f X r) (hNo : ¬ HasCompleteEFX v) : DCashRanks v X := by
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
  norm_num [value,ctx.old_A,ctx.old_D] at t0 t1 t2 t3 p0 p1 p2 p3 floor0 floor1 floor2 floor3 hAP hBQ hBR hDU hDP hAQ ta1 ta2 ta3 tb1 tb2 tb3 hBX hCP hCv
  have hDq : v 3 5 < v 3 8 := by
    by_contra! hbad
    apply hNo
    apply ctx.monotone_seven
      (Y := (![{4,8},{6,7},{0},{1,5}] : Agent → Finset Good)) (s := 2) (F := {2,3})
      (by static_nine_inventory) (by decide) (by decide) (by decide) <;>
      norm_num [ctx.old_A,ctx.old_D,value] <;> linarith
  have qb6 : v 1 6 + v 1 2 < value v 1 (X 1) := by
    by_contra! hbad
    norm_num [value] at hbad
    apply hNo
    apply ctx.monotone_seven
      (Y := (![{4,8},{6,2},{0},{1,7}] : Agent → Finset Good)) (s := 2) (F := {3,5})
      (by static_nine_inventory) (by decide) (by decide) (by decide) <;>
      norm_num [ctx.old_A,ctx.old_D,value] <;> linarith
  have qb7 : v 1 7 + v 1 2 < value v 1 (X 1) := by
    by_contra! hbad
    norm_num [value] at hbad
    apply hNo
    apply ctx.monotone_seven
      (Y := (![{4,8},{7,2},{0},{1,6}] : Agent → Finset Good)) (s := 2) (F := {3,5})
      (by static_nine_inventory) (by decide) (by decide) (by decide) <;>
      norm_num [ctx.old_A,ctx.old_D,value] <;> linarith
  refine ⟨hDq,qb6,qb7,?_,?_⟩ <;> norm_num [value] at qb6 qb7
  · intro g hg
    fin_cases g <;> norm_num at hg <;> norm_num <;> linarith
  · intro g hg
    fin_cases g <;> norm_num at hg <;> norm_num <;> linarith

theorem DCashContext.b_floor_eq_peak
    {v : Valuation} {f : Agent → ℝ} {X : Agent → Finset Good} {r : Agent}
    (ctx : DCashContext v f X r) (rk : DCashRanks v X) : f 1 = v 1 4 := by
  apply le_antisymm
  · obtain ⟨g,hg,hgf⟩ := (ctx.local_floor 1).1
    rw [← hgf]
    exact rk.b_peak g hg
  · exact (ctx.local_floor 1).2 4 (by decide)

theorem DCashContext.d_floor_eq_peak
    {v : Valuation} {f : Agent → ℝ} {X : Agent → Finset Good} {r : Agent}
    (ctx : DCashContext v f X r) (rk : DCashRanks v X) : f 3 = v 3 1 := by
  apply le_antisymm
  · obtain ⟨g,hg,hgf⟩ := (ctx.local_floor 3).1
    rw [← hgf]
    exact rk.d_peak g hg
  · exact (ctx.local_floor 3).2 1 (by decide)

end Pro4AllShared

