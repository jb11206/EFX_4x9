import Pro4AllShared.StaticPhysicalProof
import Pro4AllShared.EightDCashComplete
import Pro4AllShared.EightEntrancePortals

/-!
# Direct and indirect unsafe-D entrance into the numerical cash template

The cashier and verifier are physical roles after the graph step. The
cashier may previously own P or bare e. Choosing its dearer T refund as
label 2 is only a naming convention; ties use the existing physical order.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

structure DEntrancePrices (v : Valuation) (X : Agent → Finset Good) : Prop where
  triple_source : ∀ i, value v i {1,2,3} ≤ value v i (X i)
  pair_source : ∀ i, value v i {4,5} ≤ value v i (X i)
  a_pair_debt : value v 0 {1,2,3} < v 0 4 + v 0 8
  b_Q_gain : value v 1 (X 1) < value v 1 {6,7}
  d_unsafe : value v 3 {6,7} < v 3 1 + v 3 8
  a_mixed_paid : ∀ g ∈ ({1,2,3} : Finset Good),
    v 0 g + v 0 8 ≤ value v 0 {1,2,3}
  d_pair_paid : v 3 4 + v 3 8 ≤ value v 3 {6,7}
  c_pair_paid : v 2 4 + v 2 8 ≤ v 2 0
  b_pair_free_paid : v 1 4 + v 1 8 ≤ value v 1 (X 1)
  d_refunds : v 3 8 ≤ v 3 6 ∧ v 3 8 ≤ v 3 7
  a_Q_cap : value v 0 {6,7} ≤ value v 0 {1,2,3}

structure DEntranceContext (v : Valuation) (f : Agent → ℝ)
    (X : Agent → Finset Good) (r : Agent) : Prop where
  nonnegative : Nonnegative v
  common : ∀ i, Favorite v i (0 : Good)
  local_floor : IsLocalFloor v 0 f
  maximum : EightMaximum v 0 f X r 0 8
  old_A : X 0 = {1,2,3}
  old_D : X 3 = {6,7}
  verifier_cap : value v 2 (X 2) ≤ v 2 0
  prices : DEntrancePrices v X



/-- This concludes every D-unsafe zero-debtor entrance with the refunds
named in cashier order. No cash fee or missing scalar case is a parameter. -/
theorem DEntranceContext.complete_ordered
    {v : Valuation} {f : Agent → ℝ} {X : Agent → Finset Good} {r : Agent}
    (ctx : DEntranceContext v f X r) (horder : v 1 3 ≤ v 1 2) : HasCompleteEFX v := by
  classical
  by_contra hNo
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
  have hDU := pr.d_unsafe
  have hDP := pr.d_pair_paid
  have hCP := pr.c_pair_paid
  have hBX := pr.b_pair_free_paid
  have hDm6 := pr.d_refunds.1
  have hDm7 := pr.d_refunds.2
  have hBS := horder
  have hAQ := pr.a_Q_cap
  have hCv := ctx.verifier_cap
  have ta1 := pr.a_mixed_paid 1 (by decide)
  have ta2 := pr.a_mixed_paid 2 (by decide)
  have ta3 := pr.a_mixed_paid 3 (by decide)
  norm_num [value,ctx.old_A,ctx.old_D] at t0 t1 t2 t3 p0 p1 p2 p3 floor0 floor1 floor2 floor3 hAP hBQ hDU hDP hAQ ta1 ta2 ta3 hCP hBX hCv
  have a_refund2 : v 0 2 < v 0 8 := by
    by_contra! hbad
    apply hNo
    apply ctx.maximum.seven_progress_portal
      (Y := (![{4,2},{6,7},{0},{1,8}] : Agent → Finset Good)) (s := 2) (F := {3,5})
      hn he hf (by static_nine_inventory) (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [ctx.old_A,ctx.old_D,value] <;>
      first | (left; linarith) | (right; linarith)
  have c_refund2 : v 2 4 + v 2 2 ≤ v 2 0 := by
    by_contra! hbad
    apply hNo
    apply ctx.maximum.seven_progress_portal
      (Y := (![{0},{6,7},{4,2},{1,8}] : Agent → Finset Good)) (s := 0) (F := {3,5})
      hn he hf (by static_nine_inventory) (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [ctx.old_A,ctx.old_D,value] <;>
      first | (left; linarith) | (right; linarith)
  have a_refund3 : v 0 3 < v 0 8 := by
    by_contra! hbad
    apply hNo
    apply ctx.maximum.seven_progress_portal
      (Y := (![{4,3},{6,7},{0},{1,8}] : Agent → Finset Good)) (s := 2) (F := {2,5})
      hn he hf (by static_nine_inventory) (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [ctx.old_A,ctx.old_D,value] <;>
      first | (left; linarith) | (right; linarith)
  have c_refund3 : v 2 4 + v 2 3 ≤ v 2 0 := by
    by_contra! hbad
    apply hNo
    apply ctx.maximum.seven_progress_portal
      (Y := (![{0},{6,7},{4,3},{1,8}] : Agent → Finset Good)) (s := 0) (F := {2,5})
      hn he hf (by static_nine_inventory) (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [ctx.old_A,ctx.old_D,value] <;>
      first | (left; linarith) | (right; linarith)
  by_cases hfee : v 1 6 + v 1 7 < v 1 4 + v 1 2
  · have qb6 : v 1 6 + v 1 2 ≤ value v 1 (X 1) := by
      by_contra! hbad
      norm_num [value] at hbad
      apply hNo
      apply ctx.maximum.seven_progress_portal
        (Y := (![{4,8},{6,2},{0},{1,7}] : Agent → Finset Good))
        (s := 2) (F := {3,5})
        hn he hf (by static_nine_inventory) (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [ctx.old_A,ctx.old_D,value] <;>
        first | (left; linarith) | (right; linarith)
    have qb7 : v 1 7 + v 1 2 ≤ value v 1 (X 1) := by
      by_contra! hbad
      norm_num [value] at hbad
      apply hNo
      apply ctx.maximum.seven_progress_portal
        (Y := (![{4,8},{7,2},{0},{1,6}] : Agent → Finset Good))
        (s := 2) (F := {3,5})
        hn he hf (by static_nine_inventory) (by decide) (by decide) (by decide)
      intro i
      fin_cases i <;> norm_num [ctx.old_A,ctx.old_D,value] <;>
        first | (left; linarith) | (right; linarith)
    norm_num [value] at qb6 qb7
    have bMixed : ∀ g ∈ ({1,2,3} : Finset Good),
        v 1 g + v 1 8 ≤ value v 1 (X 1) := by
      intro g hg
      fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
    have cash : DCashContext v f X r := {
      nonnegative := hn
      common := he
      local_floor := hf
      maximum := ctx.maximum
      old_A := ctx.old_A
      old_D := ctx.old_D
      verifier_cap := ctx.verifier_cap
      prices := {
        triple_source := pr.triple_source
        pair_source := pr.pair_source
        a_pair_debt := pr.a_pair_debt
        b_Q_gain := pr.b_Q_gain
        b_cash_debt := by simpa [value] using hfee
        d_unsafe := pr.d_unsafe
        a_mixed_paid := pr.a_mixed_paid
        b_mixed_paid := bMixed
        d_pair_paid := pr.d_pair_paid
        c_pair_paid := pr.c_pair_paid
        b_pair_free_paid := pr.b_pair_free_paid
        d_refunds := pr.d_refunds
        b_refund_order := horder
        a_refunds := ⟨a_refund2,a_refund3⟩
        a_Q_cap := pr.a_Q_cap } }
    exact hNo cash.complete
  · have hBcap : v 1 4 + v 1 2 ≤ v 1 6 + v 1 7 := le_of_not_gt hfee
    apply hNo
    apply ctx.maximum.eight_progress_portal
      (Y := (![{4,2,3},{6,7},{0},{1,8}] : Agent → Finset Good))
      (s := 2) (u := 0) (y := 5)
      hn he hf (by static_nine_inventory) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [ctx.old_A,ctx.old_D,value] <;>
        first | (left; linarith) | (right; linarith)
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith

end Pro4AllShared

