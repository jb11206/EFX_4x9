import Pro4AllShared.EightUnsafeReverse

/-!
# Three sources, unsafe at the other pure-pair source

This is the terminal native seven in pinned chapter 11. The failed D-fee
is excluded by original-price pair-cone payments, and a true C-fee is
spent as the actual refund pair. No mobile-bank premise remains.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

structure OtherPairUnsafePrices (v : Valuation) : Prop where
  triple_source : ∀ i, value v i {1,2,3} ≤ value v i (reverseOld i)
  a_funded : v 0 0 ≤ value v 0 {1,2,3}
  d_funded : v 3 0 ≤ value v 3 {6,7}
  a_pair_debt : value v 0 {1,2,3} < v 0 4 + v 0 8
  c_Q_debt : v 2 0 < v 2 6 + v 2 8
  d_unsafe : value v 3 {6,7} < v 3 1 + v 3 8
  a_mixed_paid : v 0 1 + v 0 8 ≤ value v 0 {1,2,3}
  d_pair_paid : v 3 4 + v 3 8 ≤ value v 3 {6,7}
  c_pair_paid : v 2 4 + v 2 8 ≤ v 2 0
  d_refund : v 3 8 ≤ v 3 7

theorem other_pair_unsafe_complete
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (pr : OtherPairUnsafePrices v) :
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
  have n10 := hn 1 0
  have n11 := hn 1 1
  have n12 := hn 1 2
  have n13 := hn 1 3
  have n14 := hn 1 4
  have n15 := hn 1 5
  have n16 := hn 1 6
  have n17 := hn 1 7
  have n18 := hn 1 8
  have n20 := hn 2 0
  have n21 := hn 2 1
  have n22 := hn 2 2
  have n23 := hn 2 3
  have n24 := hn 2 4
  have n25 := hn 2 5
  have n26 := hn 2 6
  have n27 := hn 2 7
  have n28 := hn 2 8
  have n30 := hn 3 0
  have n31 := hn 3 1
  have n32 := hn 3 2
  have n33 := hn 3 3
  have n34 := hn 3 4
  have n35 := hn 3 5
  have n36 := hn 3 6
  have n37 := hn 3 7
  have n38 := hn 3 8
  have t0 := pr.triple_source 0
  have t1 := pr.triple_source 1
  have t2 := pr.triple_source 2
  have t3 := pr.triple_source 3
  have hAF := pr.a_funded
  have hDF := pr.d_funded
  have hAP := pr.a_pair_debt
  have hCQ := pr.c_Q_debt
  have hDU := pr.d_unsafe
  have hAM := pr.a_mixed_paid
  have hDP := pr.d_pair_paid
  have hCP := pr.c_pair_paid
  have hDr := pr.d_refund
  norm_num [reverseOld, value] at t0 t1 t2 t3 hAF hDF hAP hDU hAM hDP
  have b23 : v 1 2 + v 1 3 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{2,3},{6,8},{1,7}] : Agent → Finset Good)) (r := 0)
      hn he hf (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have b24 : v 1 2 + v 1 4 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{2,4},{6,8},{1,7}] : Agent → Finset Good)) (r := 0)
      hn he hf (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have b34 : v 1 3 + v 1 4 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{3,4},{6,8},{1,7}] : Agent → Finset Good)) (r := 0)
      hn he hf (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have c2 : v 2 4 + v 2 2 ≤ v 2 6 + v 2 8 := by
    by_contra! hbad
    have hrefund : v 2 8 < v 2 2 := by linarith
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{4,8},{0},{6,2},{1,7}] : Agent → Finset Good)) (r := 1)
      hn he hf (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have c3 : v 2 4 + v 2 3 ≤ v 2 6 + v 2 8 := by
    by_contra! hbad
    have hrefund : v 2 8 < v 2 3 := by linarith
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{4,8},{0},{6,3},{1,7}] : Agent → Finset Good)) (r := 1)
      hn he hf (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  apply hNo
  apply safe_all_e_eight_of_receipt_heads (f := f)
    (Y := (![{4,2,3},{0},{6,8},{1,7}] : Agent → Finset Good)) (r := 1) (t := 0)
    hn he hf (by decide) (by decide) (by decide) (by decide)
  · intro i
    fin_cases i <;> norm_num [value] <;> linarith
  · intro i hi g hg
    fin_cases i <;> fin_cases g <;> norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith

end Pro4AllShared

