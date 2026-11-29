import Pro4AllShared.EightUnsafeReverse

/-!
# Literal forward unsafe two-positive cash crossing

The final B-chooser and the alternative Q-plus-refund partition are exactly
the terminal allocations in pinned chapters 3 and 4. Every forced price
bound is proved by spending the actual offending packet in an all-e seven
or eight. No blanket pair cap is assumed.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

macro "forward_static_complete" : tactic => `(tactic|
  (apply complete_of_disjoint_cover (by decide)
   intro g
   fin_cases g <;> first
   | exact ⟨0, by decide⟩
   | exact ⟨1, by decide⟩
   | exact ⟨2, by decide⟩
   | exact ⟨3, by decide⟩))

structure ForwardCrossingPrices (v : Valuation) : Prop where
  triple_source : ∀ i, value v i {1,2,3} ≤ value v i (reverseOld i)
  pair_source : ∀ i, value v i {4,5} ≤ value v i (reverseOld i)
  a_to_c : value v 0 {1,2,3} < v 0 0
  b_to_d : value v 1 {4,5} < value v 1 {6,7}
  b_funded : v 1 0 ≤ value v 1 {4,5}
  d_funded : v 3 0 ≤ value v 3 {6,7}
  c_pair_debt : v 2 0 < v 2 4 + v 2 8
  d_unsafe : value v 3 {6,7} < v 3 1 + v 3 8
  a_triple_cone : ∀ g ∈ ({1,2,3} : Finset Good),
    v 0 g + v 0 8 ≤ value v 0 {1,2,3}
  b_triple_safe : ∀ g ∈ ({1,2,3} : Finset Good),
    v 1 g + v 1 8 ≤ value v 1 {4,5}
  c_triple_cone : ∀ g ∈ ({1,2,3} : Finset Good), v 2 g + v 2 8 ≤ v 2 0
  b_refund : v 1 8 ≤ v 1 5
  d_refunds : v 3 8 ≤ v 3 6 ∧ v 3 8 ≤ v 3 7
  a_Q_cap : value v 0 {6,7} ≤ value v 0 {1,2,3}
  c_Q_cap : value v 2 {6,7} ≤ v 2 0

theorem forward_crossed_complete
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (h8 : LocalEight v 0 f reverseOld 2 0 8)
    (pr : ForwardCrossingPrices v) : HasCompleteEFX v := by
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
  have t0 := pr.triple_source 0
  have p0 := pr.pair_source 0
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
  have af1 := (hf 0).2 1 (by decide)
  have af2 := (hf 0).2 2 (by decide)
  have af3 := (hf 0).2 3 (by decide)
  have af4 := (hf 0).2 4 (by decide)
  have af5 := (hf 0).2 5 (by decide)
  have af6 := (hf 0).2 6 (by decide)
  have af7 := (hf 0).2 7 (by decide)
  have af8 := (hf 0).2 8 (by decide)
  have hAC := pr.a_to_c
  have hBD := pr.b_to_d
  have hBF := pr.b_funded
  have hDF := pr.d_funded
  have hCP := pr.c_pair_debt
  have hDU := pr.d_unsafe
  have hBm := pr.b_refund
  have hDm6 := pr.d_refunds.1
  have hDm7 := pr.d_refunds.2
  have hAQ := pr.a_Q_cap
  have hCQ := pr.c_Q_cap
  have hAfl := h8.floor 0
  have ta1 := pr.a_triple_cone 1 (by decide)
  have ta2 := pr.a_triple_cone 2 (by decide)
  have ta3 := pr.a_triple_cone 3 (by decide)
  have tb1 := pr.b_triple_safe 1 (by decide)
  have tb2 := pr.b_triple_safe 2 (by decide)
  have tb3 := pr.b_triple_safe 3 (by decide)
  have tc1 := pr.c_triple_cone 1 (by decide)
  have tc2 := pr.c_triple_cone 2 (by decide)
  have tc3 := pr.c_triple_cone 3 (by decide)
  norm_num [reverseOld, value] at t0 t1 t2 t3 p0 p1 p2 p3 hAC hBD hBF hDF hDU hAQ hCQ hAfl ta1 ta2 ta3 tb1 tb2 tb3
  have hDq : v 3 5 < v 3 8 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{6,7},{4,8},{1,5}] : Agent → Finset Good)) (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have capC12 : v 2 1 + v 2 2 ≤ v 2 4 + v 2 8 := by linarith
  have capC13 : v 2 1 + v 2 3 ≤ v 2 4 + v 2 8 := by linarith
  have capC15 : v 2 1 + v 2 5 ≤ v 2 4 + v 2 8 := by linarith
  have capC23 : v 2 2 + v 2 3 ≤ v 2 4 + v 2 8 := by linarith
  have capC25 : v 2 2 + v 2 5 ≤ v 2 4 + v 2 8 := by linarith
  have capC35 : v 2 3 + v 2 5 ≤ v 2 4 + v 2 8 := by linarith
  have cap0_12 : v 0 1 + v 0 2 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{1,2},{6,7},{4,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap0_13 : v 0 1 + v 0 3 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{1,3},{6,7},{4,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap0_15 : v 0 1 + v 0 5 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{1,5},{6,7},{4,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap0_23 : v 0 2 + v 0 3 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{2,3},{6,7},{4,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap0_25 : v 0 2 + v 0 5 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{2,5},{6,7},{4,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap0_35 : v 0 3 + v 0 5 ≤ v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{3,5},{6,7},{4,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap1_12 : v 1 1 + v 1 2 ≤ v 1 6 + v 1 7 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{1,2},{4,8},{6,7}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap1_13 : v 1 1 + v 1 3 ≤ v 1 6 + v 1 7 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{1,3},{4,8},{6,7}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap1_15 : v 1 1 + v 1 5 ≤ v 1 6 + v 1 7 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{1,5},{4,8},{6,7}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap1_23 : v 1 2 + v 1 3 ≤ v 1 6 + v 1 7 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{2,3},{4,8},{6,7}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap1_25 : v 1 2 + v 1 5 ≤ v 1 6 + v 1 7 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{2,5},{4,8},{6,7}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap1_35 : v 1 3 + v 1 5 ≤ v 1 6 + v 1 7 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{3,5},{4,8},{6,7}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap3_12 : v 3 1 + v 3 2 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{6,7},{4,8},{1,2}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap3_13 : v 3 1 + v 3 3 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{6,7},{4,8},{1,3}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap3_15 : v 3 1 + v 3 5 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{6,7},{4,8},{1,5}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap3_23 : v 3 2 + v 3 3 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{6,7},{4,8},{2,3}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap3_25 : v 3 2 + v 3 5 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{6,7},{4,8},{2,5}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap3_35 : v 3 3 + v 3 5 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{0},{6,7},{4,8},{3,5}] : Agent → Finset Good))
      (r := 0) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have width0_235 : v 0 2 + v 0 3 + v 0 5 < v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{2,3,5},{6,7},{4,8},{0}] : Agent → Finset Good))
      (r := 3) (t := 0) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have width0_135 : v 0 1 + v 0 3 + v 0 5 < v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{1,3,5},{6,7},{4,8},{0}] : Agent → Finset Good))
      (r := 3) (t := 0) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have width0_125 : v 0 1 + v 0 2 + v 0 5 < v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{1,2,5},{6,7},{4,8},{0}] : Agent → Finset Good))
      (r := 3) (t := 0) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have width0_123 : v 0 1 + v 0 2 + v 0 3 < v 0 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{1,2,3},{6,7},{4,8},{0}] : Agent → Finset Good))
      (r := 3) (t := 0) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have width1_235 : v 1 2 + v 1 3 + v 1 5 < v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{2,3,5},{4,8},{6,7}] : Agent → Finset Good))
      (r := 0) (t := 1) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have width1_135 : v 1 1 + v 1 3 + v 1 5 < v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{1,3,5},{4,8},{6,7}] : Agent → Finset Good))
      (r := 0) (t := 1) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have width1_125 : v 1 1 + v 1 2 + v 1 5 < v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{1,2,5},{4,8},{6,7}] : Agent → Finset Good))
      (r := 0) (t := 1) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have width1_123 : v 1 1 + v 1 2 + v 1 3 < v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{1,2,3},{4,8},{6,7}] : Agent → Finset Good))
      (r := 0) (t := 1) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have width3_235 : v 3 2 + v 3 3 + v 3 5 < v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{6,7},{4,8},{2,3,5}] : Agent → Finset Good))
      (r := 0) (t := 3) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have width3_135 : v 3 1 + v 3 3 + v 3 5 < v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{6,7},{4,8},{1,3,5}] : Agent → Finset Good))
      (r := 0) (t := 3) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have width3_125 : v 3 1 + v 3 2 + v 3 5 < v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{6,7},{4,8},{1,2,5}] : Agent → Finset Good))
      (r := 0) (t := 3) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have width3_123 : v 3 1 + v 3 2 + v 3 3 < v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{0},{6,7},{4,8},{1,2,3}] : Agent → Finset Good))
      (r := 0) (t := 3) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have finish_charged (k z : Good)
      (labels : (k = 2 ∧ z = 3) ∨ (k = 3 ∧ z = 2))
      (hpaid : v 2 4 + v 2 8 < v 2 1 + v 2 k + v 2 5) :
      HasCompleteEFX v := by
    rcases labels with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have hDpx : v 3 4 + v 3 8 < v 3 0 := by
        by_contra! hbad
        apply hNo
        apply safe_all_e_eight_of_receipt_heads (f := f)
          (Y := (![{0},{6,7},{1,2,5},{4,8}] : Agent → Finset Good)) (r := 0) (t := 2)
          hn he hf (by decide) (by decide) (by decide) (by decide)
        · intro i
          fin_cases i <;> norm_num [value] <;> linarith
        · intro i hi g hg
          fin_cases i <;> fin_cases g <;>
            norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
      have hApx : v 0 4 + v 0 8 < v 0 0 := by
        by_contra! hbad
        apply hNo
        apply safe_all_e_eight_of_receipt_heads (f := f)
          (Y := (![{4,8},{6,7},{1,2,5},{0}] : Agent → Finset Good)) (r := 3) (t := 2)
          hn he hf (by decide) (by decide) (by decide) (by decide)
        · intro i
          fin_cases i <;> norm_num [value] <;> linarith
        · intro i hi g hg
          fin_cases i <;> fin_cases g <;>
            norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
      have hApk : v 0 4 + v 0 2 ≤ v 0 0 := by
        by_contra! hbad
        apply hNo
        apply safe_all_e_seven_of_disjoint (f := f)
          (Y := (![{4,2},{6,7},{0},{1,8}] : Agent → Finset Good)) (r := 2) hn he hf
          (by decide) (by decide) (by decide)
        intro i
        fin_cases i <;> norm_num [value] <;> linarith
      have hApz : v 0 4 + v 0 3 ≤ v 0 0 := by
        by_contra! hbad
        apply hNo
        apply safe_all_e_seven_of_disjoint (f := f)
          (Y := (![{4,3},{6,7},{0},{1,8}] : Agent → Finset Good)) (r := 2) hn he hf
          (by decide) (by decide) (by decide)
        intro i
        fin_cases i <;> norm_num [value] <;> linarith
      by_cases hBk : v 1 4 + v 1 2 ≤ v 1 6 + v 1 7
      · refine ⟨(![{0},{6,7},{4,2,5},{1,8,3}] : Agent → Finset Good), by forward_static_complete, ?_⟩
        intro i j g hg
        fin_cases i <;> fin_cases j <;> fin_cases g <;>
          norm_num at hg <;> norm_num [value] <;> linarith
      · have hBkg : v 1 6 + v 1 7 < v 1 4 + v 1 2 := lt_of_not_ge hBk
        have qb62 : v 1 6 + v 1 2 < v 1 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_seven_of_disjoint (f := f)
            (Y := (![{0},{6,2},{4,8},{1,7}] : Agent → Finset Good)) (r := 0) hn he hf
            (by decide) (by decide) (by decide)
          intro i
          fin_cases i <;> norm_num [value] <;> linarith
        have qb63 : v 1 6 + v 1 3 < v 1 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_seven_of_disjoint (f := f)
            (Y := (![{0},{6,3},{4,8},{1,7}] : Agent → Finset Good)) (r := 0) hn he hf
            (by decide) (by decide) (by decide)
          intro i
          fin_cases i <;> norm_num [value] <;> linarith
        have qb72 : v 1 7 + v 1 2 < v 1 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_seven_of_disjoint (f := f)
            (Y := (![{0},{7,2},{4,8},{1,6}] : Agent → Finset Good)) (r := 0) hn he hf
            (by decide) (by decide) (by decide)
          intro i
          fin_cases i <;> norm_num [value] <;> linarith
        have qb73 : v 1 7 + v 1 3 < v 1 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_seven_of_disjoint (f := f)
            (Y := (![{0},{7,3},{4,8},{1,6}] : Agent → Finset Good)) (r := 0) hn he hf
            (by decide) (by decide) (by decide)
          intro i
          fin_cases i <;> norm_num [value] <;> linarith
        have hBp : ∀ g : Good, g ≠ 0 → v 1 g ≤ v 1 4 := by
          intro g hg
          fin_cases g <;> norm_num at hg <;> norm_num <;> linarith
        have hBf : f 1 ≤ v 1 4 := by
          obtain ⟨g,hg,hgf⟩ := (hf 1).1
          rw [← hgf]
          exact hBp g hg
        by_cases hDmq : v 3 1 + v 3 5 ≤ v 3 6 + v 3 7
        · apply two_packet_whole_chooser_complete (e := 0) (f := f)
            (a := 3) (b := 0) (c := 2) (d := 1)
            (Q := ({6,7} : Finset Good)) (S := ({1,2,5} : Finset Good)) (T := ({4,8,3} : Finset Good))
            hn hf (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
            (by forward_static_complete) (by forward_static_complete) (by decide) (by decide)
          · have h := localFloor_below_common he hf 3
            norm_num [value]
            linarith
          · exact localFloor_below_common he hf 0
          · have h := localFloor_below_common he hf 2
            norm_num [value]
            linarith
          · have h := localFloor_below_common he hf 2
            norm_num [value]
            linarith
          · apply hBf.trans
            apply le_trans ?_ (le_max_right _ _)
            norm_num [value]
            linarith
          · intro g hg
            fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
          · intro g hg
            fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
          · intro g hg
            fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
          · intro g hg
            fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
          · intro g hg
            fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
          · intro g hg
            fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
        · have hDmqg : v 3 6 + v 3 7 < v 3 1 + v 3 5 := lt_of_not_ge hDmq
          have mixed06 : v 0 6 + v 0 2 ≤ v 0 0 := by
            by_contra! hbad
            apply hNo
            apply safe_all_e_seven_of_disjoint (f := f)
              (Y := (![{6,2},{4,7},{0},{1,8}] : Agent → Finset Good)) (r := 2)
              hn he hf (by decide) (by decide) (by decide)
            intro i
            fin_cases i <;> norm_num [value] <;> linarith
          have mixed07 : v 0 7 + v 0 2 ≤ v 0 0 := by
            by_contra! hbad
            apply hNo
            apply safe_all_e_seven_of_disjoint (f := f)
              (Y := (![{7,2},{4,6},{0},{1,8}] : Agent → Finset Good)) (r := 2)
              hn he hf (by decide) (by decide) (by decide)
            intro i
            fin_cases i <;> norm_num [value] <;> linarith
          have mixed26 : v 2 6 + v 2 2 ≤ v 2 4 + v 2 8 := by
            by_contra! hbad
            apply hNo
            apply safe_all_e_seven_of_disjoint (f := f)
              (Y := (![{0},{4,7},{6,2},{1,8}] : Agent → Finset Good)) (r := 0)
              hn he hf (by decide) (by decide) (by decide)
            intro i
            fin_cases i <;> norm_num [value] <;> linarith
          have mixed27 : v 2 7 + v 2 2 ≤ v 2 4 + v 2 8 := by
            by_contra! hbad
            apply hNo
            apply safe_all_e_seven_of_disjoint (f := f)
              (Y := (![{0},{4,6},{7,2},{1,8}] : Agent → Finset Good)) (r := 0)
              hn he hf (by decide) (by decide) (by decide)
            intro i
            fin_cases i <;> norm_num [value] <;> linarith
          have bp1 := hBp 1 (by decide)
          have bp2 := hBp 2 (by decide)
          have bp3 := hBp 3 (by decide)
          refine ⟨(![{0},{6,7,2},{4,8},{1,5,3}] : Agent → Finset Good), by forward_static_complete, ?_⟩
          intro i j g hg
          fin_cases i <;> fin_cases j <;> fin_cases g <;>
            norm_num at hg <;> norm_num [value] <;> linarith
    · have hDpx : v 3 4 + v 3 8 < v 3 0 := by
        by_contra! hbad
        apply hNo
        apply safe_all_e_eight_of_receipt_heads (f := f)
          (Y := (![{0},{6,7},{1,3,5},{4,8}] : Agent → Finset Good)) (r := 0) (t := 2)
          hn he hf (by decide) (by decide) (by decide) (by decide)
        · intro i
          fin_cases i <;> norm_num [value] <;> linarith
        · intro i hi g hg
          fin_cases i <;> fin_cases g <;>
            norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
      have hApx : v 0 4 + v 0 8 < v 0 0 := by
        by_contra! hbad
        apply hNo
        apply safe_all_e_eight_of_receipt_heads (f := f)
          (Y := (![{4,8},{6,7},{1,3,5},{0}] : Agent → Finset Good)) (r := 3) (t := 2)
          hn he hf (by decide) (by decide) (by decide) (by decide)
        · intro i
          fin_cases i <;> norm_num [value] <;> linarith
        · intro i hi g hg
          fin_cases i <;> fin_cases g <;>
            norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
      have hApk : v 0 4 + v 0 3 ≤ v 0 0 := by
        by_contra! hbad
        apply hNo
        apply safe_all_e_seven_of_disjoint (f := f)
          (Y := (![{4,3},{6,7},{0},{1,8}] : Agent → Finset Good)) (r := 2) hn he hf
          (by decide) (by decide) (by decide)
        intro i
        fin_cases i <;> norm_num [value] <;> linarith
      have hApz : v 0 4 + v 0 2 ≤ v 0 0 := by
        by_contra! hbad
        apply hNo
        apply safe_all_e_seven_of_disjoint (f := f)
          (Y := (![{4,2},{6,7},{0},{1,8}] : Agent → Finset Good)) (r := 2) hn he hf
          (by decide) (by decide) (by decide)
        intro i
        fin_cases i <;> norm_num [value] <;> linarith
      by_cases hBk : v 1 4 + v 1 3 ≤ v 1 6 + v 1 7
      · refine ⟨(![{0},{6,7},{4,3,5},{1,8,2}] : Agent → Finset Good), by forward_static_complete, ?_⟩
        intro i j g hg
        fin_cases i <;> fin_cases j <;> fin_cases g <;>
          norm_num at hg <;> norm_num [value] <;> linarith
      · have hBkg : v 1 6 + v 1 7 < v 1 4 + v 1 3 := lt_of_not_ge hBk
        have qb63 : v 1 6 + v 1 3 < v 1 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_seven_of_disjoint (f := f)
            (Y := (![{0},{6,3},{4,8},{1,7}] : Agent → Finset Good)) (r := 0) hn he hf
            (by decide) (by decide) (by decide)
          intro i
          fin_cases i <;> norm_num [value] <;> linarith
        have qb62 : v 1 6 + v 1 2 < v 1 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_seven_of_disjoint (f := f)
            (Y := (![{0},{6,2},{4,8},{1,7}] : Agent → Finset Good)) (r := 0) hn he hf
            (by decide) (by decide) (by decide)
          intro i
          fin_cases i <;> norm_num [value] <;> linarith
        have qb73 : v 1 7 + v 1 3 < v 1 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_seven_of_disjoint (f := f)
            (Y := (![{0},{7,3},{4,8},{1,6}] : Agent → Finset Good)) (r := 0) hn he hf
            (by decide) (by decide) (by decide)
          intro i
          fin_cases i <;> norm_num [value] <;> linarith
        have qb72 : v 1 7 + v 1 2 < v 1 0 := by
          by_contra! hbad
          apply hNo
          apply safe_all_e_seven_of_disjoint (f := f)
            (Y := (![{0},{7,2},{4,8},{1,6}] : Agent → Finset Good)) (r := 0) hn he hf
            (by decide) (by decide) (by decide)
          intro i
          fin_cases i <;> norm_num [value] <;> linarith
        have hBp : ∀ g : Good, g ≠ 0 → v 1 g ≤ v 1 4 := by
          intro g hg
          fin_cases g <;> norm_num at hg <;> norm_num <;> linarith
        have hBf : f 1 ≤ v 1 4 := by
          obtain ⟨g,hg,hgf⟩ := (hf 1).1
          rw [← hgf]
          exact hBp g hg
        by_cases hDmq : v 3 1 + v 3 5 ≤ v 3 6 + v 3 7
        · apply two_packet_whole_chooser_complete (e := 0) (f := f)
            (a := 3) (b := 0) (c := 2) (d := 1)
            (Q := ({6,7} : Finset Good)) (S := ({1,3,5} : Finset Good)) (T := ({4,8,2} : Finset Good))
            hn hf (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)
            (by forward_static_complete) (by forward_static_complete) (by decide) (by decide)
          · have h := localFloor_below_common he hf 3
            norm_num [value]
            linarith
          · exact localFloor_below_common he hf 0
          · have h := localFloor_below_common he hf 2
            norm_num [value]
            linarith
          · have h := localFloor_below_common he hf 2
            norm_num [value]
            linarith
          · apply hBf.trans
            apply le_trans ?_ (le_max_right _ _)
            norm_num [value]
            linarith
          · intro g hg
            fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
          · intro g hg
            fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
          · intro g hg
            fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
          · intro g hg
            fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
          · intro g hg
            fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
          · intro g hg
            fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
        · have hDmqg : v 3 6 + v 3 7 < v 3 1 + v 3 5 := lt_of_not_ge hDmq
          have mixed06 : v 0 6 + v 0 3 ≤ v 0 0 := by
            by_contra! hbad
            apply hNo
            apply safe_all_e_seven_of_disjoint (f := f)
              (Y := (![{6,3},{4,7},{0},{1,8}] : Agent → Finset Good)) (r := 2)
              hn he hf (by decide) (by decide) (by decide)
            intro i
            fin_cases i <;> norm_num [value] <;> linarith
          have mixed07 : v 0 7 + v 0 3 ≤ v 0 0 := by
            by_contra! hbad
            apply hNo
            apply safe_all_e_seven_of_disjoint (f := f)
              (Y := (![{7,3},{4,6},{0},{1,8}] : Agent → Finset Good)) (r := 2)
              hn he hf (by decide) (by decide) (by decide)
            intro i
            fin_cases i <;> norm_num [value] <;> linarith
          have mixed26 : v 2 6 + v 2 3 ≤ v 2 4 + v 2 8 := by
            by_contra! hbad
            apply hNo
            apply safe_all_e_seven_of_disjoint (f := f)
              (Y := (![{0},{4,7},{6,3},{1,8}] : Agent → Finset Good)) (r := 0)
              hn he hf (by decide) (by decide) (by decide)
            intro i
            fin_cases i <;> norm_num [value] <;> linarith
          have mixed27 : v 2 7 + v 2 3 ≤ v 2 4 + v 2 8 := by
            by_contra! hbad
            apply hNo
            apply safe_all_e_seven_of_disjoint (f := f)
              (Y := (![{0},{4,6},{7,3},{1,8}] : Agent → Finset Good)) (r := 0)
              hn he hf (by decide) (by decide) (by decide)
            intro i
            fin_cases i <;> norm_num [value] <;> linarith
          have bp1 := hBp 1 (by decide)
          have bp2 := hBp 2 (by decide)
          have bp3 := hBp 3 (by decide)
          refine ⟨(![{0},{6,7,3},{4,8},{1,5,2}] : Agent → Finset Good), by forward_static_complete, ?_⟩
          intro i j g hg
          fin_cases i <;> fin_cases j <;> fin_cases g <;>
            norm_num at hg <;> norm_num [value] <;> linarith
  by_cases hcap : HeadBound v 2 ({1,2,3,5} : Finset Good) (v 2 4 + v 2 8)
  · apply hNo
    have c123 := hcap 5 (by decide)
    have c125 := hcap 3 (by decide)
    have c135 := hcap 2 (by decide)
    have c235 := hcap 1 (by decide)
    norm_num [value] at c123 c125 c135 c235
    refine ⟨(![{1,2,3,5},{6,7},{4,8},{0}] : Agent → Finset Good), by forward_static_complete, ?_⟩
    intro i j g hg
    fin_cases i <;> fin_cases j <;> fin_cases g <;>
      norm_num at hg <;> norm_num [value] <;> linarith
  · unfold HeadBound at hcap
    push_neg at hcap
    obtain ⟨g,hg,hpaid⟩ := hcap
    fin_cases g <;> norm_num at hg <;> norm_num [value] at hpaid
    · apply hNo
      apply safe_all_e_eight_of_receipt_heads (f := f)
        (Y := (![{0},{6,7},{2,3,5},{1,8}] : Agent → Finset Good)) (r := 0) (t := 2)
        hn he hf (by decide) (by decide) (by decide) (by decide)
      · intro i
        fin_cases i <;> norm_num [value] <;> linarith
      · intro i hi g hg
        fin_cases i <;> fin_cases g <;>
          norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
    · exact hNo (finish_charged 3 2 (Or.inr ⟨rfl,rfl⟩) (by linarith))
    · exact hNo (finish_charged 2 3 (Or.inl ⟨rfl,rfl⟩) (by linarith))
    · linarith

end Pro4AllShared

