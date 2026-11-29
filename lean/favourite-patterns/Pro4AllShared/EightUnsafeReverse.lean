import Pro4AllShared.EightSafeGeometry

/-!
# Literal reverse unsafe two-positive cash crossing

This is the final reverse chooser in pinned all-shared chapter 3. The
normal-form hypotheses below are prices and strict graph consequences at
the original eight-state. No completion theorem is an assumption.
The physical labels 0,...,8 are transported by a bijection, not reselected
by a new tie order. Source is pending pinned Lean replay.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 4096

set_option maxHeartbeats 3500000

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

def reverseOld : Agent → Finset Good := ![{1,2,3},{4,5},{0},{6,7}]

structure ReverseCrossingPrices (v : Valuation) : Prop where
  triple_source : ∀ i, value v i {1,2,3} ≤ value v i (reverseOld i)
  pair_source : ∀ i, value v i {4,5} ≤ value v i (reverseOld i)
  a_to_d : value v 0 {1,2,3} < value v 0 {6,7}
  b_to_c : value v 1 {4,5} < v 1 0
  a_funded : v 0 0 ≤ value v 0 {1,2,3}
  d_funded : v 3 0 ≤ value v 3 {6,7}
  c_unsafe : v 2 0 < v 2 1 + v 2 8
  d_pair_debt : value v 3 {6,7} < v 3 4 + v 3 8
  c_pair_cone : ∀ g ∈ ({4,5} : Finset Good), v 2 g + v 2 8 ≤ v 2 0
  a_triple_cone : ∀ g ∈ ({1,2,3} : Finset Good),
    v 0 g + v 0 8 ≤ value v 0 {1,2,3}
  b_triple_safe : ∀ g ∈ ({1,2,3} : Finset Good),
    v 1 g + v 1 8 ≤ value v 1 {4,5}
  d_triple_cone : ∀ g ∈ ({1,2,3} : Finset Good),
    v 3 g + v 3 8 ≤ value v 3 {6,7}
  d_refunds : v 3 8 ≤ v 3 6 ∧ v 3 8 ≤ v 3 7
  c_mark_greatest : v 2 2 ≤ v 2 1 ∧ v 2 3 ≤ v 2 1

/-- Every reverse unsafe crossed normal form completes. Both physical
cash triples are checked; D takes the greater whole and C takes the other. -/
theorem reverse_crossed_complete
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (pr : ReverseCrossingPrices v) :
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
  have hAD := pr.a_to_d
  have hBC := pr.b_to_c
  have hAF := pr.a_funded
  have hDF := pr.d_funded
  have hCU := pr.c_unsafe
  have hDP := pr.d_pair_debt
  have hDm6 := pr.d_refunds.1
  have hDm7 := pr.d_refunds.2
  have hCm2 := pr.c_mark_greatest.1
  have hCm3 := pr.c_mark_greatest.2
  have pc4 := pr.c_pair_cone 4 (by decide)
  have pc5 := pr.c_pair_cone 5 (by decide)
  have ta1 := pr.a_triple_cone 1 (by decide)
  have ta2 := pr.a_triple_cone 2 (by decide)
  have ta3 := pr.a_triple_cone 3 (by decide)
  have tb1 := pr.b_triple_safe 1 (by decide)
  have tb2 := pr.b_triple_safe 2 (by decide)
  have tb3 := pr.b_triple_safe 3 (by decide)
  have td1 := pr.d_triple_cone 1 (by decide)
  have td2 := pr.d_triple_cone 2 (by decide)
  have td3 := pr.d_triple_cone 3 (by decide)
  norm_num [reverseOld, value] at t0 t1 t2 t3 p0 p1 p2 p3 hAD hBC hAF hDF hDP ta1 ta2 ta3 tb1 tb2 tb3 td1 td2 td3
  have hDp : ∀ g : Good, g ≠ 0 → v 3 g ≤ v 3 4 := by
    intro g hg
    fin_cases g <;> norm_num at hg <;> norm_num <;> linarith
  have hDf : f 3 ≤ v 3 4 := by
    obtain ⟨g,hg,hgf⟩ := (hf 3).1
    rw [← hgf]
    exact hDp g hg
  have capC23 : v 2 2 + v 2 3 ≤ v 2 1 + v 2 8 := by linarith
  have capC24 : v 2 2 + v 2 4 ≤ v 2 1 + v 2 8 := by linarith
  have capC25 : v 2 2 + v 2 5 ≤ v 2 1 + v 2 8 := by linarith
  have capC34 : v 2 3 + v 2 4 ≤ v 2 1 + v 2 8 := by linarith
  have capC35 : v 2 3 + v 2 5 ≤ v 2 1 + v 2 8 := by linarith
  have capC45 : v 2 4 + v 2 5 ≤ v 2 1 + v 2 8 := by linarith
  have cap0_23 : v 0 2 + v 0 3 ≤ v 0 6 + v 0 7 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{2,3},{0},{1,8},{6,7}] : Agent → Finset Good))
      (r := 1) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap0_24 : v 0 2 + v 0 4 ≤ v 0 6 + v 0 7 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{2,4},{0},{1,8},{6,7}] : Agent → Finset Good))
      (r := 1) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap0_25 : v 0 2 + v 0 5 ≤ v 0 6 + v 0 7 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{2,5},{0},{1,8},{6,7}] : Agent → Finset Good))
      (r := 1) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap0_34 : v 0 3 + v 0 4 ≤ v 0 6 + v 0 7 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{3,4},{0},{1,8},{6,7}] : Agent → Finset Good))
      (r := 1) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap0_35 : v 0 3 + v 0 5 ≤ v 0 6 + v 0 7 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{3,5},{0},{1,8},{6,7}] : Agent → Finset Good))
      (r := 1) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap0_45 : v 0 4 + v 0 5 ≤ v 0 6 + v 0 7 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{4,5},{0},{1,8},{6,7}] : Agent → Finset Good))
      (r := 1) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap1_23 : v 1 2 + v 1 3 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{6,7},{2,3},{1,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap1_24 : v 1 2 + v 1 4 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{6,7},{2,4},{1,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap1_25 : v 1 2 + v 1 5 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{6,7},{2,5},{1,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap1_34 : v 1 3 + v 1 4 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{6,7},{3,4},{1,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap1_35 : v 1 3 + v 1 5 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{6,7},{3,5},{1,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap1_45 : v 1 4 + v 1 5 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{6,7},{4,5},{1,8},{0}] : Agent → Finset Good))
      (r := 3) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap3_23 : v 3 2 + v 3 3 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{6,7},{0},{1,8},{2,3}] : Agent → Finset Good))
      (r := 1) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap3_24 : v 3 2 + v 3 4 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{6,7},{0},{1,8},{2,4}] : Agent → Finset Good))
      (r := 1) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap3_25 : v 3 2 + v 3 5 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{6,7},{0},{1,8},{2,5}] : Agent → Finset Good))
      (r := 1) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap3_34 : v 3 3 + v 3 4 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{6,7},{0},{1,8},{3,4}] : Agent → Finset Good))
      (r := 1) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap3_35 : v 3 3 + v 3 5 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{6,7},{0},{1,8},{3,5}] : Agent → Finset Good))
      (r := 1) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have cap3_45 : v 3 4 + v 3 5 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := (![{6,7},{0},{1,8},{4,5}] : Agent → Finset Good))
      (r := 1) hn he hf
      (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have head0_345 : v 0 3 + v 0 4 + v 0 5 ≤ v 0 6 + v 0 7 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{3,4,5},{0},{1,8},{6,7}] : Agent → Finset Good))
      (r := 1) (t := 0) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have head0_245 : v 0 2 + v 0 4 + v 0 5 ≤ v 0 6 + v 0 7 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{2,4,5},{0},{1,8},{6,7}] : Agent → Finset Good))
      (r := 1) (t := 0) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have head0_235 : v 0 2 + v 0 3 + v 0 5 ≤ v 0 6 + v 0 7 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{2,3,5},{0},{1,8},{6,7}] : Agent → Finset Good))
      (r := 1) (t := 0) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have head0_234 : v 0 2 + v 0 3 + v 0 4 ≤ v 0 6 + v 0 7 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{2,3,4},{0},{1,8},{6,7}] : Agent → Finset Good))
      (r := 1) (t := 0) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have head1_345 : v 1 3 + v 1 4 + v 1 5 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{6,7},{3,4,5},{1,8},{0}] : Agent → Finset Good))
      (r := 3) (t := 1) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have head1_245 : v 1 2 + v 1 4 + v 1 5 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{6,7},{2,4,5},{1,8},{0}] : Agent → Finset Good))
      (r := 3) (t := 1) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have head1_235 : v 1 2 + v 1 3 + v 1 5 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{6,7},{2,3,5},{1,8},{0}] : Agent → Finset Good))
      (r := 3) (t := 1) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have head1_234 : v 1 2 + v 1 3 + v 1 4 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{6,7},{2,3,4},{1,8},{0}] : Agent → Finset Good))
      (r := 3) (t := 1) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have head3_345 : v 3 3 + v 3 4 + v 3 5 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{6,7},{0},{1,8},{3,4,5}] : Agent → Finset Good))
      (r := 1) (t := 3) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have head3_245 : v 3 2 + v 3 4 + v 3 5 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{6,7},{0},{1,8},{2,4,5}] : Agent → Finset Good))
      (r := 1) (t := 3) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have head3_235 : v 3 2 + v 3 3 + v 3 5 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{6,7},{0},{1,8},{2,3,5}] : Agent → Finset Good))
      (r := 1) (t := 3) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have head3_234 : v 3 2 + v 3 3 + v 3 4 ≤ v 3 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f) (Y := (![{6,7},{0},{1,8},{2,3,4}] : Agent → Finset Good))
      (r := 1) (t := 3) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  have finish_choosing (u : Good) (hu : u = 2 ∨ u = 3)
      (hpaid : v 2 1 + v 2 8 <
        value v 2 (({2,3,4,5} : Finset Good).erase u)) : HasCompleteEFX v := by
    rcases hu with rfl | rfl
    · apply two_packet_whole_chooser_complete (e := 0) (f := f)
        (a := 0) (b := 1) (c := 2) (d := 3)
        (Q := ({6,7} : Finset Good)) (S := ({3,4,5} : Finset Good)) (T := ({1,8,2} : Finset Good))
        hn hf (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by
          apply complete_of_disjoint_cover (by decide)
          intro g
          fin_cases g <;> first
          | exact ⟨0, by decide⟩
          | exact ⟨1, by decide⟩
          | exact ⟨2, by decide⟩
          | exact ⟨3, by decide⟩)
        (by
          apply complete_of_disjoint_cover (by decide)
          intro g
          fin_cases g <;> first
          | exact ⟨0, by decide⟩
          | exact ⟨1, by decide⟩
          | exact ⟨2, by decide⟩
          | exact ⟨3, by decide⟩)
        (by decide) (by decide)
      · have h := localFloor_below_common he hf 0
        norm_num [value]
        linarith
      · exact localFloor_below_common he hf 1
      · have h := localFloor_below_common he hf 2
        norm_num [value] at hpaid
        norm_num [value]
        linarith
      · have h := localFloor_below_common he hf 2
        norm_num [value]
        linarith
      · apply hDf.trans
        apply le_trans ?_ (le_max_left _ _)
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
        fin_cases g <;> norm_num at hg <;> norm_num [value] at hpaid <;> norm_num [value] <;> linarith
      · intro g hg
        fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
    · apply two_packet_whole_chooser_complete (e := 0) (f := f)
        (a := 0) (b := 1) (c := 2) (d := 3)
        (Q := ({6,7} : Finset Good)) (S := ({2,4,5} : Finset Good)) (T := ({1,8,3} : Finset Good))
        hn hf (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)
        (by
          apply complete_of_disjoint_cover (by decide)
          intro g
          fin_cases g <;> first
          | exact ⟨0, by decide⟩
          | exact ⟨1, by decide⟩
          | exact ⟨2, by decide⟩
          | exact ⟨3, by decide⟩)
        (by
          apply complete_of_disjoint_cover (by decide)
          intro g
          fin_cases g <;> first
          | exact ⟨0, by decide⟩
          | exact ⟨1, by decide⟩
          | exact ⟨2, by decide⟩
          | exact ⟨3, by decide⟩)
        (by decide) (by decide)
      · have h := localFloor_below_common he hf 0
        norm_num [value]
        linarith
      · exact localFloor_below_common he hf 1
      · have h := localFloor_below_common he hf 2
        norm_num [value] at hpaid
        norm_num [value]
        linarith
      · have h := localFloor_below_common he hf 2
        norm_num [value]
        linarith
      · apply hDf.trans
        apply le_trans ?_ (le_max_left _ _)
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
        fin_cases g <;> norm_num at hg <;> norm_num [value] at hpaid <;> norm_num [value] <;> linarith
      · intro g hg
        fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
  by_cases hcap : HeadBound v 2 ({2,3,4,5} : Finset Good) (v 2 1 + v 2 8)
  · apply hNo
    let Y : Agent → Finset Good := ![{6,7},{0},{1,8},{2,3,4,5}]
    have hcomplete : Complete Y := by
      apply complete_of_disjoint_cover (by decide)
      intro g
      fin_cases g <;> first
      | exact ⟨0, by decide⟩
      | exact ⟨1, by decide⟩
      | exact ⟨2, by decide⟩
      | exact ⟨3, by decide⟩
    refine ⟨Y, hcomplete, ?_⟩
    have c234 := hcap 5 (by decide)
    have c235 := hcap 4 (by decide)
    have c245 := hcap 3 (by decide)
    have c345 := hcap 2 (by decide)
    have dp1 := hDp 1 (by decide)
    have dp2 := hDp 2 (by decide)
    have dp3 := hDp 3 (by decide)
    have dp5 := hDp 5 (by decide)
    have dp6 := hDp 6 (by decide)
    have dp7 := hDp 7 (by decide)
    have dp8 := hDp 8 (by decide)
    norm_num [value] at c234 c235 c245 c345
    intro i j g hg
    fin_cases i <;> fin_cases j <;> fin_cases g <;>
      norm_num [Y] at hg <;> norm_num [Y, value] <;> linarith
  · unfold HeadBound at hcap
    push_neg at hcap
    obtain ⟨g,hg,hpaid⟩ := hcap
    fin_cases g <;> norm_num at hg <;> norm_num [value] at hpaid
    · exact hNo (finish_choosing 2 (Or.inl rfl) (by simpa [value] using hpaid))
    · exact hNo (finish_choosing 3 (Or.inr rfl) (by simpa [value] using hpaid))
    · linarith
    · linarith

end Pro4AllShared

