import Pro4AllShared.EightSoleCCashCPb
import Pro4AllShared.StaticPhysicalProof

/-!
# Direct native gate and C's complete physical F-width payment

The C chooser uses an actual whole receipt. Its local floor follows from
the physical partition and the exact exposed a/r atoms. B's Y-head tests
use the Chapter-7 replacement cash argument. UNCHECKED SOURCE.
-/

set_option maxHeartbeats 0
set_option linter.unusedTactic false

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem sole_c_C_Ps_fee_complete
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (pr : SoleCMixedVetoPrices v) (facts : SoleCMixedFacts v)
    (hpaid : v 2 1 + v 2 8 < value v 2 {4,5,3}) :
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
  have fl0 := hm.state.floor 0
  have ef0 := localFloor_below_common he hf 0
  have mx01 := pr.mixed_safe 0 (by decide) 1 (by decide)
  have mx02 := pr.mixed_safe 0 (by decide) 2 (by decide)
  have mx03 := pr.mixed_safe 0 (by decide) 3 (by decide)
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
  have fl1 := hm.state.floor 1
  have ef1 := localFloor_below_common he hf 1
  have mx11 := pr.mixed_safe 1 (by decide) 1 (by decide)
  have mx12 := pr.mixed_safe 1 (by decide) 2 (by decide)
  have mx13 := pr.mixed_safe 1 (by decide) 3 (by decide)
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
  have fl2 := hm.state.floor 2
  have ef2 := localFloor_below_common he hf 2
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
  have fl3 := hm.state.floor 3
  have ef3 := localFloor_below_common he hf 3
  have mx31 := pr.mixed_safe 3 (by decide) 1 (by decide)
  have mx32 := pr.mixed_safe 3 (by decide) 2 (by decide)
  have mx33 := pr.mixed_safe 3 (by decide) 3 (by decide)
  have qA := pr.q_at_a
  have qB := pr.q_at_b
  have qC := pr.q_at_c
  have aF := pr.a_funded
  have bDef := pr.b_deficient
  have dF := pr.d_funded
  have aDebt := pr.a_debt
  have ar := pr.a_refunds.1
  have aS := pr.a_refunds.2
  have dFee := pr.d_fee
  have drs := pr.d_refund_order
  have cUnsafe := pr.c_unsafe
  have cmr := pr.c_greatest.1
  have cms := pr.c_greatest.2
  have cp4 := pr.c_pair_cone 4 (by decide)
  have cp5 := pr.c_pair_cone 5 (by decide)
  have bp := pr.b_refunds.1
  have bq := pr.b_refunds.2
  have da := pr.d_refunds.1
  have db := pr.d_refunds.2
  norm_num [safeOld, value] at t0 t1 t2 t3 p0 p1 p2 p3 fl0 fl1 fl2 fl3 qA qB qC aF bDef dF aDebt dFee mx01 mx02 mx03 mx11 mx12 mx13 mx31 mx32 mx33
  have dap := facts.d_a_p
  have daq := facts.d_a_q
  have aGate := facts.a_as
  have cVeto := pr.c_veto
  have dp4 := pr.d_pair_cone 4 (by decide)
  have dp5 := pr.d_pair_cone 5 (by decide)
  norm_num [value] at dp4 dp5
  have f0_45 := facts.pairsA ({4,5} : Finset Good) (by decide) (by decide)
  have f0_47 := facts.pairsA ({4,7} : Finset Good) (by decide) (by decide)
  have f0_43 := facts.pairsA ({4,3} : Finset Good) (by decide) (by decide)
  have f0_57 := facts.pairsA ({5,7} : Finset Good) (by decide) (by decide)
  have f0_53 := facts.pairsA ({5,3} : Finset Good) (by decide) (by decide)
  have f0_73 := facts.pairsA ({7,3} : Finset Good) (by decide) (by decide)
  have f1_45 := facts.pairsB ({4,5} : Finset Good) (by decide) (by decide)
  have f1_47 := facts.pairsB ({4,7} : Finset Good) (by decide) (by decide)
  have f1_43 := facts.pairsB ({4,3} : Finset Good) (by decide) (by decide)
  have f1_57 := facts.pairsB ({5,7} : Finset Good) (by decide) (by decide)
  have f1_53 := facts.pairsB ({5,3} : Finset Good) (by decide) (by decide)
  have f1_73 := facts.pairsB ({7,3} : Finset Good) (by decide) (by decide)
  have f2_45 := facts.pairsC ({4,5} : Finset Good) (by decide) (by decide)
  have f2_47 := facts.pairsC ({4,7} : Finset Good) (by decide) (by decide)
  have f2_43 := facts.pairsC ({4,3} : Finset Good) (by decide) (by decide)
  have f2_57 := facts.pairsC ({5,7} : Finset Good) (by decide) (by decide)
  have f2_53 := facts.pairsC ({5,3} : Finset Good) (by decide) (by decide)
  have f2_73 := facts.pairsC ({7,3} : Finset Good) (by decide) (by decide)
  have f3_45 := facts.pairsD ({4,5} : Finset Good) (by decide) (by decide)
  have f3_47 := facts.pairsD ({4,7} : Finset Good) (by decide) (by decide)
  have f3_43 := facts.pairsD ({4,3} : Finset Good) (by decide) (by decide)
  have f3_57 := facts.pairsD ({5,7} : Finset Good) (by decide) (by decide)
  have f3_53 := facts.pairsD ({5,3} : Finset Good) (by decide) (by decide)
  have f3_73 := facts.pairsD ({7,3} : Finset Good) (by decide) (by decide)
  norm_num [value] at f0_45 f0_47 f0_43 f0_57 f0_53 f0_73 f1_45 f1_47 f1_43 f1_57 f1_53 f1_73 f2_45 f2_47 f2_43 f2_57 f2_53 f2_73 f3_45 f3_47 f3_43 f3_57 f3_53 f3_73
  norm_num [value] at hpaid
  have by18 : v 1 1 + v 1 8 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f)
      (Y := (![{0},{1,8},{4,5,3},{6,2}] : Agent → Finset Good))
      (r := 0) (t := 2) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi
      fin_cases i
      · simpa [value] using subset_pair_cap_triple_heads facts.pairsA
          (show ({4,5,3} : Finset Good) ⊆ soleCF by decide) (by decide)
      · apply headBound_mono_budget (subset_pair_cap_triple_heads facts.pairsB
          (show ({4,5,3} : Finset Good) ⊆ soleCF by decide) (by decide))
        norm_num [value] <;> linarith
      · exact False.elim (hi rfl)
      · simpa [value] using subset_pair_cap_triple_heads facts.pairsD
          (show ({4,5,3} : Finset Good) ⊆ soleCF by decide) (by decide)
  have by17 : v 1 1 + v 1 7 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f)
      (Y := (![{0},{1,7},{4,5,3},{6,2}] : Agent → Finset Good))
      (r := 0) (t := 2) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi
      fin_cases i
      · simpa [value] using subset_pair_cap_triple_heads facts.pairsA
          (show ({4,5,3} : Finset Good) ⊆ soleCF by decide) (by decide)
      · apply headBound_mono_budget (subset_pair_cap_triple_heads facts.pairsB
          (show ({4,5,3} : Finset Good) ⊆ soleCF by decide) (by decide))
        norm_num [value] <;> linarith
      · exact False.elim (hi rfl)
      · simpa [value] using subset_pair_cap_triple_heads facts.pairsD
          (show ({4,5,3} : Finset Good) ⊆ soleCF by decide) (by decide)
  have by87 : v 1 8 + v 1 7 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (f := f)
      (Y := (![{0},{8,7},{4,5,3},{6,2}] : Agent → Finset Good))
      (r := 0) (t := 2) hn he hf
      (by decide) (by decide) (by decide) (by decide)
    · intro i
      fin_cases i <;> norm_num [value] <;> linarith
    · intro i hi
      fin_cases i
      · simpa [value] using subset_pair_cap_triple_heads facts.pairsA
          (show ({4,5,3} : Finset Good) ⊆ soleCF by decide) (by decide)
      · apply headBound_mono_budget (subset_pair_cap_triple_heads facts.pairsB
          (show ({4,5,3} : Finset Good) ⊆ soleCF by decide) (by decide))
        norm_num [value] <;> linarith
      · exact False.elim (hi rfl)
      · simpa [value] using subset_pair_cap_triple_heads facts.pairsD
          (show ({4,5,3} : Finset Good) ⊆ soleCF by decide) (by decide)
  have maxFloor : f 0 ≤ max (value v 0 {4,5,3}) (value v 0 {1,8,7}) := by
    obtain ⟨g,hg,hgf⟩ := (hf 0).1
    rw [← hgf]
    let E : Finset Good := {4,5,3}
    let Y : Finset Good := {1,8,7}
    have bound (S : Finset Good) (hs : g ∈ S) : v 0 g ≤ value v 0 S := by
      simpa [value] using
        (value_mono_nonnegative hn 0 (Finset.singleton_subset_iff.mpr hs))
    by_cases hEg : g ∈ E
    · exact (bound E hEg).trans (le_max_left _ _)
    by_cases hYg : g ∈ Y
    · exact (bound Y hYg).trans (le_max_right _ _)
    have hRest : g = 2 ∨ g = 6 := by
      fin_cases g <;> (try norm_num at hg) <;> (try norm_num [E] at hEg) <;>
        (try norm_num [Y] at hYg) <;> norm_num
    refine le_trans ?_ (le_max_right (value v 0 E) (value v 0 Y))
    rcases hRest with rfl | rfl
    · norm_num [Y, value]
      linarith
    · norm_num [Y, value]
      linarith
  apply hNo
  apply two_packet_whole_chooser_complete (e := 0) (f := f)
    (a := 3) (b := 1) (c := 2) (d := 0)
    (Q := ({6,2} : Finset Good)) (S := ({4,5,3} : Finset Good))
    (T := ({1,8,7} : Finset Good)) hn hf
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by static_nine_complete) (by static_nine_complete) (by decide) (by decide)
  · norm_num [value] <;> linarith
  · exact ef1
  · norm_num [value] <;> linarith
  · norm_num [value] <;> linarith
  · exact maxFloor
  · intro g hg
    fin_cases g <;> (try norm_num [value] at hg) <;> norm_num [value] <;> linarith
  · intro g hg
    fin_cases g <;> (try norm_num [value] at hg) <;> norm_num [value] <;> linarith
  · intro g hg
    fin_cases g <;> (try norm_num [value] at hg) <;> norm_num [value] <;> linarith
  · intro g hg
    fin_cases g <;> (try norm_num [value] at hg) <;> norm_num [value] <;> linarith
  · intro g hg
    fin_cases g <;> (try norm_num [value] at hg) <;> norm_num [value] <;> linarith
  · intro g hg
    fin_cases g <;> (try norm_num [value] at hg) <;> norm_num [value] <;> linarith

end Pro4AllShared
