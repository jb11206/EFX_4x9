import Pro4AllShared.EightSoleCBase
import Pro4AllShared.StaticPhysicalProof

/-!
# Exact mixed-veto cash guards for sole unsafe C

All F2 tests are proved by actual native seven spends. The two e-testers'
F3 tests are proved by actual eight spends with these literal F2 guards.
The strict D ranks are consequences of real monotone native-pair recuts.
                 
-/

set_option maxHeartbeats 0
set_option linter.unusedTactic false

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

def soleCF : Finset Good := {4,5,7,3}
def SubsetPriceCap (v : Valuation) (i : Agent) (F : Finset Good) (k : ℕ) (b : ℝ) : Prop :=
  ∀ U, U ⊆ F → U.card = k → value v i U ≤ b

theorem subset_pair_cap_triple_heads
    {v : Valuation} {i : Agent} {F T : Finset Good} {b : ℝ}
    (cap : SubsetPriceCap v i F 2 b) (hTF : T ⊆ F) (hT : T.card = 3) :
    HeadBound v i T b := by
  intro g hg
  apply cap (T.erase g) (fun z hz => hTF (Finset.mem_of_mem_erase hz))
  rw [Finset.card_erase_of_mem hg, hT]

structure SoleCMixedFacts (v : Valuation) : Prop where
  d_a_p : v 3 4 < v 3 6
  d_a_q : v 3 5 < v 3 6
  a_as : v 0 6 + v 0 3 < v 0 0
  pairsA : SubsetPriceCap v 0 soleCF 2 (v 0 0)
  pairsB : SubsetPriceCap v 1 soleCF 2 (v 1 0)
  pairsC : SubsetPriceCap v 2 soleCF 2 (v 2 1 + v 2 8)
  pairsD : SubsetPriceCap v 3 soleCF 2 (v 3 6 + v 3 2)

theorem sole_c_mixed_facts
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8) (pr : SoleCMixedVetoPrices v)
    (hNo : ¬ HasCompleteEFX v) : SoleCMixedFacts v := by
  classical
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
  have cVeto := pr.c_veto
  have dap : v 3 4 < v 3 6 := by
    by_contra! hbad
    let Y : Agent → Finset Good := ![{1,2,3},{0},{6,8},{4,7}]
    have hmono : ∀ i, value v i (safeOld i) ≤ value v i (Y i) := by
      intro i
      fin_cases i <;> norm_num [Y, safeOld, value] <;> linarith
    obtain ⟨x, hY⟩ := eight_recut_keeps_triple hn hf hm.state (Y := Y)
      (s := 1) (u := 0) (by decide) (by decide) (by decide) (by decide) (by rfl) hmono
    apply hm.no_strict_receipt_improvement hY hmono
    · intro i heq
      fin_cases i <;> (try norm_num [Y, safeOld, value] at heq) <;> norm_num [Y, safeOld, value] <;> linarith
    · exact ⟨1, by norm_num [Y, safeOld, value]; linarith⟩
  have daq : v 3 5 < v 3 6 := by
    by_contra! hbad
    let Y : Agent → Finset Good := ![{1,2,3},{0},{6,8},{5,7}]
    have hmono : ∀ i, value v i (safeOld i) ≤ value v i (Y i) := by
      intro i
      fin_cases i <;> norm_num [Y, safeOld, value] <;> linarith
    obtain ⟨x, hY⟩ := eight_recut_keeps_triple hn hf hm.state (Y := Y)
      (s := 1) (u := 0) (by decide) (by decide) (by decide) (by decide) (by rfl) hmono
    apply hm.no_strict_receipt_improvement hY hmono
    · intro i heq
      fin_cases i <;> (try norm_num [Y, safeOld, value] at heq) <;> norm_num [Y, safeOld, value] <;> linarith
    · exact ⟨1, by norm_num [Y, safeOld, value]; linarith⟩
  have dR : v 3 0 ≤ v 3 6 + v 3 2 := by linarith
  have aGate : v 0 6 + v 0 3 < v 0 0 := by
    by_contra! hbad
    apply hNo
    apply all_e_seven_of_inventory (f := f)
      (X := (![{6,3},{0},{1,8},{4,2}] : Agent → Finset Good))
      (r := 1) (F := ({5,7} : Finset Good)) hn he hf
      (by static_nine_inventory) (by decide) (by decide) (by decide)
    intro i
    fin_cases i <;> norm_num [value] <;> linarith
  have disj {U V : Finset Good} (hU : U ⊆ soleCF) (hV : Disjoint soleCF V) :
      Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro g hg hgV
    exact Finset.disjoint_left.mp hV (hU hg) hgV
  have capA : SubsetPriceCap v 0 soleCF 2 (v 0 0) := by
    intro U hU hc
    by_contra! hbad
    let Y : Agent → Finset Good := ![U,{0},{1,8},{6,2}]
    have hd : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) :=
      safe_four_vector_disjoint (disj hU (by decide)) (disj hU (by decide))
        (disj hU (by decide)) (by decide) (by decide) (by decide)
    apply hNo
    apply safe_all_e_seven_of_disjoint (r := 1) hn he hf hd (by rfl)
    · intro i hi
      fin_cases i <;> (try norm_num [Y, hc] at hi) <;> norm_num [Y, hc]
    · intro i
      fin_cases i
      · exact hbad.le
      · simp [Y, value]
      · norm_num [Y, value] <;> linarith
      · norm_num [Y, value] <;> linarith
  have capB : SubsetPriceCap v 1 soleCF 2 (v 1 0) := by
    intro U hU hc
    by_contra! hbad
    let Y : Agent → Finset Good := ![{0},U,{1,8},{6,2}]
    have hd : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) :=
      safe_four_vector_disjoint (disj hU (by decide)).symm (by decide) (by decide)
        (disj hU (by decide)) (disj hU (by decide)) (by decide)
    apply hNo
    apply safe_all_e_seven_of_disjoint (r := 0) hn he hf hd (by rfl)
    · intro i hi
      fin_cases i <;> (try norm_num [Y, hc] at hi) <;> norm_num [Y, hc]
    · intro i
      fin_cases i
      · simp [Y, value]
      · exact hbad.le
      · norm_num [Y, value] <;> linarith
      · norm_num [Y, value] <;> linarith
  have capC : SubsetPriceCap v 2 soleCF 2 (v 2 1 + v 2 8) := by
    intro U hU hc
    obtain ⟨a,b,hab,hUeq⟩ := Finset.card_eq_two.mp hc
    have ha : a ∈ soleCF := hU (by simp [hUeq])
    have hb : b ∈ soleCF := hU (by simp [hUeq])
    rw [hUeq]
    fin_cases a <;> fin_cases b <;>
      (try norm_num [soleCF, value] at ha) <;> (try norm_num [soleCF, value] at hb) <;> (try norm_num [soleCF, value] at hab) <;> norm_num [soleCF, value] <;> linarith
  have capD : SubsetPriceCap v 3 soleCF 2 (v 3 6 + v 3 2) := by
    intro U hU hc
    obtain ⟨a,b,hab,hUeq⟩ := Finset.card_eq_two.mp hc
    have ha : a ∈ soleCF := hU (by simp [hUeq])
    have hb : b ∈ soleCF := hU (by simp [hUeq])
    rw [hUeq]
    fin_cases a <;> fin_cases b <;>
      (try norm_num [soleCF, value] at ha) <;> (try norm_num [soleCF, value] at hb) <;> (try norm_num [soleCF, value] at hab) <;> norm_num [soleCF, value] <;> linarith
  exact ⟨dap, daq, aGate, capA, capB, capC, capD⟩

/-- Both bare-e test rows buy all physical F triples. The retained C and D
packets pay exact F2 heads at their actual stronger receipts. -/
theorem sole_c_F_e_width_tests
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8) (pr : SoleCMixedVetoPrices v)
    (facts : SoleCMixedFacts v) (hNo : ¬ HasCompleteEFX v) :
    SubsetPriceCap v 0 soleCF 3 (v 0 0) ∧
      SubsetPriceCap v 1 soleCF 3 (v 1 0) := by
  have cE : v 2 0 ≤ value v 2 ({1,8} : Finset Good) := by
    simpa [value] using pr.c_unsafe.le
  have dE : v 3 0 ≤ value v 3 ({6,2} : Finset Good) := by
    have h1 := facts.d_a_p
    have h2 := pr.d_fee
    have h3 := pr.d_funded
    (try norm_num [value] at h2) <;> (try norm_num [value] at h3) <;> norm_num [value]
    linarith
  have disj {U V : Finset Good} (hU : U ⊆ soleCF) (hV : Disjoint soleCF V) :
      Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro g hg hgV
    exact Finset.disjoint_left.mp hV (hU hg) hgV
  constructor
  · intro U hU hc
    by_contra! hbad
    let Y : Agent → Finset Good := ![U,{0},{1,8},{6,2}]
    have hd : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) :=
      safe_four_vector_disjoint (disj hU (by decide)) (disj hU (by decide))
        (disj hU (by decide)) (by decide) (by decide) (by decide)
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (r := 1) (t := 0) hn he hf hd
      (by rfl) (by decide)
    · intro i hi
      fin_cases i <;> (try norm_num [Y, hc] at hi) <;> norm_num [Y, hc]
    · intro i
      fin_cases i
      · exact hbad.le
      · simp [Y, value]
      · exact cE
      · exact dE
    · intro i hi
      fin_cases i
      · exact False.elim (hi rfl)
      · simpa [Y, value] using subset_pair_cap_triple_heads facts.pairsB hU hc
      · simpa [Y, value] using subset_pair_cap_triple_heads facts.pairsC hU hc
      · simpa [Y, value] using subset_pair_cap_triple_heads facts.pairsD hU hc
  · intro U hU hc
    by_contra! hbad
    let Y : Agent → Finset Good := ![{0},U,{1,8},{6,2}]
    have hd : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) :=
      safe_four_vector_disjoint (disj hU (by decide)).symm (by decide) (by decide)
        (disj hU (by decide)) (disj hU (by decide)) (by decide)
    apply hNo
    apply safe_all_e_eight_of_receipt_heads (r := 0) (t := 1) hn he hf hd
      (by rfl) (by decide)
    · intro i hi
      fin_cases i <;> (try norm_num [Y, hc] at hi) <;> norm_num [Y, hc]
    · intro i
      fin_cases i
      · simp [Y, value]
      · exact hbad.le
      · exact cE
      · exact dE
    · intro i hi
      fin_cases i
      · simpa [Y, value] using subset_pair_cap_triple_heads facts.pairsA hU hc
      · exact False.elim (hi rfl)
      · simpa [Y, value] using subset_pair_cap_triple_heads facts.pairsC hU hc
      · simpa [Y, value] using subset_pair_cap_triple_heads facts.pairsD hU hc

end Pro4AllShared

