import Pro4AllShared.EightSoleCFirstSplice

/-! The exact three Q-reach exits of pinned Chapter 5, used by Chapter 7.
Every exit is an actual seven or eight; D retains its original receipt
and B strictly advances below e. UNCHECKED SOURCE. -/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem sole_c_first_splice_q_guards
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (first : SoleCFirstPrices v 4 6) (hNo : ¬ HasCompleteEFX v) :
    value v 0 {6,7} ≤ value v 0 {1,2,3} ∧
      value v 1 {6,7} ≤ value v 1 {4,5} ∧
      value v 2 {6,7} < v 2 1 + v 2 8 := by
  classical
  obtain ⟨a2,a3,dfee⟩ := sole_c_first_splice_common hn he hf hm first hNo
  have n00 := hn 0 0
  have n01 := hn 0 1
  have n02 := hn 0 2
  have n03 := hn 0 3
  have n04 := hn 0 4
  have n05 := hn 0 5
  have n06 := hn 0 6
  have n07 := hn 0 7
  have n08 := hn 0 8
  have fl0 := hm.state.floor 0
  have ef0 := localFloor_below_common he hf 0
  have mx01 := first.mixed_safe 0 (by decide) 1 (by decide)
  have mx02 := first.mixed_safe 0 (by decide) 2 (by decide)
  have mx03 := first.mixed_safe 0 (by decide) 3 (by decide)
  have hd01 := hm.state.efx 0 0 1 (by decide)
  have hd02 := hm.state.efx 0 0 2 (by decide)
  have hd03 := hm.state.efx 0 0 3 (by decide)
  have n10 := hn 1 0
  have n11 := hn 1 1
  have n12 := hn 1 2
  have n13 := hn 1 3
  have n14 := hn 1 4
  have n15 := hn 1 5
  have n16 := hn 1 6
  have n17 := hn 1 7
  have n18 := hn 1 8
  have fl1 := hm.state.floor 1
  have ef1 := localFloor_below_common he hf 1
  have mx11 := first.mixed_safe 1 (by decide) 1 (by decide)
  have mx12 := first.mixed_safe 1 (by decide) 2 (by decide)
  have mx13 := first.mixed_safe 1 (by decide) 3 (by decide)
  have hd11 := hm.state.efx 1 0 1 (by decide)
  have hd12 := hm.state.efx 1 0 2 (by decide)
  have hd13 := hm.state.efx 1 0 3 (by decide)
  have n20 := hn 2 0
  have n21 := hn 2 1
  have n22 := hn 2 2
  have n23 := hn 2 3
  have n24 := hn 2 4
  have n25 := hn 2 5
  have n26 := hn 2 6
  have n27 := hn 2 7
  have n28 := hn 2 8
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
  have fl3 := hm.state.floor 3
  have ef3 := localFloor_below_common he hf 3
  have mx31 := first.mixed_safe 3 (by decide) 1 (by decide)
  have mx32 := first.mixed_safe 3 (by decide) 2 (by decide)
  have mx33 := first.mixed_safe 3 (by decide) 3 (by decide)
  have hd31 := hm.state.efx 3 0 1 (by decide)
  have hd32 := hm.state.efx 3 0 2 (by decide)
  have hd33 := hm.state.efx 3 0 3 (by decide)
  have aF := first.a_funded
  have bDef := first.b_deficient
  have cU := first.c_unsafe
  have cT := first.c_triple
  have cm3 := first.c_greatest.2
  have df := dfee
  norm_num [safeOld,value] at fl0 fl1 fl2 fl3 mx01 mx02 mx03 mx11 mx12 mx13 mx31 mx32 mx33 hd01 hd02 hd03 hd11 hd12 hd13 hd31 hd32 hd33 aF bDef cT df
  have qA : value v 0 {6,7} ≤ value v 0 {1,2,3} := by
    by_contra! hbad
    apply hNo
    apply sole_c_clipped_seven
      (Y := (![{6,7},{0},{1,8},{4,2}] : Agent → Finset Good))
      (r := 1) hn he hf hm first.b_deficient
      (by decide) (by decide) (by decide)
    · exact first.a_funded.trans hbad.le
    · simpa [value] using first.c_unsafe.le
    · simpa [value] using dfee.le
    · simpa [value] using first.b_deficient
  have qB : value v 1 {6,7} ≤ value v 1 {4,5} := by
    by_contra! hbad
    apply hNo
    apply sole_c_clipped_seven
      (Y := (![{0},{6,7},{1,8},{4,2}] : Agent → Finset Good))
      (r := 0) hn he hf hm first.b_deficient
      (by decide) (by decide) (by decide)
    · simp [value]
    · simpa [value] using first.c_unsafe.le
    · simpa [value] using dfee.le
    · exact hbad
  have qC : value v 2 {6,7} < v 2 1 + v 2 8 := by
    by_contra! hbad
    let Y : Agent → Finset Good := ![{1,8,3},{0},{6,7},{4,2}]
    have hb := hbad
    norm_num [value] at hb
    have floor : ∀ i, f i ≤ value v i (Y i) := by
      intro i
      fin_cases i <;> norm_num [Y,value] <;> linarith
    have heads : ∀ i, i ≠ (0 : Agent) →
        HeadBound v i (Y 0) (value v i (Y i)) := by
      intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        (try norm_num [Y,value] at hi) <;> (try norm_num [Y,value] at hg) <;> norm_num [Y,value] <;> linarith
    obtain ⟨x,hY⟩ := safe_eight_of_receipt_heads hn hf
      (Y := Y) (r := 1) (t := 0) (by decide) (by decide)
      (by decide) (by decide) floor heads
    apply sole_c_clipped_eight_false hm hY first.b_deficient
    · norm_num [Y,value] <;> linarith
    · norm_num [Y,value] <;> linarith
    · simpa [Y,value] using dfee.le
    · simpa [Y,value] using first.b_deficient
  exact ⟨qA,qB,qC⟩

end Pro4AllShared

