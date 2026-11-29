import Pro4AllShared.EightSoleCGeneralSafe

/-!
# Exact first splice at sole unsafe C

Both native-bank orientations use the pinned actual pair spends and
literal C-fee repair. D may be below e: every move retains D's old receipt,
and the genuine gain at the deficient B is compared by clipped value.
                 
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

structure SoleCFirstPrices (v : Valuation) (k d : Good) : Prop where
  a_funded : v 0 0 ≤ value v 0 {1,2,3}
  a_debt : value v 0 {1,2,3} < v 0 k + v 0 8
  b_deficient : value v 1 {4,5} < v 1 0
  c_unsafe : v 2 0 < v 2 1 + v 2 8
  c_triple : value v 2 {1,2,3} ≤ v 2 0
  c_greatest : v 2 2 ≤ v 2 1 ∧ v 2 3 ≤ v 2 1
  mixed_safe : ∀ i, i ≠ (2 : Agent) → ∀ m ∈ ({1,2,3} : Finset Good),
    v i m + v i 8 ≤ value v i (safeOld i)
  d_bank : value v 3 {6,7} ≤ value v 3 {d,7}
  d_order : v 3 3 ≤ v 3 2

theorem sole_c_clipped_eight_false
    {v : Valuation} {f : Agent → ℝ} {Y : Agent → Finset Good}
    {r t : Agent} {x : Good}
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hY : LocalEight v 0 f Y r t x)
    (hBdef : value v 1 {4,5} < v 1 0)
    (hA : v 0 0 ≤ value v 0 (Y 0))
    (hC : v 2 0 ≤ value v 2 (Y 2))
    (hD : value v 3 {6,7} ≤ value v 3 (Y 3))
    (hBgain : value v 1 {4,5} < value v 1 (Y 1)) : False := by
  apply hm.no_clipped_progress hY
  · intro i
    fin_cases i
    · exact (min_le_right _ _).trans (le_min hA le_rfl)
    · exact min_le_min hBgain.le le_rfl
    · exact (min_le_right _ _).trans (le_min hC le_rfl)
    · exact min_le_min hD le_rfl
  · refine ⟨1, ?_⟩
    change min (value v 1 {4,5}) (v 1 0) < min (value v 1 (Y 1)) (v 1 0)
    rw [min_eq_left hBdef.le]
    exact lt_min hBgain hBdef

theorem sole_c_first_splice_common
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (pr : SoleCFirstPrices v 4 6) (hNo : ¬ HasCompleteEFX v) :
    v 0 2 < v 0 8 ∧ v 0 3 < v 0 8 ∧
      value v 3 {6,7} < v 3 4 + v 3 2 := by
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
  have fl1 := hm.state.floor 1
  have ef1 := localFloor_below_common he hf 1
  have mx11 := pr.mixed_safe 1 (by decide) 1 (by decide)
  have mx12 := pr.mixed_safe 1 (by decide) 2 (by decide)
  have mx13 := pr.mixed_safe 1 (by decide) 3 (by decide)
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
  have mx31 := pr.mixed_safe 3 (by decide) 1 (by decide)
  have mx32 := pr.mixed_safe 3 (by decide) 2 (by decide)
  have mx33 := pr.mixed_safe 3 (by decide) 3 (by decide)
  have hd31 := hm.state.efx 3 0 1 (by decide)
  have hd32 := hm.state.efx 3 0 2 (by decide)
  have hd33 := hm.state.efx 3 0 3 (by decide)
  have aF := pr.a_funded
  have aDebt := pr.a_debt
  have bDef := pr.b_deficient
  have cNative := pr.c_unsafe
  have cT := pr.c_triple
  have cmr := pr.c_greatest.1
  have cms := pr.c_greatest.2
  have dBank := pr.d_bank
  have dOrder := pr.d_order
  norm_num [safeOld, value] at fl0 fl1 fl2 fl3 aF aDebt bDef cT dBank mx01 mx02 mx03 mx11 mx12 mx13 mx31 mx32 mx33 hd11 hd12 hd13 hd31 hd32 hd33
  have a2 : v 0 2 < v 0 8 := by
    by_contra! hbad
    apply hNo
    apply sole_c_clipped_seven
      (Y := (![{4,2},{0},{1,8},{6,7}] : Agent → Finset Good))
      (r := 1) hn he hf hm pr.b_deficient (by decide) (by decide) (by decide)
    · norm_num [value] <;> linarith
    · simpa [value] using pr.c_unsafe.le
    · exact pr.d_bank
    · simpa [value] using pr.b_deficient
  have a3 : v 0 3 < v 0 8 := by
    by_contra! hbad
    apply hNo
    apply sole_c_clipped_seven
      (Y := (![{4,3},{0},{1,8},{6,7}] : Agent → Finset Good))
      (r := 1) hn he hf hm pr.b_deficient (by decide) (by decide) (by decide)
    · norm_num [value] <;> linarith
    · simpa [value] using pr.c_unsafe.le
    · exact pr.d_bank
    · simpa [value] using pr.b_deficient
  have b2 : v 1 4 + v 1 2 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply sole_c_clipped_seven
      (Y := (![{0},{4,2},{1,8},{6,7}] : Agent → Finset Good))
      (r := 0) hn he hf hm pr.b_deficient (by decide) (by decide) (by decide)
    · simp [value]
    · simpa [value] using pr.c_unsafe.le
    · exact pr.d_bank
    · norm_num [value] <;> linarith
  have b3 : v 1 4 + v 1 3 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply sole_c_clipped_seven
      (Y := (![{0},{4,3},{1,8},{6,7}] : Agent → Finset Good))
      (r := 0) hn he hf hm pr.b_deficient (by decide) (by decide) (by decide)
    · simp [value]
    · simpa [value] using pr.c_unsafe.le
    · exact pr.d_bank
    · norm_num [value] <;> linarith
  have c2 : v 2 4 + v 2 2 ≤ v 2 1 + v 2 8 := by
    by_contra! hbad
    let Y : Agent → Finset Good := ![{1,8,3},{0},{4,2},{6,7}]
    have floor : ∀ i, f i ≤ value v i (Y i) := by
      intro i
      fin_cases i <;> norm_num [Y, value] <;> linarith
    have heads : ∀ i, i ≠ (0 : Agent) →
        HeadBound v i (Y 0) (value v i (Y i)) := by
      intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        (try norm_num [Y, value] at hi) <;> (try norm_num [Y, value] at hg) <;> norm_num [Y, value] <;> linarith
    obtain ⟨x,hY⟩ := safe_eight_of_receipt_heads hn hf (Y := Y) (r := 1) (t := 0)
      (by decide) (by decide) (by decide) (by decide) floor heads
    apply sole_c_clipped_eight_false hm hY pr.b_deficient
    · norm_num [Y, value] <;> linarith
    · norm_num [Y, value] <;> linarith
    · exact pr.d_bank
    · simpa [Y, value] using pr.b_deficient
  have c3 : v 2 4 + v 2 3 ≤ v 2 1 + v 2 8 := by
    by_contra! hbad
    let Y : Agent → Finset Good := ![{1,8,2},{0},{4,3},{6,7}]
    have floor : ∀ i, f i ≤ value v i (Y i) := by
      intro i
      fin_cases i <;> norm_num [Y, value] <;> linarith
    have heads : ∀ i, i ≠ (0 : Agent) →
        HeadBound v i (Y 0) (value v i (Y i)) := by
      intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        (try norm_num [Y, value] at hi) <;> (try norm_num [Y, value] at hg) <;> norm_num [Y, value] <;> linarith
    obtain ⟨x,hY⟩ := safe_eight_of_receipt_heads hn hf (Y := Y) (r := 1) (t := 0)
      (by decide) (by decide) (by decide) (by decide) floor heads
    apply sole_c_clipped_eight_false hm hY pr.b_deficient
    · norm_num [Y, value] <;> linarith
    · norm_num [Y, value] <;> linarith
    · exact pr.d_bank
    · simpa [Y, value] using pr.b_deficient
  refine ⟨a2,a3,?_⟩
  by_contra! hbad
  norm_num [value] at hbad
  let Y : Agent → Finset Good := ![{4,2,3},{0},{1,8},{6,7}]
  have floor : ∀ i, f i ≤ value v i (Y i) := by
    intro i
    fin_cases i <;> norm_num [Y, value] <;> linarith
  have heads : ∀ i, i ≠ (0 : Agent) →
      HeadBound v i (Y 0) (value v i (Y i)) := by
    intro i hi g hg
    fin_cases i <;> fin_cases g <;>
      (try norm_num [Y, value] at hi) <;> (try norm_num [Y, value] at hg) <;> norm_num [Y, value] <;> linarith
  obtain ⟨x,hY⟩ := safe_eight_of_receipt_heads hn hf (Y := Y) (r := 1) (t := 0)
    (by decide) (by decide) (by decide) (by decide) floor heads
  apply sole_c_clipped_eight_false hm hY pr.b_deficient
  · norm_num [Y, value] <;> linarith
  · simpa [Y, value] using pr.c_unsafe.le
  · exact pr.d_bank
  · simpa [Y, value] using pr.b_deficient

theorem sole_c_first_splice_other
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (pr : SoleCFirstPrices v 6 4) (hNo : ¬ HasCompleteEFX v) :
    v 0 2 < v 0 8 ∧ v 0 3 < v 0 8 ∧
      value v 3 {4,7} < v 3 6 + v 3 2 := by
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
  have fl1 := hm.state.floor 1
  have ef1 := localFloor_below_common he hf 1
  have mx11 := pr.mixed_safe 1 (by decide) 1 (by decide)
  have mx12 := pr.mixed_safe 1 (by decide) 2 (by decide)
  have mx13 := pr.mixed_safe 1 (by decide) 3 (by decide)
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
  have mx31 := pr.mixed_safe 3 (by decide) 1 (by decide)
  have mx32 := pr.mixed_safe 3 (by decide) 2 (by decide)
  have mx33 := pr.mixed_safe 3 (by decide) 3 (by decide)
  have hd31 := hm.state.efx 3 0 1 (by decide)
  have hd32 := hm.state.efx 3 0 2 (by decide)
  have hd33 := hm.state.efx 3 0 3 (by decide)
  have aF := pr.a_funded
  have aDebt := pr.a_debt
  have bDef := pr.b_deficient
  have cNative := pr.c_unsafe
  have cT := pr.c_triple
  have cmr := pr.c_greatest.1
  have cms := pr.c_greatest.2
  have dBank := pr.d_bank
  have dOrder := pr.d_order
  norm_num [safeOld, value] at fl0 fl1 fl2 fl3 aF aDebt bDef cT dBank mx01 mx02 mx03 mx11 mx12 mx13 mx31 mx32 mx33 hd11 hd12 hd13 hd31 hd32 hd33
  have a2 : v 0 2 < v 0 8 := by
    by_contra! hbad
    apply hNo
    apply sole_c_clipped_seven
      (Y := (![{6,2},{0},{1,8},{4,7}] : Agent → Finset Good))
      (r := 1) hn he hf hm pr.b_deficient (by decide) (by decide) (by decide)
    · norm_num [value] <;> linarith
    · simpa [value] using pr.c_unsafe.le
    · exact pr.d_bank
    · simpa [value] using pr.b_deficient
  have a3 : v 0 3 < v 0 8 := by
    by_contra! hbad
    apply hNo
    apply sole_c_clipped_seven
      (Y := (![{6,3},{0},{1,8},{4,7}] : Agent → Finset Good))
      (r := 1) hn he hf hm pr.b_deficient (by decide) (by decide) (by decide)
    · norm_num [value] <;> linarith
    · simpa [value] using pr.c_unsafe.le
    · exact pr.d_bank
    · simpa [value] using pr.b_deficient
  have b2 : v 1 6 + v 1 2 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply sole_c_clipped_seven
      (Y := (![{0},{6,2},{1,8},{4,7}] : Agent → Finset Good))
      (r := 0) hn he hf hm pr.b_deficient (by decide) (by decide) (by decide)
    · simp [value]
    · simpa [value] using pr.c_unsafe.le
    · exact pr.d_bank
    · norm_num [value] <;> linarith
  have b3 : v 1 6 + v 1 3 ≤ v 1 0 := by
    by_contra! hbad
    apply hNo
    apply sole_c_clipped_seven
      (Y := (![{0},{6,3},{1,8},{4,7}] : Agent → Finset Good))
      (r := 0) hn he hf hm pr.b_deficient (by decide) (by decide) (by decide)
    · simp [value]
    · simpa [value] using pr.c_unsafe.le
    · exact pr.d_bank
    · norm_num [value] <;> linarith
  have c2 : v 2 6 + v 2 2 ≤ v 2 1 + v 2 8 := by
    by_contra! hbad
    let Y : Agent → Finset Good := ![{1,8,3},{0},{6,2},{4,7}]
    have floor : ∀ i, f i ≤ value v i (Y i) := by
      intro i
      fin_cases i <;> norm_num [Y, value] <;> linarith
    have heads : ∀ i, i ≠ (0 : Agent) →
        HeadBound v i (Y 0) (value v i (Y i)) := by
      intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        (try norm_num [Y, value] at hi) <;> (try norm_num [Y, value] at hg) <;> norm_num [Y, value] <;> linarith
    obtain ⟨x,hY⟩ := safe_eight_of_receipt_heads hn hf (Y := Y) (r := 1) (t := 0)
      (by decide) (by decide) (by decide) (by decide) floor heads
    apply sole_c_clipped_eight_false hm hY pr.b_deficient
    · norm_num [Y, value] <;> linarith
    · norm_num [Y, value] <;> linarith
    · exact pr.d_bank
    · simpa [Y, value] using pr.b_deficient
  have c3 : v 2 6 + v 2 3 ≤ v 2 1 + v 2 8 := by
    by_contra! hbad
    let Y : Agent → Finset Good := ![{1,8,2},{0},{6,3},{4,7}]
    have floor : ∀ i, f i ≤ value v i (Y i) := by
      intro i
      fin_cases i <;> norm_num [Y, value] <;> linarith
    have heads : ∀ i, i ≠ (0 : Agent) →
        HeadBound v i (Y 0) (value v i (Y i)) := by
      intro i hi g hg
      fin_cases i <;> fin_cases g <;>
        (try norm_num [Y, value] at hi) <;> (try norm_num [Y, value] at hg) <;> norm_num [Y, value] <;> linarith
    obtain ⟨x,hY⟩ := safe_eight_of_receipt_heads hn hf (Y := Y) (r := 1) (t := 0)
      (by decide) (by decide) (by decide) (by decide) floor heads
    apply sole_c_clipped_eight_false hm hY pr.b_deficient
    · norm_num [Y, value] <;> linarith
    · norm_num [Y, value] <;> linarith
    · exact pr.d_bank
    · simpa [Y, value] using pr.b_deficient
  refine ⟨a2,a3,?_⟩
  by_contra! hbad
  norm_num [value] at hbad
  let Y : Agent → Finset Good := ![{6,2,3},{0},{1,8},{4,7}]
  have floor : ∀ i, f i ≤ value v i (Y i) := by
    intro i
    fin_cases i <;> norm_num [Y, value] <;> linarith
  have heads : ∀ i, i ≠ (0 : Agent) →
      HeadBound v i (Y 0) (value v i (Y i)) := by
    intro i hi g hg
    fin_cases i <;> fin_cases g <;>
      (try norm_num [Y, value] at hi) <;> (try norm_num [Y, value] at hg) <;> norm_num [Y, value] <;> linarith
  obtain ⟨x,hY⟩ := safe_eight_of_receipt_heads hn hf (Y := Y) (r := 1) (t := 0)
    (by decide) (by decide) (by decide) (by decide) floor heads
  apply sole_c_clipped_eight_false hm hY pr.b_deficient
  · norm_num [Y, value] <;> linarith
  · simpa [Y, value] using pr.c_unsafe.le
  · exact pr.d_bank
  · simpa [Y, value] using pr.b_deficient

end Pro4AllShared

