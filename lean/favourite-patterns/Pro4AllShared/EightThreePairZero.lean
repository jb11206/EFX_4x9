import Pro4AllShared.EightMovesSafe
import Pro4AllShared.EightSafeGeometry

/-! The concrete refund subroute toward the globally safe three-source circuit with
a positive path from the pair source. Normalized physical labels are those
of `safeOld`: omitted T label 1, marked pair atoms 4 and 6, actual free 8. -/
set_option maxHeartbeats 2000000

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

structure ThreePairPathPrices (v : Valuation) : Prop where
  triple_source : SeedSource v safeOld 0
  first_pair_source : SeedSource v safeOld 1
  second_pair_source : SeedSource v safeOld 3
  mixed : SafeMixed v
  first_pair_to_bare : StrictWholeEnvy v safeOld 1 2
  second_pair_crop : MarkDebt v safeOld 8 3 2 6
  triple_owner_crop : MarkDebt v safeOld 8 1 0 4
  second_pair_owner_crop : value v 3 (safeOld 3) < value v 3 {2,3,8}

theorem threePairPath_second_pair_funded
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (pr : ThreePairPathPrices v) :
    v 3 0 ≤ value v 3 (safeOld 3) := by
  by_contra! hbad
  have hed : StrictWholeEnvy v safeOld 3 2 := by
    simpa [StrictWholeEnvy, safeOld, value] using hbad
  exact hm.no_pair_debt_along_reach hn hf
    (by decide : (3 : Agent) ≠ 2) (by decide : (3 : Agent) ≠ 0)
    pr.second_pair_crop (.single hed)

theorem threePairPath_first_and_second_refund
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (pr : ThreePairPathPrices v) :
    value v 0 (safeOld 0) < value v 0 {4,1} ∧
    value v 3 (safeOld 3) < value v 3 {2,3,7} := by
  have hm1 : (1 : Good) ∈ safeOld (0 : Agent) := by decide
  have hfree1 := hm.triple_free_price_le_atom_of_safe hm1
    (triple_crop_heads_paid_of_mixed hm.state hm1 pr.mixed)
  have hfree7 := hm.pair_free_price_le_atom hn hf
    (by decide : (3 : Agent) ≠ 2) (by decide : (3 : Agent) ≠ 0)
    (show (7 : Good) ∈ safeOld (3 : Agent) from by decide)
  have ht := pr.triple_owner_crop.2.2
  have hd := pr.second_pair_owner_crop
  norm_num [safeOld, value] at ht hd ⊢
  constructor <;> linarith

/-- Any of these seven-good recuts is legitimate even when the old triple
owner was deficient: its literal receipt strictly increases, while B moves
from below the favorite to the favorite. -/
theorem threePairPath_clip_seven
    {v : Valuation} {f : Agent → ℝ} {Y : Agent → Finset Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (pr : ThreePairPathPrices v)
    (hs : ∀ i j, i ≠ j → Disjoint (Y i) (Y j))
    (hbare : Y 3 = {0}) (hsizes : ∀ i, i ≠ 3 → (Y i).card = 2)
    (hgain : value v 0 (safeOld 0) ≤ value v 0 (Y 0))
    (hpay1 : v 1 0 ≤ value v 1 (Y 1))
    (hpay2 : v 2 0 ≤ value v 2 (Y 2)) : HasCompleteEFX v := by
  have hfloor : ∀ i, f i ≤ value v i (Y i) := by
    intro i
    fin_cases i
    · exact (hm.state.floor 0).trans hgain
    · exact (localFloor_below_common he hf 1).trans hpay1
    · exact (localFloor_below_common he hf 2).trans hpay2
    · have h := localFloor_below_common he hf 3
      simpa [hbare, value] using h
  have h7 := seven_of_disjoint_pair_floors hn hf hs hbare hsizes hfloor
  have hed := pr.first_pair_to_bare
  have hb : value v 1 (safeOld 1) < v 1 0 := by
    simpa [StrictWholeEnvy, safeOld, value] using hed
  apply hm.complete_of_clipped_seven hn he hf h7
  · intro i
    fin_cases i
    · exact min_le_min hgain le_rfl
    · exact (min_le_right _ _).trans (le_min hpay1 le_rfl)
    · exact (min_le_right _ _).trans (le_min hpay2 le_rfl)
    · have hbare3 : value v 3 (Y 3) = v 3 0 := by simp [hbare, value]
      exact (min_le_right _ _).trans (le_min hbare3.symm.le le_rfl)
  · refine ⟨1, ?_⟩
    rw [min_eq_left hb.le, min_eq_right hpay1]
    exact hb

/-- A true nonzero B refund veto is spent as its actual paid pair.
This is not the whole threePairPath field: the T-side veto remains. -/
theorem threePairPath_first_pair_refund_head_cap
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (pr : ThreePairPathPrices v) (hNo : ¬ HasCompleteEFX v) :
    v 1 2 + v 1 7 ≤ v 1 0 ∧ v 1 3 + v 1 7 ≤ v 1 0 := by
  obtain ⟨ht, hd⟩ := threePairPath_first_and_second_refund hn hf hm pr
  have hr : v 2 0 < value v 2 {6,8} := by
    simpa [safeOld, value, add_comm] using pr.second_pair_crop.2.2
  constructor
  · by_contra! hbad
    apply hNo
    apply threePairPath_clip_seven hn he hf hm pr
      (Y := ![{4,1},{2,7},{6,8},{0}]) (by decide) (by decide) (by decide)
    · exact ht.le
    · norm_num [value]; linarith
    · exact hr.le
  · by_contra! hbad
    apply hNo
    apply threePairPath_clip_seven hn he hf hm pr
      (Y := ![{4,1},{3,7},{6,8},{0}]) (by decide) (by decide) (by decide)
    · exact ht.le
    · norm_num [value]; linarith
    · exact hr.le

/-- The two actual T-side head bounds suffice: B's bounds were proved by
literal seven-good splices and the old bare holder prices the real refund
strictly below the free good. -/
theorem threePairPath_complete_of_triple_refund_heads
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (pr : ThreePairPathPrices v)
    (ht2 : v 0 2 + v 0 7 ≤ value v 0 {4,1})
    (ht3 : v 0 3 + v 0 7 ≤ value v 0 {4,1}) :
    HasCompleteEFX v := by
  by_contra hNo
  obtain ⟨ht, hd⟩ := threePairPath_first_and_second_refund hn hf hm pr
  obtain ⟨hb2, hb3⟩ := threePairPath_first_pair_refund_head_cap hn he hf hm pr hNo
  have hb : value v 1 (safeOld 1) < v 1 0 := by
    simpa [StrictWholeEnvy, safeOld, value] using pr.first_pair_to_bare
  have hr : v 2 0 < value v 2 {6,8} := by
    simpa [safeOld, value, add_comm] using pr.second_pair_crop.2.2
  have hQ := le_of_not_gt (pr.second_pair_source 2)
  have hq7 : v 2 7 < v 2 8 := by
    norm_num [StrictWholeEnvy, safeOld, value] at hQ
    norm_num [value] at hr
    linarith
  have hm22 := pr.mixed 2 2 (by decide)
  have hm23 := pr.mixed 2 3 (by decide)
  have hold (i : Agent) := hm.state.efx i 0 1 (by decide)
  let Y : Agent → Finset Good := ![{4,1},{0},{6,8},{2,3,7}]
  have hstrict : ∀ i, value v i (safeOld i) < value v i (Y i) := by
    intro i
    fin_cases i
    · exact ht
    · simpa [Y, value] using hb
    · simpa [Y, safeOld, value] using hr
    · exact hd
  have hfloor : ∀ i, f i ≤ value v i (Y i) :=
    fun i => (hm.state.floor i).trans (hstrict i).le
  have hheads : ∀ i, i ≠ 3 → HeadBound v i (Y 3) (value v i (Y i)) := by
    intro i hi g hg
    have hhold := hold i
    fin_cases i <;> norm_num at hi
    all_goals fin_cases g <;> norm_num [Y] at hg
    all_goals
      norm_num [Y, safeOld, value] at hhold ht2 ht3 ht hb2 hb3 hb hr hm22 hm23 ⊢ <;>
      linarith
  obtain ⟨x, hY⟩ := safe_eight_of_receipt_heads hn hf
    (Y := Y) (r := 1) (t := 3)
    (by decide) (by decide) (by decide) (by decide) hfloor hheads
  apply hm.no_strict_receipt_improvement hY (fun i => (hstrict i).le)
  · intro i hi
    exact ((ne_of_lt (hstrict i)) hi).elim
  · exact ⟨0, hstrict 0⟩

end Pro4AllShared
