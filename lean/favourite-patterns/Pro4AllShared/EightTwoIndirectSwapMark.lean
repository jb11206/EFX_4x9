import Pro4AllShared.EightMovesSafe
import Pro4AllShared.EightSafeGeometry

/-! Retained indirect crossing: the opposite actual P mark can pay the
bare row. If its refund heads are all paid at A's new Q receipt, switch
the mark, keep the actual B crop tails, and spend D's objections. -/
namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation
set_option maxHeartbeats 3500000

theorem complete_safe_two_indirect_swap_mark
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hmix : SafeMixed v)
    (hA0 : v 0 0 ≤ value v 0 (safeOld 0))
    (hAQ : value v 0 (safeOld 0) < value v 0 ({6,7} : Finset Good))
    (hA1 : v 0 4 + v 0 1 ≤ value v 0 ({6,7} : Finset Good))
    (hA2 : v 0 4 + v 0 2 ≤ value v 0 ({6,7} : Finset Good))
    (hBx : value v 1 (safeOld 1) < value v 1 ({1,2,8} : Finset Good))
    (hCq : v 2 0 < value v 2 ({5,8} : Finset Good))
    (hCP : value v 2 (safeOld 1) ≤ v 2 0)
    (hDlow : value v 3 (safeOld 3) < v 3 0) :
    HasCompleteEFX v := by
  by_contra hNo
  have hDtail (a : Good) (ha : a ∈ ({1,2} : Finset Good)) :
      v 3 4 + v 3 a ≤ v 3 0 := by
    by_contra! hv
    let Z : Agent → Finset Good := ![{6,7},{0},{5,8},{4,a}]
    have hdis : ∀ i j, i ≠ j → Disjoint (Z i) (Z j) := by
      fin_cases a <;> norm_num at ha
      all_goals decide
    have hs : ∀ i, i ≠ 1 → (Z i).card = 2 := by
      fin_cases a <;> norm_num at ha
      all_goals decide
    apply hNo
    apply safe_all_e_seven_of_disjoint hn he hf hdis (show Z 1 = {0} from rfl) hs
    intro i
    fin_cases i
    · exact hA0.trans hAQ.le
    · simp [Z,value]
    · exact hCq.le
    · fin_cases a <;> norm_num at ha
      all_goals simpa [Z,value] using hv.le
  have hB4 := hm.pair_free_price_le_atom hn hf (by decide : (1 : Agent) ≠ 2)
    (by decide : (1 : Agent) ≠ 0) (show (4 : Good) ∈ safeOld (1 : Agent) by decide)
  have hB : value v 1 (safeOld 1) < value v 1 ({4,1,2} : Finset Good) := by
    norm_num [safeOld,value] at hBx ⊢
    linarith
  have hCp : v 2 4 ≤ v 2 8 := by
    norm_num [safeOld,value] at hCq hCP
    linarith
  have hC1 := hmix 2 1 (by decide)
  have hC2 := hmix 2 2 (by decide)
  have hD1 := hDtail 1 (by decide)
  have hD2 := hDtail 2 (by decide)
  let Y : Agent → Finset Good := ![{6,7},{4,1,2},{5,8},{0}]
  have hD : v 3 0 ≤ value v 3 (Y 3) := by simp [Y,value]
  have hfloor : ∀ i, f i ≤ value v i (Y i) := by
    intro i
    fin_cases i
    · exact (hm.state.floor 0).trans hAQ.le
    · exact (hm.state.floor 1).trans hB.le
    · exact (localFloor_below_common he hf 2).trans hCq.le
    · exact (localFloor_below_common he hf 3).trans hD
  have hheads : ∀ i, i ≠ 1 → HeadBound v i (Y 1) (value v i (Y i)) := by
    intro i hi g hg
    have hT := hm.state.efx i 0 3 (by decide)
    fin_cases i <;> norm_num at hi
    all_goals fin_cases g <;> norm_num [Y] at hg
    all_goals
      norm_num [Y,safeOld,value] at hT hAQ hA1 hA2 hCq hC1 hC2 hDlow ⊢ <;> linarith
  obtain ⟨y,hY⟩ := safe_eight_of_receipt_heads hn hf (Y := Y) (r := 3) (t := 1)
    (by decide) rfl (by decide) (by decide) hfloor hheads
  apply hm.no_clipped_progress hY
  · intro i
    fin_cases i
    · exact min_le_min hAQ.le le_rfl
    · exact min_le_min hB.le le_rfl
    · exact (min_le_right _ _).trans (le_min hCq.le le_rfl)
    · exact (min_le_right _ _).trans (le_min hD le_rfl)
  · exact ⟨3, lt_of_lt_of_le ((min_le_left _ _).trans_lt hDlow) (le_min hD le_rfl)⟩

#print axioms Pro4AllShared.complete_safe_two_indirect_swap_mark
end Pro4AllShared
