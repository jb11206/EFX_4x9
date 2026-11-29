import Pro4AllShared.EightTwoIndirectSwappedDual
import Pro4AllShared.EightTwoIndirectSwapMark

/-! The genuine retained strict refund case. If the original C mark has the
low alternate price, use the checked two-triple recut. Otherwise switch
marks and prove A's new actual head cap by an omitted-tail spend.
No hypothesis on whether the two Q markers agree is needed. -/
namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation
set_option maxHeartbeats 5000000

theorem complete_safe_two_indirect_retained_refund
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hmix : SafeMixed v)
    (hA0 : v 0 0 ≤ value v 0 (safeOld 0))
    (hAQ : value v 0 (safeOld 0) < value v 0 ({6,7} : Finset Good))
    (hAq : value v 0 ({6,7} : Finset Good) < value v 0 ({5,1} : Finset Good))
    (hAz : v 0 2 ≤ v 0 1)
    (hPA : value v 0 (safeOld 1) ≤ value v 0 (safeOld 0))
    (hBx : value v 1 (safeOld 1) < value v 1 ({1,2,8} : Finset Good))
    (hC : v 2 0 < value v 2 ({4,8} : Finset Good))
    (hCP : value v 2 (safeOld 1) ≤ v 2 0)
    (hDlow : value v 3 (safeOld 3) < v 3 0) :
    HasCompleteEFX v := by
  by_contra hNo
  by_cases hCalt : v 2 5 + v 2 8 ≤ value v 2 ({4,2} : Finset Good)
  · exact hNo (complete_safe_two_indirect_swapped_dual_no_A_charge hn he hf hm hmix
      hA0 hAQ hAq hAz hPA hBx hC hCP hDlow hCalt)
  obtain ⟨_,_,_,hCU,s,hs,hCs,hCZ⟩ :=
    retained_strict_refund_actual_pressure hn he hf hm hmix hNo
      hA0 hAQ hAq hAz hPA hBx hC hCP hDlow
  have hCalt' : value v 2 ({4,2} : Finset Good) < value v 2 ({5,8} : Finset Good) := by
    norm_num [value] at hCalt ⊢
    exact hCalt
  have hCq := (hC.trans (hCs.trans hCZ)).trans hCalt'
  have hAp : value v 0 ({6,7} : Finset Good) < value v 0 ({4,1} : Finset Good) := by
    by_contra! hv
    have hA1 : v 0 4 + v 0 1 ≤ value v 0 ({6,7} : Finset Good) := by
      simpa [value] using hv
    have hA2 : v 0 4 + v 0 2 ≤ value v 0 ({6,7} : Finset Good) := by linarith
    exact hNo (complete_safe_two_indirect_swap_mark hn he hf hm hmix
      hA0 hAQ hA1 hA2 hBx hCq hCP hDlow)
  have hA := hAQ.trans hAp
  have hBq := hm.pair_free_price_le_atom hn hf (by decide : (1 : Agent) ≠ 2)
    (by decide : (1 : Agent) ≠ 0) (show (4 : Good) ∈ safeOld (1 : Agent) by decide)
  have hBreal : value v 1 (safeOld 1) < value v 1 ({4,1,2} : Finset Good) := by
    norm_num [safeOld,value] at hBx ⊢
    linarith
  have hCp : v 2 4 ≤ v 2 8 := by
    norm_num [safeOld,value] at hCq hCP
    linarith
  have hDp (u : Good) (hu : u ∈ ({1,2} : Finset Good)) : v 3 4 + v 3 u ≤ v 3 0 := by
    by_contra! hv
    let Z : Agent → Finset Good := ![{6,7},{0},{5,8},{4,u}]
    have hdis : ∀ i j, i ≠ j → Disjoint (Z i) (Z j) := by
      fin_cases u <;> norm_num at hu
      all_goals decide
    have hs : ∀ i, i ≠ 1 → (Z i).card = 2 := by
      fin_cases u <;> norm_num at hu
      all_goals decide
    apply hNo
    apply safe_all_e_seven_of_disjoint hn he hf hdis (show Z 1 = {0} from rfl) hs
    intro i
    fin_cases i
    · exact hA0.trans hAQ.le
    · simp [Z,value]
    · exact hCq.le
    · fin_cases u <;> norm_num at hu
      all_goals simpa [Z,value] using hv.le
  have hA_m (s : Good) (hs : s ∈ ({6,7} : Finset Good)) :
      value v 0 ({s,3} : Finset Good) ≤ value v 0 {4,1} := by
    by_contra! hv
    let Z : Agent → Finset Good := ![{s,3},{4,1,2},{5,8},{0}]
    have hdis : ∀ i j, i ≠ j → Disjoint (Z i) (Z j) := by
      fin_cases s <;> norm_num at hs
      all_goals decide
    have hsz : ∀ i, i ≠ 3 → (Z i).card = if i = 1 then 3 else 2 := by
      fin_cases s <;> norm_num at hs
      all_goals decide
    have hD : v 3 0 ≤ value v 3 (Z 3) := by simp [Z,value]
    have hAZ := hA.trans hv
    have hCT1 := hmix 2 1 (by decide)
    have hCT2 := hmix 2 2 (by decide)
    have hD1 := hDp 1 (by decide)
    have hD2 := hDp 2 (by decide)
    have hN3 := hn 0 3
    have hfloor : ∀ i, f i ≤ value v i (Z i) := by
      intro i
      fin_cases i
      · exact (hm.state.floor 0).trans hAZ.le
      · exact (hm.state.floor 1).trans hBreal.le
      · exact (localFloor_below_common he hf 2).trans hCq.le
      · exact (localFloor_below_common he hf 3).trans hD
    have hheads : ∀ i, i ≠ 1 → HeadBound v i (Z 1) (value v i (Z i)) := by
      intro i hi g hg
      have hT := hm.state.efx i 0 3 (by decide)
      fin_cases i <;> norm_num at hi
      all_goals fin_cases g <;> norm_num [Z] at hg
      all_goals fin_cases s <;> norm_num at hs
      all_goals
        norm_num [Z,safeOld,value] at hT hA hAZ hv hCq hCT1 hCT2 hDlow ⊢ <;>
        linarith
    obtain ⟨y,hZ⟩ := safe_eight_of_receipt_heads hn hf hdis
      (show Z 3 = {0} from rfl) (by decide : (1 : Agent) ≠ 3) hsz hfloor hheads
    apply hm.no_clipped_progress hZ
    · intro i
      fin_cases i
      · exact min_le_min hAZ.le le_rfl
      · exact min_le_min hBreal.le le_rfl
      · exact (min_le_right _ _).trans (le_min hCq.le le_rfl)
      · exact (min_le_right _ _).trans (le_min hD le_rfl)
    · exact ⟨3, lt_of_lt_of_le ((min_le_left _ _).trans_lt hDlow) (le_min hD le_rfl)⟩
  let U : Finset Good := {6,7,3}
  let Y : Agent → Finset Good := ![{4,1},{0},{5,8},U]
  have hAU : HeadBound v 0 U (value v 0 {4,1}) := by
    have h6 := hA_m 6 (by decide)
    have h7 := hA_m 7 (by decide)
    intro g hg
    fin_cases g <;> norm_num [U] at hg
    all_goals norm_num [U,value] at h6 h7 hAp ⊢ <;> linarith
  have hDU : value v 3 (safeOld 3) ≤ value v 3 U :=
    value_mono_nonnegative hn 3 (by decide)
  have hDcard : (safeOld (3 : Agent)).card < U.card := by decide
  have hD : f 3 ≤ value v 3 U := (hm.state.floor 3).trans hDU
  have hbare : v 1 0 ≤ value v 1 (Y 1) := by simp [Y,value]
  have hAnew : v 0 0 ≤ value v 0 {4,1} := hA0.trans hA.le
  have hfloor : ∀ i, f i ≤ value v i (Y i) := by
    intro i
    fin_cases i
    · exact (localFloor_below_common he hf 0).trans hAnew
    · exact (localFloor_below_common he hf 1).trans hbare
    · exact (localFloor_below_common he hf 2).trans hCq.le
    · exact hD
  have hheads : ∀ i, i ≠ 3 → HeadBound v i (Y 3) (value v i (Y i)) := by
    intro i hi
    fin_cases i
    · exact hAU
    · intro g hg
      change g ∈ U at hg
      have hsub : U ⊆ indirectRefundBank 1 := by decide
      have hcard : U.card = 3 := by decide
      have hheadcard : (U.erase g).card = 2 := by rw [Finset.card_erase_of_mem hg,hcard]
      apply le_trans _ hbare
      by_contra! hv
      exact hNo (complete_safe_two_indirect_paid_bank_pair hn he hf hm
        (a := 1) (by decide) ((Finset.erase_subset _ _).trans hsub)
        hheadcard (hAQ.trans hAq) hC.le hDlow (Or.inl hv.le))
    · exact headBound_mono_budget hCU hCalt'.le
    · exact False.elim (hi rfl)
  obtain ⟨y,hY⟩ := safe_eight_of_receipt_heads hn hf (Y := Y) (r := 1) (t := 3)
    (by decide) rfl (by decide) (by decide) hfloor hheads
  apply hm.no_deficient_pad_with_other_rows_funded hY hDlow hDU
  · intro i hi
    fin_cases i
    · exact hAnew
    · exact hbare
    · exact hCq.le
    · exact False.elim (hi rfl)
  · exact hDcard

#print axioms Pro4AllShared.complete_safe_two_indirect_retained_refund
end Pro4AllShared
