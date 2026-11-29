import Pro4AllShared.EightTwoIndirectRetainedPressure

/-! Two-triple retained recut without the A or B dual-triple price
assumptions. Give the refund triple to A and the old Q+m packet to D.
The only unresolved comparison of this endpoint is C:q+x versus p+z. -/
namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation
set_option maxHeartbeats 4500000

private theorem force_D_pair_under_AC_anchors
    {v : Valuation} {f : Agent → ℝ} {P F S : Finset Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hdis : ∀ i j, i ≠ j → Disjoint ((![P,{0},F,S] : Agent → Finset Good) i)
      ((![P,{0},F,S] : Agent → Finset Good) j))
    (hP : P.card = 2) (hF : F.card = 2) (hS : S.card = 2)
    (hA : v 0 0 ≤ value v 0 P) (hC : v 2 0 ≤ value v 2 F)
    (hDlow : value v 3 (safeOld 3) < v 3 0) (hNo : ¬ HasCompleteEFX v) :
    value v 3 S ≤ value v 3 (safeOld 3) := by
  by_contra! hD
  let Y : Agent → Finset Good := ![P,{0},F,S]
  have hb : v 1 0 ≤ value v 1 (Y 1) := by simp [Y,value]
  have hs : ∀ i, i ≠ 1 → (Y i).card = 2 := by
    intro i hi
    fin_cases i
    · exact hP
    · exact False.elim (hi rfl)
    · exact hF
    · exact hS
  have hfloor : ∀ i, f i ≤ value v i (Y i) := by
    intro i
    fin_cases i
    · exact (localFloor_below_common he hf 0).trans hA
    · exact (localFloor_below_common he hf 1).trans hb
    · exact (localFloor_below_common he hf 2).trans hC
    · exact (hm.state.floor 3).trans hD.le
  have h7 := seven_of_disjoint_pair_floors hn hf hdis (show Y 1 = {0} from rfl) hs hfloor
  apply hNo
  apply hm.complete_of_deficient_seven hn he hf h7 hDlow
  · intro i hi
    fin_cases i
    · exact hA
    · exact hb
    · exact hC
    · exact False.elim (hi rfl)
  · exact hD

theorem complete_safe_two_indirect_swapped_dual_no_A_charge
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
    (hDlow : value v 3 (safeOld 3) < v 3 0)
    (hCqx : v 2 5 + v 2 8 ≤ value v 2 ({4,2} : Finset Good)) :
    HasCompleteEFX v := by
  by_contra hNo
  obtain ⟨_,hBa,hAU,hCU,s,hs,hCs,hCZ⟩ :=
    retained_strict_refund_actual_pressure hn he hf hm hmix hNo
      hA0 hAQ hAq hAz hPA hBx hC hCP hDlow
  have hA := hAQ.trans hAq
  have hCpaid : v 2 0 ≤ value v 2 ({4,2} : Finset Good) :=
    (hC.trans (hCs.trans hCZ)).le
  have hAQe : v 0 0 ≤ value v 0 ({6,7} : Finset Good) := hA0.trans hAQ.le
  have hDqa : value v 3 ({5,1} : Finset Good) ≤ value v 3 (safeOld 3) := by
    apply force_D_pair_under_AC_anchors hn he hf hm (P := {6,7}) (F := {4,8}) (S := {5,1})
    · decide
    · decide
    · decide
    · decide
    · exact hAQe
    · exact hC.le
    · exact hDlow
    · exact hNo
  have hDqx : value v 3 ({5,8} : Finset Good) ≤ value v 3 (safeOld 3) := by
    apply force_D_pair_under_AC_anchors hn he hf hm (P := {6,7}) (F := {4,2}) (S := {5,8})
    · decide
    · decide
    · decide
    · decide
    · exact hAQe
    · exact hCpaid
    · exact hDlow
    · exact hNo
  have hBqx : value v 1 ({5,8} : Finset Good) ≤ v 1 0 := by
    by_contra! hv
    let Z : Agent → Finset Good := ![{6,7},{5,8},{4,2},{0}]
    have hdis : ∀ i j, i ≠ j → Disjoint (Z i) (Z j) := by
      decide
    have hsz : ∀ i, i ≠ 3 → (Z i).card = 2 := by
      decide
    apply hNo
    apply safe_all_e_seven_of_disjoint hn he hf hdis (show Z 3 = {0} from rfl) hsz
    intro i
    fin_cases i
    · exact hAQe
    · exact hv.le
    · exact hCpaid
    · simp [Z,value]
  let U : Finset Good := {6,7,3}
  let V : Finset Good := {5,1,8}
  let W : Finset Good := {4,2}
  have hAnew : value v 0 ({5,1} : Finset Good) ≤ value v 0 V :=
    value_mono_nonnegative hn 0 (by decide)
  have hDnew : value v 3 (safeOld 3) ≤ value v 3 U :=
    value_mono_nonnegative hn 3 (by decide)
  have hB8 := hm.pair_free_price_le_atom hn hf (by decide : (1 : Agent) ≠ 2)
    (by decide : (1 : Agent) ≠ 0) (show (5 : Good) ∈ safeOld (1 : Agent) by decide)
  have hCq : v 2 5 ≤ v 2 8 := by
    norm_num [safeOld,value] at hC hCP
    linarith
  have hC1 := hmix 2 1 (by decide)
  have hD1 := hmix 3 1 (by decide)
  have hBV : HeadBound v 1 V (v 1 0) := by
    intro g hg
    fin_cases g <;> norm_num [V] at hg
    all_goals norm_num [V,value] at hBqx hBa ⊢ <;> linarith
  have hCV : HeadBound v 2 V (value v 2 W) := by
    intro g hg
    fin_cases g <;> norm_num [V] at hg
    all_goals norm_num [V,W,safeOld,value] at hCpaid hC1 hCqx ⊢ <;> linarith
  have hDV : HeadBound v 3 V (value v 3 U) := by
    intro g hg
    fin_cases g <;> norm_num [V] at hg
    all_goals norm_num [V,U,safeOld,value] at hDqa hDqx hD1 hDnew ⊢ <;> linarith
  have hBU : HeadBound v 1 U (v 1 0) := by
    intro g hg
    by_contra! hv
    have hsub : U ⊆ indirectRefundBank 1 := by decide
    have h3 : U.card = 3 := by decide
    have hc : (U.erase g).card = 2 := by rw [Finset.card_erase_of_mem hg,h3]
    exact hNo (complete_safe_two_indirect_paid_bank_pair hn he hf hm
      (a := 1) (by decide) ((Finset.erase_subset _ _).trans hsub)
      hc hA hC.le hDlow (Or.inl hv.le))
  let Y : Agent → Finset Good := ![V,{0},W,U]
  have hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) := by decide
  apply hNo
  refine ⟨Y,?_,?_⟩
  · have hcover : ∀ g : Good, ∃ i : Agent, g ∈ Y i := by decide
    intro g
    obtain ⟨i,hi⟩ := hcover g
    exact ⟨i,hi,fun j hj => by
      by_contra hji
      exact Finset.disjoint_left.mp (hdis j i hji) hj hi⟩
  · have hbare : value v 1 (Y 1) = v 1 0 := by simp [Y,value]
    have hfloor : ∀ i, f i ≤ value v i (Y i) := by
      intro i
      fin_cases i
      · exact (hm.state.floor 0).trans (hA.le.trans hAnew)
      · exact (localFloor_below_common he hf 1).trans hbare.symm.le
      · exact (localFloor_below_common he hf 2).trans hCpaid
      · exact (hm.state.floor 3).trans hDnew
    apply literalEFX_of_disjoint_pure_heads hn hf hdis (r := 1) rfl hfloor
    intro i j hij hj
    fin_cases j
    · fin_cases i
      · exact False.elim (hij rfl)
      · exact headBound_mono_budget hBV hbare.symm.le
      · exact hCV
      · exact hDV
    · exact False.elim ((show ¬ 2 < ({0} : Finset Good).card from by decide) hj)
    · exact False.elim ((show ¬ 2 < W.card from by decide) hj)
    · fin_cases i
      · exact headBound_mono_budget hAU hAnew
      · exact headBound_mono_budget hBU hbare.symm.le
      · exact hCU
      · exact False.elim (hij rfl)


theorem complete_safe_two_indirect_swapped_dual
    {v : Valuation} {f : Agent → ℝ} {d : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hmix : SafeMixed v) (hd : d ∈ ({6,7} : Finset Good))
    (hA0 : v 0 0 ≤ value v 0 (safeOld 0))
    (hAQ : value v 0 (safeOld 0) < value v 0 ({6,7} : Finset Good))
    (hAq : value v 0 ({6,7} : Finset Good) < value v 0 ({5,1} : Finset Good))
    (hAz : v 0 2 ≤ v 0 1)
    (hAV : value v 0 ({5,1} : Finset Good) < value v 0 {d,2})
    (hPA : value v 0 (safeOld 1) ≤ value v 0 (safeOld 0))
    (hBx : value v 1 (safeOld 1) < value v 1 ({1,2,8} : Finset Good))
    (hC : v 2 0 < value v 2 ({4,8} : Finset Good))
    (hCP : value v 2 (safeOld 1) ≤ v 2 0)
    (hDlow : value v 3 (safeOld 3) < v 3 0)
    (hCqx : v 2 5 + v 2 8 ≤ value v 2 ({4,2} : Finset Good)) :
    HasCompleteEFX v :=
  complete_safe_two_indirect_swapped_dual_no_A_charge hn he hf hm hmix
    hA0 hAQ hAq hAz hPA hBx hC hCP hDlow hCqx

#print axioms Pro4AllShared.complete_safe_two_indirect_swapped_dual_no_A_charge
#print axioms Pro4AllShared.complete_safe_two_indirect_swapped_dual
end Pro4AllShared
