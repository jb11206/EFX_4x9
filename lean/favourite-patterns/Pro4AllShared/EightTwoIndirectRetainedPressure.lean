import Pro4AllShared.EightTwoIndirectCSpareTwo
import Pro4AllShared.EightMovesSafe

/-! Genuine retained A-charge router. If the original omitted label m
could cause an A charge, cash it while B keeps both originally funded
T labels. Thus A cannot block Q+m. D's deficient physical pad then
forces a C mixed charge using m, and the real unused retained label z
forces the stronger C:p+z purchase. No A-only retained residue remains. -/
namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation
set_option maxHeartbeats 4500000

theorem retained_strict_refund_actual_pressure
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hmix : SafeMixed v) (hNo : ¬ HasCompleteEFX v)
    (hA0 : v 0 0 ≤ value v 0 (safeOld 0))
    (hAQ : value v 0 (safeOld 0) < value v 0 ({6,7} : Finset Good))
    (hAq : value v 0 ({6,7} : Finset Good) < value v 0 ({5,1} : Finset Good))
    (hAz : v 0 2 ≤ v 0 1)
    (hPA : value v 0 (safeOld 1) ≤ value v 0 (safeOld 0))
    (hBx : value v 1 (safeOld 1) < value v 1 ({1,2,8} : Finset Good))
    (hC : v 2 0 < value v 2 ({4,8} : Finset Good))
    (hCP : value v 2 (safeOld 1) ≤ v 2 0)
    (hDlow : value v 3 (safeOld 3) < v 3 0) :
    v 1 0 ≤ value v 1 ({4,8,2} : Finset Good) ∧
    value v 1 ({5,1} : Finset Good) < v 1 0 ∧
    HeadBound v 0 ({6,7,3} : Finset Good) (value v 0 {5,1}) ∧
    HeadBound v 2 ({6,7,3} : Finset Good) (value v 2 {4,2}) ∧
    ∃ s ∈ ({6,7} : Finset Good),
      value v 2 ({4,8} : Finset Good) < value v 2 {s,3} ∧
      value v 2 ({s,3} : Finset Good) < value v 2 {4,2} := by
  have hA := hAQ.trans hAq
  have hB0 : v 1 0 ≤ value v 1 (safeOld 1) := by
    by_contra! hh
    exact hNo (complete_safe_two_indirect_bare_B hn he hf hm (a := 1)
      (by decide) hA hC.le hh.le)
  have hBa : value v 1 ({5,1} : Finset Good) < v 1 0 := by
    by_contra! hv
    let Z : Agent → Finset Good := ![{6,7},{5,1},{4,8},{0}]
    have hdis : ∀ i j, i ≠ j → Disjoint (Z i) (Z j) := by
      decide
    have hs : ∀ i, i ≠ 3 → (Z i).card = 2 := by
      decide
    apply hNo
    apply safe_all_e_seven_of_disjoint hn he hf hdis (show Z 3 = {0} from rfl) hs
    intro i
    fin_cases i
    · exact hA0.trans hAQ.le
    · exact hv
    · exact hC.le
    · simp [Z,value]
  have hB : v 1 0 ≤ value v 1 ({4,8,2} : Finset Good) := by
    norm_num [safeOld,value] at hB0 hBx hBa ⊢
    linarith
  refine ⟨hB,hBa,?_⟩
  have hBq := hm.pair_free_price_le_atom hn hf (by decide : (1 : Agent) ≠ 2)
    (by decide : (1 : Agent) ≠ 0) (show (5 : Good) ∈ safeOld (1 : Agent) by decide)
  have hBreal : value v 1 (safeOld 1) < value v 1 ({5,1,2} : Finset Good) := by
    norm_num [safeOld,value] at hBx ⊢
    linarith
  have hCq : v 2 5 ≤ v 2 8 := by
    norm_num [safeOld,value] at hC hCP
    linarith
  have hDq (u : Good) (hu : u ∈ ({1,2} : Finset Good)) : v 3 5 + v 3 u ≤ v 3 0 := by
    by_contra! hv
    let Z : Agent → Finset Good := ![{6,7},{0},{4,8},{5,u}]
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
    · exact hC.le
    · fin_cases u <;> norm_num at hu
      all_goals simpa [Z,value] using hv.le
  have hA_m (s : Good) (hs : s ∈ ({6,7} : Finset Good)) :
      value v 0 ({s,3} : Finset Good) ≤ value v 0 {5,1} := by
    by_contra! hv
    let Z : Agent → Finset Good := ![{s,3},{5,1,2},{4,8},{0}]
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
    have hD1 := hDq 1 (by decide)
    have hD2 := hDq 2 (by decide)
    have hN3 := hn 0 3
    have hfloor : ∀ i, f i ≤ value v i (Z i) := by
      intro i
      fin_cases i
      · exact (hm.state.floor 0).trans hAZ.le
      · exact (hm.state.floor 1).trans hBreal.le
      · exact (localFloor_below_common he hf 2).trans hC.le
      · exact (localFloor_below_common he hf 3).trans hD
    have hheads : ∀ i, i ≠ 1 → HeadBound v i (Z 1) (value v i (Z i)) := by
      intro i hi g hg
      have hT := hm.state.efx i 0 3 (by decide)
      fin_cases i <;> norm_num at hi
      all_goals fin_cases g <;> norm_num [Z] at hg
      all_goals fin_cases s <;> norm_num at hs
      all_goals
        norm_num [Z,safeOld,value] at hT hA hAZ hv hC hCT1 hCT2 hDlow ⊢ <;>
        linarith
    obtain ⟨y,hZ⟩ := safe_eight_of_receipt_heads hn hf hdis
      (show Z 3 = {0} from rfl) (by decide : (1 : Agent) ≠ 3) hsz hfloor hheads
    apply hm.no_clipped_progress hZ
    · intro i
      fin_cases i
      · exact min_le_min hAZ.le le_rfl
      · exact min_le_min hBreal.le le_rfl
      · exact (min_le_right _ _).trans (le_min hC.le le_rfl)
      · exact (min_le_right _ _).trans (le_min hD le_rfl)
    · exact ⟨3, lt_of_lt_of_le ((min_le_left _ _).trans_lt hDlow) (le_min hD le_rfl)⟩
  have hAU : HeadBound v 0 ({3,6,7} : Finset Good) (value v 0 {5,1}) := by
    have h6 := hA_m 6 (by decide)
    have h7 := hA_m 7 (by decide)
    intro g hg
    fin_cases g <;> norm_num at hg
    all_goals norm_num [value] at h6 h7 hAq ⊢ <;> linarith
  have hEg : ({3,6,7} : Finset Good) = {6,7,3} := by decide
  refine ⟨hEg ▸ hAU,?_⟩
  have hCv : ¬ HeadBound v 2 ({3,6,7} : Finset Good) (value v 2 {4,8}) := by
    intro hCU
    exact hNo (complete_safe_two_indirect_bank_pad_heads hn he hf hm
      (a := 1) (u := 3) (by decide) (by decide) hA0 hA hC.le hDlow hAU hCU)
  change ¬ ∀ g ∈ ({3,6,7} : Finset Good),
    value v 2 (({3,6,7} : Finset Good).erase g) ≤ value v 2 {4,8} at hCv
  push Not at hCv
  obtain ⟨g,hg,hv⟩ := hCv
  have hCQ : value v 2 ({6,7} : Finset Good) ≤ v 2 0 := by
    by_contra! hh
    have hDC : StrictWholeEnvy v safeOld 3 2 := by
      simpa [StrictWholeEnvy,safeOld,value] using hDlow
    have hCD : StrictWholeEnvy v safeOld 2 3 := by
      simpa [StrictWholeEnvy,safeOld,value] using hh
    exact hm.envy_acyclic 3 (.tail (.single hDC) hCD)
  have hreal : ∃ s ∈ ({6,7} : Finset Good),
      value v 2 ({4,8} : Finset Good) < value v 2 {s,3} := by
    fin_cases g <;> norm_num at hg
    · exact False.elim ((not_lt_of_ge (hCQ.trans hC.le)) (by
        simpa [value] using hv))
    · exact ⟨7, by decide, by norm_num [value] at hv ⊢; linarith⟩
    · exact ⟨6, by decide, by norm_num [value] at hv ⊢; linarith⟩
  have hForce (s : Good) (hs : s ∈ ({6,7} : Finset Good))
      (hS : value v 2 ({4,8} : Finset Good) < value v 2 {s,3}) :
      value v 2 ({s,3} : Finset Good) < value v 2 {4,2} := by
    by_contra! hCshort
    have hF : ({s,3} : Finset Good) ⊆ indirectRefundBank 1 := by
      fin_cases s <;> norm_num at hs
      all_goals decide
    have h2 : ({s,3} : Finset Good).card = 2 := by
      fin_cases s <;> norm_num at hs
      all_goals decide
    have h2F : (2 : Good) ∉ ({s,3} : Finset Good) := by
      fin_cases s <;> norm_num at hs
      all_goals decide
    have hAx := hm.triple_free_price_le_atom_of_safe (a := 2) (by decide)
      (triple_crop_heads_paid_of_mixed hm.state (a := 2) (by decide) hmix)
    exact hNo (complete_safe_two_indirect_C_charged_pad_spare_two hn he hf hm hmix
      hF h2 h2F hA0 hA hPA hAx hC.le hS (by simpa [value] using hCshort)
      ((min_le_right _ _).trans hB) hDlow)
  obtain ⟨s,hs,hS⟩ := hreal
  have hCNew := hS.trans (hForce s hs hS)
  have hmixed (t : Good) (ht : t ∈ ({6,7} : Finset Good)) :
      value v 2 ({t,3} : Finset Good) ≤ value v 2 {4,2} := by
    by_cases ht' : value v 2 ({4,8} : Finset Good) < value v 2 {t,3}
    · exact (hForce t ht ht').le
    · exact (le_of_not_gt ht').trans hCNew.le
  have hCU : HeadBound v 2 ({6,7,3} : Finset Good) (value v 2 {4,2}) := by
    have h6 := hmixed 6 (by decide)
    have h7 := hmixed 7 (by decide)
    intro g hg
    fin_cases g <;> norm_num at hg
    all_goals norm_num [value] at h6 h7 hCQ hC hCNew ⊢ <;> linarith
  exact ⟨hCU,s,hs,hS,hForce s hs hS⟩


theorem retained_A_charge_forces_omitted_C_charge
    {v : Valuation} {f : Agent → ℝ} {d : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hmix : SafeMixed v) (hNo : ¬ HasCompleteEFX v)
    (hd : d ∈ ({6,7} : Finset Good))
    (hA0 : v 0 0 ≤ value v 0 (safeOld 0))
    (hAQ : value v 0 (safeOld 0) < value v 0 ({6,7} : Finset Good))
    (hAq : value v 0 ({6,7} : Finset Good) < value v 0 ({5,1} : Finset Good))
    (hAz : v 0 2 ≤ v 0 1)
    (hAV : value v 0 ({5,1} : Finset Good) < value v 0 {d,2})
    (hPA : value v 0 (safeOld 1) ≤ value v 0 (safeOld 0))
    (hBx : value v 1 (safeOld 1) < value v 1 ({1,2,8} : Finset Good))
    (hC : v 2 0 < value v 2 ({4,8} : Finset Good))
    (hCP : value v 2 (safeOld 1) ≤ v 2 0)
    (hDlow : value v 3 (safeOld 3) < v 3 0) :
    v 1 0 ≤ value v 1 ({4,8,2} : Finset Good) ∧
    value v 1 ({5,1} : Finset Good) < v 1 0 ∧
    HeadBound v 0 ({6,7,3} : Finset Good) (value v 0 {5,1}) ∧
    HeadBound v 2 ({6,7,3} : Finset Good) (value v 2 {4,2}) ∧
    ∃ s ∈ ({6,7} : Finset Good),
      value v 2 ({4,8} : Finset Good) < value v 2 {s,3} ∧
      value v 2 ({s,3} : Finset Good) < value v 2 {4,2} :=
  retained_strict_refund_actual_pressure hn he hf hm hmix hNo
    hA0 hAQ hAq hAz hPA hBx hC hCP hDlow

#print axioms Pro4AllShared.retained_strict_refund_actual_pressure
#print axioms Pro4AllShared.retained_A_charge_forces_omitted_C_charge
end Pro4AllShared
