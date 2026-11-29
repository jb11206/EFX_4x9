import Pro4AllShared.EightTwoIndirectOmitted
import Pro4AllShared.EightTwoIndirectBank

/-! The A-side omitted-mark branch of the genuinely indirect old-bare
crossing. A moves from q+a to d+a, using its actual mixed d+u debt and
choosing a at least as dear as both retained T labels. B regains q and
keeps both its originally funded retained labels. -/
namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation
set_option maxHeartbeats 4000000

private theorem indirect_D_retained_q_cap
    {v : Valuation} {f : Agent → ℝ} {u : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hu : u ∈ ({2,3} : Finset Good))
    (hA : v 0 0 ≤ value v 0 ({6,7} : Finset Good))
    (hC : v 2 0 ≤ value v 2 ({4,8} : Finset Good))
    (hNo : ¬ HasCompleteEFX v) :
    v 3 5 + v 3 u ≤ v 3 0 := by
  by_contra! hbad
  let Y : Agent → Finset Good := ![{6,7},{0},{4,8},{5,u}]
  have hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) := by
    fin_cases u <;> norm_num at hu
    all_goals decide
  have hs : ∀ i, i ≠ 1 → (Y i).card = 2 := by
    fin_cases u <;> norm_num at hu
    all_goals decide
  apply hNo
  apply safe_all_e_seven_of_disjoint hn he hf hdis (show Y 1 = {0} from rfl) hs
  intro i
  fin_cases i
  · exact hA
  · simp [Y,value]
  · exact hC
  · fin_cases u <;> norm_num at hu
    all_goals simpa [Y,value] using hbad.le

theorem complete_safe_two_indirect_A_mixed_bank
    {v : Valuation} {f : Agent → ℝ} {d u : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hmix : SafeMixed v)
    (hd : d ∈ ({6,7} : Finset Good)) (hu : u ∈ ({2,3} : Finset Good))
    (hAm : ∀ c ∈ ({2,3} : Finset Good), v 0 c ≤ v 0 1)
    (hA0 : v 0 0 ≤ value v 0 (safeOld 0))
    (hAq : value v 0 (safeOld 0) < value v 0 ({5,1} : Finset Good))
    (hAoldQ : value v 0 (safeOld 0) < value v 0 ({6,7} : Finset Good))
    (hAcharge : value v 0 ({5,1} : Finset Good) < value v 0 {d,u})
    (hB : min (value v 1 (safeOld 1)) (v 1 0) ≤ value v 1 ({5,2,3} : Finset Good))
    (hC : v 2 0 < value v 2 ({4,8} : Finset Good))
    (hCbuyP : value v 2 (safeOld 1) ≤ v 2 0)
    (hDlow : value v 3 (safeOld 3) < v 3 0) :
    HasCompleteEFX v := by
  by_contra hNo
  let Y : Agent → Finset Good := ![{d,1},{5,2,3},{4,8},{0}]
  have hAt := hAm u hu
  have hA' : value v 0 ({5,1} : Finset Good) < value v 0 ({d,1} : Finset Good) := by
    fin_cases d <;> norm_num at hd
    all_goals fin_cases u <;> norm_num at hu
    all_goals norm_num [value] at hAcharge hAt ⊢ <;> linarith
  have hAold := hAq.trans hA'
  have hCq : v 2 5 ≤ v 2 8 := by
    norm_num [safeOld,value] at hCbuyP hC
    linarith
  have hD : v 3 0 ≤ value v 3 (Y 3) := by simp [Y,value]
  have hA2 := hAm 2 (by decide)
  have hA3 := hAm 3 (by decide)
  have hD2 := indirect_D_retained_q_cap hn he hf (u := 2) (by decide)
    (hA0.trans hAoldQ.le) hC.le hNo
  have hD3 := indirect_D_retained_q_cap hn he hf (u := 3) (by decide)
    (hA0.trans hAoldQ.le) hC.le hNo
  have hC2 := hmix 2 2 (by decide)
  have hC3 := hmix 2 3 (by decide)
  have hAT := hm.state.efx 0 0 1 (by decide)
  have hCT := hm.state.efx 2 0 1 (by decide)
  have hDT := hm.state.efx 3 0 1 (by decide)
  have hfloor : ∀ i, f i ≤ value v i (Y i) := by
    intro i
    fin_cases i
    · exact (hm.state.floor 0).trans hAold.le
    · exact (le_min (hm.state.floor 1) (localFloor_below_common he hf 1)).trans hB
    · exact (localFloor_below_common he hf 2).trans hC.le
    · exact (localFloor_below_common he hf 3).trans hD
  have hheads : ∀ i, i ≠ 1 → HeadBound v i (Y 1) (value v i (Y i)) := by
    intro i hi g hg
    fin_cases i <;> norm_num at hi
    all_goals fin_cases g <;> norm_num [Y] at hg
    all_goals fin_cases d <;> norm_num at hd
    all_goals
      norm_num [Y,safeOld,value] at hA' hAold hC hC2 hC3 hAT hCT hDT hDlow ⊢ <;>
      linarith
  have hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) := by
    fin_cases d <;> norm_num at hd
    all_goals decide
  have hs : ∀ i, i ≠ 3 → (Y i).card = if i = 1 then 3 else 2 := by
    fin_cases d <;> norm_num at hd
    all_goals decide
  obtain ⟨y,hY⟩ := safe_eight_of_receipt_heads hn hf hdis
    (show Y 3 = {0} from rfl) (by decide : (1 : Agent) ≠ 3) hs hfloor hheads
  apply hm.no_clipped_progress hY
  · intro i
    fin_cases i
    · exact min_le_min hAold.le le_rfl
    · exact le_min hB (min_le_right _ _)
    · exact (min_le_right _ _).trans (le_min hC.le le_rfl)
    · exact (min_le_right _ _).trans (le_min hD le_rfl)
  · exact ⟨3, lt_of_lt_of_le ((min_le_left _ _).trans_lt hDlow) (le_min hD le_rfl)⟩

private theorem indirect_omitted_bank_pair_shape {F : Finset Good}
    (hF : F ⊆ ({2,3,6,7} : Finset Good)) (h2 : F.card = 2) :
    F = {2,3} ∨ F = {6,7} ∨
      ∃ d ∈ ({6,7} : Finset Good), ∃ u ∈ ({2,3} : Finset Good), F = {d,u} := by
  obtain ⟨a,b,hab,hEq⟩ := Finset.card_eq_two.mp h2
  rw [hEq] at hF ⊢
  have ha := hF (show a ∈ ({a,b} : Finset Good) from by simp)
  have hb := hF (show b ∈ ({a,b} : Finset Good) from by simp)
  fin_cases a <;> norm_num at ha
  all_goals fin_cases b <;> norm_num at hb
  all_goals norm_num at hab
  all_goals
    first
    | exact Or.inl (by decide)
    | exact Or.inr (Or.inl (by decide))
    | exact Or.inr (Or.inr ⟨6,by decide,2,by decide,by decide⟩)
    | exact Or.inr (Or.inr ⟨6,by decide,3,by decide,by decide⟩)
    | exact Or.inr (Or.inr ⟨7,by decide,2,by decide,by decide⟩)
    | exact Or.inr (Or.inr ⟨7,by decide,3,by decide,by decide⟩)

/-- Complete genuine indirect branch when the dearest A refund mark
is the *physical* label omitted by B's actual safe crop. This theorem
does not require either A/C bank-pair caps, a second marked P debt,
an independent choice of old Q owner, or a positive pad. -/
theorem complete_safe_two_indirect_greatest_omitted
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hmix : SafeMixed v)
    (hAm : ∀ c ∈ ({2,3} : Finset Good), v 0 c ≤ v 0 1)
    (hA0 : v 0 0 ≤ value v 0 (safeOld 0))
    (hAQ : value v 0 (safeOld 0) < value v 0 ({6,7} : Finset Good))
    (hAq : value v 0 ({6,7} : Finset Good) < value v 0 ({5,1} : Finset Good))
    (hBx : value v 1 (safeOld 1) < value v 1 ({2,3,8} : Finset Good))
    (hBq : v 1 8 ≤ v 1 5)
    (hC : v 2 0 < value v 2 ({4,8} : Finset Good))
    (hCbuyP : value v 2 (safeOld 1) ≤ v 2 0)
    (hDlow : value v 3 (safeOld 3) < v 3 0) :
    HasCompleteEFX v := by
  classical
  have hA := hAQ.trans hAq
  have hW : indirectRefundBank (1 : Good) = {2,3,6,7} := by decide
  by_cases hcap : ∀ F : Finset Good, F ⊆ indirectRefundBank 1 → F.card = 2 →
      value v 0 F ≤ value v 0 {5,1} ∧ value v 2 F ≤ value v 2 {4,8}
  · exact complete_safe_two_indirect_bank_head_cap hn he hf hm
      (a := 1) (u := 2) (by decide) (by decide) hA0 hA hC.le hDlow hcap
  · push Not at hcap
    obtain ⟨F,hF,h2,hveto⟩ := hcap
    rw [hW] at hF
    by_cases hApay : value v 0 F ≤ value v 0 ({5,1} : Finset Good)
    · exact complete_safe_two_indirect_C_any_veto_omitted hn he hf hm hmix
        hF h2 (by simpa [Finset.pair_comm] using hA.le) hBx.le hC (hveto hApay) hDlow
    · have hAv := lt_of_not_ge hApay
      have hT : value v 0 ({2,3} : Finset Good) ≤ value v 0 (safeOld 0) := by
        have hh := hm.state.efx 0 0 1 (by decide)
        norm_num [safeOld,value] at hh ⊢
        exact hh
      rcases indirect_omitted_bank_pair_shape hF h2 with hh | hh | ⟨d,hd,u,hu,hE⟩
      · rw [hh] at hAv
        exact False.elim ((not_lt_of_ge (hT.trans hA.le)) hAv)
      · rw [hh] at hAv
        exact False.elim ((not_lt_of_ge hAq.le) hAv)
      · rw [hE] at hAv
        have hB' : value v 1 (safeOld 1) ≤ value v 1 ({5,2,3} : Finset Good) := by
          norm_num [safeOld,value] at hBx ⊢
          linarith
        exact complete_safe_two_indirect_A_mixed_bank hn he hf hm hmix hd hu hAm
          hA0 hA hAQ hAv ((min_le_left _ _).trans hB') hC hCbuyP hDlow

#print axioms Pro4AllShared.complete_safe_two_indirect_A_mixed_bank
#print axioms Pro4AllShared.complete_safe_two_indirect_greatest_omitted
end Pro4AllShared
