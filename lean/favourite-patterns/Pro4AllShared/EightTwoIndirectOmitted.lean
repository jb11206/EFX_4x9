import Pro4AllShared.EightSafeGeometry
import Pro4AllShared.EightGraph

/-! If the literal charged A mark is the B-omitted physical label,
the original safe B crop can be reused unchanged. Only two pair-mate
positions among {5,6,7} must finance A and C; D gets the bare favorite. -/
namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation
set_option maxHeartbeats 3500000

theorem complete_safe_two_indirect_omitted_market
    {v : Valuation} {f : Agent → ℝ} {g h : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hmix : SafeMixed v)
    (hg : g ∈ ({5,6,7} : Finset Good))
    (hh : h ∈ ({5,6,7} : Finset Good)) (hgh : g ≠ h)
    (hA : value v 0 (safeOld 0) ≤ value v 0 ({1,g} : Finset Good))
    (hB : value v 1 (safeOld 1) ≤ value v 1 ({2,3,8} : Finset Good))
    (hC : v 2 0 ≤ value v 2 ({4,h} : Finset Good))
    (hDlow : value v 3 (safeOld 3) < v 3 0) :
    HasCompleteEFX v := by
  let Y : Agent → Finset Good := ![{1,g},{2,3,8},{4,h},{0}]
  have hD : v 3 0 ≤ value v 3 (Y 3) := by simp [Y,value]
  have hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) := by
    fin_cases g <;> norm_num at hg
    all_goals fin_cases h <;> norm_num at hh
    all_goals norm_num at hgh
    all_goals decide
  have hs : ∀ i, i ≠ 3 → (Y i).card = if i = 1 then 3 else 2 := by
    fin_cases g <;> norm_num at hg
    all_goals fin_cases h <;> norm_num at hh
    all_goals decide
  have hfloor : ∀ i, f i ≤ value v i (Y i) := by
    intro i
    fin_cases i
    · exact (hm.state.floor 0).trans hA
    · exact (hm.state.floor 1).trans hB
    · exact (localFloor_below_common he hf 2).trans hC
    · exact (localFloor_below_common he hf 3).trans hD
  have hcrop : insert (8 : Good) (({1,2,3} : Finset Good).erase 1) = {2,3,8} := by decide
  have hbills (i : Agent) :
      HeadBound v i (Y 1) (value v i (safeOld i)) := by
    have hh := safe_replacement_triple_heads hm hmix (m := 1) (by decide) i
    rwa [hcrop] at hh
  have hheads : ∀ i, i ≠ 1 → HeadBound v i (Y 1) (value v i (Y i)) := by
    intro i hi
    apply headBound_mono_budget (hbills i)
    fin_cases i
    · exact hA
    · exact hB
    · simpa [safeOld,value,Y] using hC
    · exact hDlow.le.trans hD
  obtain ⟨y,hY⟩ := safe_eight_of_receipt_heads hn hf hdis
    (show Y 3 = {0} from rfl) (by decide : (1 : Agent) ≠ 3) hs hfloor hheads
  apply False.elim
  apply hm.no_clipped_progress hY
  · intro i
    fin_cases i
    · exact min_le_min hA le_rfl
    · exact min_le_min hB le_rfl
    · exact (min_le_right _ _).trans (le_min hC le_rfl)
    · exact (min_le_right _ _).trans (le_min hD le_rfl)
  · exact ⟨3, lt_of_lt_of_le ((min_le_left _ _).trans_lt hDlow) (le_min hD le_rfl)⟩

/-- Any genuine C mixed pure-bank veto provides the needed market
purchase whenever the old B crop omits the charged A mark. -/
theorem complete_safe_two_indirect_C_charge_omitted
    {v : Valuation} {f : Agent → ℝ} {d u : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hmix : SafeMixed v)
    (hd : d ∈ ({6,7} : Finset Good)) (hu : u ∈ ({2,3} : Finset Good))
    (hA : value v 0 (safeOld 0) ≤ value v 0 ({1,5} : Finset Good))
    (hB : value v 1 (safeOld 1) ≤ value v 1 ({2,3,8} : Finset Good))
    (hC : v 2 0 < value v 2 ({4,8} : Finset Good))
    (hveto : value v 2 ({4,8} : Finset Good) < value v 2 {d,u})
    (hDlow : value v 3 (safeOld 3) < v 3 0) :
    HasCompleteEFX v := by
  have hd' : d ∈ ({5,6,7} : Finset Good) := by
    exact Finset.mem_insert_of_mem hd
  apply complete_safe_two_indirect_omitted_market hn he hf hm hmix
    (g := 5) (h := d) (by decide) hd'
  · intro heq
    subst d
    exact (show (5 : Good) ∉ ({6,7} : Finset Good) by decide) hd
  · exact hA
  · exact hB
  · have hu' : u ∈ ({1,2,3} : Finset Good) := Finset.mem_insert_of_mem hu
    have hsafe := hmix 2 u hu'
    fin_cases d <;> norm_num at hd
    all_goals fin_cases u <;> norm_num at hu
    all_goals norm_num [safeOld,value] at hsafe hC hveto ⊢ <;> linarith
  · exact hDlow

/-- Exhaust every physical pair of the real bank when A's spent label
was originally omitted by B. A C veto cannot be the old Q pair (that
would form C→D→C) nor a pure T head. The mixed portal is then automatic. -/
theorem complete_safe_two_indirect_C_any_veto_omitted
    {v : Valuation} {f : Agent → ℝ} {F : Finset Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hmix : SafeMixed v)
    (hF : F ⊆ ({2,3,6,7} : Finset Good)) (h2 : F.card = 2)
    (hA : value v 0 (safeOld 0) ≤ value v 0 ({1,5} : Finset Good))
    (hB : value v 1 (safeOld 1) ≤ value v 1 ({2,3,8} : Finset Good))
    (hC : v 2 0 < value v 2 ({4,8} : Finset Good))
    (hveto : value v 2 ({4,8} : Finset Good) < value v 2 F)
    (hDlow : value v 3 (safeOld 3) < v 3 0) :
    HasCompleteEFX v := by
  have hQ : value v 2 ({6,7} : Finset Good) ≤ v 2 0 := by
    by_contra! hbad
    have hDC : StrictWholeEnvy v safeOld 3 2 := by
      simpa [StrictWholeEnvy,safeOld,value] using hDlow
    have hCD : StrictWholeEnvy v safeOld 2 3 := by
      simpa [StrictWholeEnvy,safeOld,value] using hbad
    exact hm.envy_acyclic 3 (.tail (.single hDC) hCD)
  have hT : value v 2 ({2,3} : Finset Good) ≤ v 2 0 := by
    have hh := hm.state.efx 2 0 1 (by decide)
    norm_num [safeOld,value] at hh ⊢
    exact hh
  have hshape : F = {2,3} ∨ F = {6,7} ∨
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
  rcases hshape with h | h | ⟨d,hd,u,hu,hF'⟩
  · rw [h] at hveto
    exact False.elim ((not_lt_of_ge (hT.trans hC.le)) hveto)
  · rw [h] at hveto
    exact False.elim ((not_lt_of_ge (hQ.trans hC.le)) hveto)
  · rw [hF'] at hveto
    exact complete_safe_two_indirect_C_charge_omitted hn he hf hm hmix hd hu
      hA hB hC hveto hDlow

#print axioms Pro4AllShared.complete_safe_two_indirect_omitted_market
#print axioms Pro4AllShared.complete_safe_two_indirect_C_charge_omitted
#print axioms Pro4AllShared.complete_safe_two_indirect_C_any_veto_omitted
end Pro4AllShared
