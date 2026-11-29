import Pro4AllShared.EightSafeGeometry

/-!
# Charge the actual refund head at the new bare-favourite holder

The rows are physically relabelled as in safeOld. E was sent the bare
favourite along the T path (or retained it); K is the path terminal.
A seven-state gives E its actual refund head, B bare e, K its true
marked spend, and W the old outside pair. Either a deficient old clip
strictly rises or all four new receipts fund e.  The only uncaptured
external refund veto is at the receiver of the old outside pair.
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem complete_safe_two_new_bare_charge
    {v : Valuation} {f : Agent → ℝ} {a : Good} {E K W : Agent}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (ha : a ∈ ({1,2,3} : Finset Good))
    (hBE : (1 : Agent) ≠ E) (hBK : (1 : Agent) ≠ K) (hBW : (1 : Agent) ≠ W)
    (hEK : E ≠ K) (hEW : E ≠ W) (hKW : K ≠ W)
    (hE : v E 0 < value v E ({5,a} : Finset Good))
    (hK : value v K (safeOld K) < value v K ({4,8} : Finset Good))
    (hW : value v W (safeOld W) ≤ value v W ({6,7} : Finset Good))
    (hcredit : value v E (safeOld E) < v E 0 ∨
      value v W (safeOld W) < value v W ({6,7} : Finset Good)) :
    HasCompleteEFX v := by
  classical
  let Y := fourRoleAllocation 1 E K ({0} : Finset Good) {5,a} {4,8} {6,7}
  have hYB : Y 1 = {0} := by simp [Y, fourRoleAllocation]
  have hYE : Y E = {5,a} := by simp [Y, fourRoleAllocation, hBE.symm]
  have hYK : Y K = {4,8} := by simp [Y, fourRoleAllocation, hBK.symm, hEK.symm]
  have hYW : Y W = {6,7} := by
    simp [Y, fourRoleAllocation, hBW.symm, hEW.symm, hKW.symm]
  have hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) := by
    apply fourRoleAllocation_disjoint hBE hBK hBW hEK hEW hKW
    all_goals fin_cases a <;> simp at ha
    all_goals decide
  have hcover := four_rows_cover 1 E K W hBE hBK hBW hEK hEW hKW
  have hsz : ∀ i, i ≠ (1 : Agent) → (Y i).card = 2 := by
    intro i hi
    rcases hcover i with h | h | h | h
    · exact False.elim (hi h)
    · subst i
      rw [hYE]
      fin_cases a <;> simp at ha
      all_goals decide
    · subst i
      rw [hYK]
      decide
    · subst i
      rw [hYW]
      decide
  have hBp : value v 1 (Y 1) = v 1 0 := by simp [hYB, value]
  have hEp : v E 0 < value v E (Y E) := by rwa [hYE]
  have hKp : value v K (safeOld K) < value v K (Y K) := by rwa [hYK]
  have hWp : value v W (safeOld W) ≤ value v W (Y W) := by rwa [hYW]
  have hfloor : ∀ i, f i ≤ value v i (Y i) := by
    intro i
    rcases hcover i with hi | hi | hi | hi
    · subst i
      rw [hBp]
      exact localFloor_below_common he hf 1
    · subst i
      exact (localFloor_below_common he hf E).trans hEp.le
    · subst i
      exact (hm.state.floor K).trans hKp.le
    · subst i
      exact (hm.state.floor W).trans hWp
  have h7 := seven_of_disjoint_pair_floors hn hf hdis hYB hsz hfloor
  have hclips : ∀ i, min (value v i (safeOld i)) (v i 0) ≤
      min (value v i (Y i)) (v i 0) := by
    intro i
    rcases hcover i with hi | hi | hi | hi
    · subst i
      rw [hBp, min_self]
      exact min_le_right _ _
    · subst i
      rw [min_eq_right hEp.le]
      exact min_le_right _ _
    · subst i
      exact min_le_min hKp.le le_rfl
    · subst i
      exact min_le_min hWp le_rfl
  by_cases hgain : ∃ i, min (value v i (safeOld i)) (v i 0) <
      min (value v i (Y i)) (v i 0)
  · exact hm.complete_of_clipped_seven hn he hf h7 hclips hgain
  have not_gain (i : Agent) (hpay : value v i (safeOld i) < value v i (Y i)) :
      v i 0 ≤ value v i (Y i) := by
    by_contra! hbelow
    exact hgain ⟨i, (min_le_left _ _).trans_lt
      (by simpa only [min_eq_left hbelow.le] using hpay)⟩
  have hWstrict : value v W (safeOld W) < value v W (Y W) := by
    rcases hcredit with hEbelow | hWgain
    · apply False.elim
      apply hgain
      refine ⟨E, ?_⟩
      rw [min_eq_left hEbelow.le, min_eq_right hEp.le]
      exact hEbelow
    · rwa [hYW]
  apply all_e_seven_complete hn he h7
  intro i
  rcases hcover i with hi | hi | hi | hi
  · subst i
    exact hBp.ge
  · subst i
    exact hEp.le
  · subst i
    exact not_gain K hKp
  · subst i
    exact not_gain W hWstrict

#print axioms complete_safe_two_new_bare_charge

end Pro4AllShared
