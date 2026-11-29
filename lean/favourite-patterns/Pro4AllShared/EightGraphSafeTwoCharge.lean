import Pro4AllShared.EightSafeGeometry

/-!
# A genuine charged head at the old triple root in the direct bare crossing

The paid charge is spent as a pure pair while the old pair source takes bare e.
Only the clipped receipt at the old triple root has to increase strictly.
-/
namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem complete_safe_two_direct_root_charge
    {v : Valuation} {f : Agent → ℝ} {a : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (ha : a ∈ ({1,2,3} : Finset Good))
    (hA : value v 0 (safeOld 0) < v 0 0)
    (hC : v 2 0 < v 2 4 + v 2 8)
    (hcharge : v 0 0 < value v 0 ({5,a} : Finset Good)) :
    HasCompleteEFX v := by
  classical
  let Z : Agent → Finset Good := ![{5,a},{0},{4,8},{6,7}]
  have hdis : ∀ i j, i ≠ j → Disjoint (Z i) (Z j) := by
    fin_cases a <;> simp at ha
    all_goals decide
  have hbare : Z 1 = {0} := by rfl
  have hsize : ∀ i, i ≠ (1 : Agent) → (Z i).card = 2 := by
    fin_cases a <;> simp at ha
    all_goals decide
  have hzero : v 0 0 ≤ value v 0 (Z 0) := by
    change v 0 0 ≤ value v 0 ({5,a} : Finset Good)
    exact hcharge.le
  have hone : v 1 0 ≤ value v 1 (Z 1) := by simp [Z, value]
  have htwo : v 2 0 ≤ value v 2 (Z 2) := by
    have h := hC.le
    simpa [Z, value] using h
  have hthree : Z 3 = safeOld 3 := by rfl
  have hfloor : ∀ i, f i ≤ value v i (Z i) := by
    intro i
    fin_cases i
    · exact (localFloor_below_common he hf 0).trans hzero
    · exact (localFloor_below_common he hf 1).trans hone
    · exact (localFloor_below_common he hf 2).trans htwo
    · change f 3 ≤ value v 3 (Z 3)
      rw [hthree]; exact hm.state.floor 3
  have h7 := seven_of_disjoint_pair_floors hn hf hdis hbare hsize hfloor
  apply hm.complete_of_clipped_seven hn he hf h7
  · intro i
    fin_cases i
    · change min (value v 0 (safeOld 0)) (v 0 0) ≤ min (value v 0 (Z 0)) (v 0 0)
      rw [min_eq_right hzero]; exact min_le_right _ _
    · change min (value v 1 (safeOld 1)) (v 1 0) ≤ min (value v 1 (Z 1)) (v 1 0)
      rw [min_eq_right hone]; exact min_le_right _ _
    · change min (value v 2 (safeOld 2)) (v 2 0) ≤ min (value v 2 (Z 2)) (v 2 0)
      rw [min_eq_right htwo]; exact min_le_right _ _
    · change min (value v 3 (safeOld 3)) (v 3 0) ≤ min (value v 3 (Z 3)) (v 3 0)
      rw [hthree]
  · refine ⟨0, ?_⟩
    rw [min_eq_left hA.le, min_eq_right hzero]
    exact hA

/-- In the direct bare crossing, an actual outside charge can be paid
at its strict new receipt.  An old outside pair funds either the old
triple root by strict preference, or the old pair source at e. -/
theorem complete_safe_two_direct_outside_charge
    {v : Valuation} {f : Agent → ℝ} {a : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (ha : a ∈ ({1,2,3} : Finset Good))
    (hA : value v 0 (safeOld 0) < v 0 0)
    (hC : v 2 0 < v 2 4 + v 2 8)
    (hcharge : value v 3 (safeOld 3) < value v 3 ({5,a} : Finset Good))
    (hQ : value v 0 (safeOld 0) < value v 0 (safeOld 3) ∨
      v 1 0 ≤ value v 1 (safeOld 3)) :
    HasCompleteEFX v := by
  classical
  have hDfloor := (hm.state.floor 3).trans hcharge.le
  have hCprice : v 2 0 ≤ value v 2 ({4,8} : Finset Good) := by
    simpa [value] using hC.le
  rcases hQ with hQ | hQ
  · let Z : Agent → Finset Good := ![{6,7},{0},{4,8},{5,a}]
    have hdis : ∀ i j, i ≠ j → Disjoint (Z i) (Z j) := by
      fin_cases a <;> simp at ha
      all_goals decide
    have hbare : Z 1 = {0} := rfl
    have hsize : ∀ i, i ≠ (1 : Agent) → (Z i).card = 2 := by
      fin_cases a <;> simp at ha
      all_goals decide
    have hzero : Z 0 = safeOld 3 := rfl
    have hone : value v 1 (Z 1) = v 1 0 := by simp [Z, value]
    have htwo : v 2 0 ≤ value v 2 (Z 2) := hCprice
    have hfloor : ∀ i, f i ≤ value v i (Z i) := by
      intro i
      fin_cases i
      · change f 0 ≤ value v 0 (Z 0)
        rw [hzero]; exact (hm.state.floor 0).trans hQ.le
      · change f 1 ≤ value v 1 (Z 1)
        rw [hone]; exact localFloor_below_common he hf 1
      · exact (localFloor_below_common he hf 2).trans htwo
      · exact hDfloor
    have h7 := seven_of_disjoint_pair_floors hn hf hdis hbare hsize hfloor
    apply hm.complete_of_clipped_seven hn he hf h7
    · intro i
      fin_cases i
      · change min (value v 0 (safeOld 0)) (v 0 0) ≤ min (value v 0 (Z 0)) (v 0 0)
        rw [hzero]; exact min_le_min hQ.le le_rfl
      · change min (value v 1 (safeOld 1)) (v 1 0) ≤ min (value v 1 (Z 1)) (v 1 0)
        rw [hone, min_self]; exact min_le_right _ _
      · change min (value v 2 (safeOld 2)) (v 2 0) ≤ min (value v 2 (Z 2)) (v 2 0)
        rw [min_eq_right htwo]; exact min_le_right _ _
      · exact min_le_min hcharge.le le_rfl
    · refine ⟨0, ?_⟩
      rw [hzero, min_eq_left hA.le]
      exact lt_min hQ hA
  · let Z : Agent → Finset Good := ![{0},{6,7},{4,8},{5,a}]
    have hdis : ∀ i j, i ≠ j → Disjoint (Z i) (Z j) := by
      fin_cases a <;> simp at ha
      all_goals decide
    have hbare : Z 0 = {0} := rfl
    have hsize : ∀ i, i ≠ (0 : Agent) → (Z i).card = 2 := by
      fin_cases a <;> simp at ha
      all_goals decide
    have hzero : value v 0 (Z 0) = v 0 0 := by simp [Z, value]
    have hone : v 1 0 ≤ value v 1 (Z 1) := hQ
    have htwo : v 2 0 ≤ value v 2 (Z 2) := hCprice
    have hfloor : ∀ i, f i ≤ value v i (Z i) := by
      intro i
      fin_cases i
      · change f 0 ≤ value v 0 (Z 0)
        rw [hzero]; exact localFloor_below_common he hf 0
      · exact (localFloor_below_common he hf 1).trans hone
      · exact (localFloor_below_common he hf 2).trans htwo
      · exact hDfloor
    have h7 := seven_of_disjoint_pair_floors hn hf hdis hbare hsize hfloor
    apply hm.complete_of_clipped_seven hn he hf h7
    · intro i
      fin_cases i
      · change min (value v 0 (safeOld 0)) (v 0 0) ≤ min (value v 0 (Z 0)) (v 0 0)
        rw [hzero, min_self]; exact min_le_right _ _
      · change min (value v 1 (safeOld 1)) (v 1 0) ≤ min (value v 1 (Z 1)) (v 1 0)
        rw [min_eq_right hone]; exact min_le_right _ _
      · change min (value v 2 (safeOld 2)) (v 2 0) ≤ min (value v 2 (Z 2)) (v 2 0)
        rw [min_eq_right htwo]; exact min_le_right _ _
      · exact min_le_min hcharge.le le_rfl
    · refine ⟨0, ?_⟩
      rw [hzero, min_self, min_eq_left hA.le]
      exact hA

#print axioms complete_safe_two_direct_root_charge
#print axioms complete_safe_two_direct_outside_charge

end Pro4AllShared
