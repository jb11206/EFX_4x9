import Pro22TwoClans.ScalarThreeOneHardCrossBudgets

/-! Two exact old I bounds, moved verbatim out of the historical
hard-crossed-unpaid terminal. The live two-clan guarded path uses them
without importing the historical continuation excluded by the two-clan native-price bound. -/
namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : HardCrossContext w B base low lower X)

include h
theorem HardCrossContext.original_le_free_I
    (a : Fin 5) (ha : a ∈ ({0,1,2} : Finset (Fin 5))) :
    w 2 (low a) ≤ w 2 (low 4) := by
  have haSum : w 2 (low a) ≤ ∑ k ∈ ({0,1,2} : Finset (Fin 5)), w 2 (low k) :=
    Finset.single_le_sum (fun k _ => h.old.nonnegative 2 (low k)) ha
  exact haSum.trans h.free_gt_original_sum_I.le

theorem HardCrossContext.D_le_C_old_I : w 2 (base 1) ≤ value w 2 (X 0) := by
  have hd := h.C_gt_D_I
  have n0 := h.old.nonnegative 2 (low 0)
  have n1 := h.old.nonnegative 2 (low 1)
  have n2 := h.old.nonnegative 2 (low 2)
  rw [h.old.old_price]
  simp only [threeOneTails,Matrix.cons_val_zero]
  simp [price]
  linarith

end

end Pro22TwoClans
