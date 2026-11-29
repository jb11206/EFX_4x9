import Pro22TwoClans.ScalarThreeOneHardSoleSetup
import Pro22TwoClans.ScalarThreeOneHardCrossBudgets

/-! Forced original and mixed-small invoices for the hard sole-veto
disjoint recuts. UNCHECKED pending the pinned Lean replay. -/

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : HardSoleContext w B base low lower X)

include h

theorem HardSoleContext.permute_originals
    (e : Equiv.Perm (Fin 5)) (he3 : e 3 = 3) (he4 : e 4 = 4) :
    HardSoleContext w B base (fun k => low (e k)) lower X := by
  refine ⟨h.old.permute_originals e he3 he4,?_,?_,?_,h.graph⟩
  · simpa [price,he4] using h.hardC
  · simpa [price,he4] using h.hardD
  · intro i hi
    simpa [price,he4] using h.soleD i hi

theorem HardSoleContext.permute_small_guard
    (e : Equiv.Perm (Fin 5)) (he3 : e 3 = 3) (he4 : e 4 = 4) (i : Agent) (cash : ℝ)
    (hg : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), price w base low i 0 {3,a} ≤ cash) :
    ∀ a ∈ ({0,1,2} : Finset (Fin 5)),
      price w base (fun k => low (e k)) i 0 {3,a} ≤ cash := by
  intro a ha
  have ha3 : a ≠ 3 := by fin_cases a <;> simp_all
  have ha4 : a ≠ 4 := by fin_cases a <;> simp_all
  have h3 : e a ≠ 3 := fun hh => ha3 (e.injective (hh.trans he3.symm))
  have hm : e a ∈ ({0,1,2} : Finset (Fin 5)) := by
    have h4 : e a ≠ 4 := fun hh => ha4 (e.injective (hh.trans he4.symm))
    have hh : e a = 0 ∨ e a = 1 ∨ e a = 2 := by omega
    simpa using hh
  simpa [price,ha3,ha3.symm,h3,h3.symm,he3] using hg (e a) hm

theorem HardSoleContext.row_prices (i : Agent) :
    (0 ≤ w i (base 0)) ∧ (0 ≤ w i (base 1)) ∧
    (0 ≤ w i (base 2)) ∧ (0 ≤ w i (base 3)) ∧
    (0 ≤ w i (low 0)) ∧ (0 ≤ w i (low 1)) ∧ (0 ≤ w i (low 2)) ∧
    (0 ≤ w i (low 3)) ∧ (0 ≤ w i (low 4)) ∧
    price w base low i 0 {0,1,2} ≤ price w base low i i (threeOneTails i) ∧
    price w base low i 1 {3} ≤ price w base low i i (threeOneTails i) ∧
    (i ≠ 1 → w i (base 2) ≤ price w base low i i (threeOneTails i)) ∧
    (i ≠ 0 → w i (base 3) ≤ price w base low i i (threeOneTails i)) ∧
    (i ≠ 2 → price w base low i 0 {4} ≤ price w base low i i (threeOneTails i)) ∧
    (i ≠ 0 → price w base low i 1 {4} ≤ price w base low i i (threeOneTails i)) ∧
    (i ≠ 3 → price w base low i 0 {3} ≤ price w base low i i (threeOneTails i)) ∧
    (i ≠ 1 → price w base low i 1 {0} ≤ price w base low i i (threeOneTails i)) ∧
    (i ≠ 1 → price w base low i 1 {1} ≤ price w base low i i (threeOneTails i)) ∧
    (i ≠ 1 → price w base low i 1 {2} ≤ price w base low i i (threeOneTails i)) ∧
    (i = 0 → price w base low i 0 {0,1,2} < w i (base 3)) ∧
    (i = 1 → price w base low i 1 {3} < w i (base 2)) ∧
    (i = 0 → price w base low i 0 {0,1,2} < price w base low i 1 {4}) ∧
    (i = 2 → w i (base 2) < price w base low i 0 {4}) ∧
    (i = 0 → w i (base 0) < w i (base 1)) ∧
    (i = 2 → w i (base 1) < w i (base 0)) ∧
    (i = 0 → w i (low 0) < w i (low 4)) ∧
    (i = 0 → w i (low 1) < w i (low 4)) ∧
    (i = 0 → w i (low 2) < w i (low 4)) ∧
    (i = 0 → w i (low 3) < w i (low 4)) ∧
    (i = 2 → w i (low 0) + w i (low 1) + w i (low 2) < w i (low 4)) ∧
    (i = 2 → w i (low 3) < w i (low 4)) ∧
    (i = 1 → w i (low 4) ≤ w i (low 3)) := by
  refine ⟨h.old.nonnegative i _,h.old.nonnegative i _,h.old.nonnegative i _,
    h.old.nonnegative i _,h.old.nonnegative i _,h.old.nonnegative i _,
    h.old.nonnegative i _,h.old.nonnegative i _,h.old.nonnegative i _,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [h.receipt,threeOneTails] using h.old.source_budget i 0 (Or.inl rfl)
  · simpa [h.receipt,threeOneTails] using h.old.source_budget i 1 (Or.inr rfl)
  · intro hi
    simpa [h.receipt,h.old.old_price,threeOneTails,price] using h.old_budget i 2 (by simp [hi])
  · intro hi
    simpa [h.receipt,h.old.old_price,threeOneTails,price] using h.old_budget i 3 (by simp [hi])
  · intro hi
    simpa [h.receipt] using h.C_free i hi
  · intro hi
    simpa [h.receipt] using h.soleD i hi
  · intro hi
    simpa [h.receipt] using h.plain_C i hi
  · intro hi
    simpa [h.receipt] using h.D_original i hi 0 (by decide)
  · intro hi
    simpa [h.receipt] using h.D_original i hi 1 (by decide)
  · intro hi
    simpa [h.receipt] using h.D_original i hi 2 (by decide)
  · rintro rfl; exact h.S_gain
  · rintro rfl; exact h.T_gain
  · rintro rfl; simpa [h.receipt,threeOneTails] using h.hardD
  · rintro rfl; simpa [h.receipt,threeOneTails,price] using h.hardC
  · rintro rfl; exact h.D_gt_C_S
  · rintro rfl; exact h.C_gt_D_I
  · rintro rfl; exact h.free_gt_original_S 0 (by decide)
  · rintro rfl; exact h.free_gt_original_S 1 (by decide)
  · rintro rfl; exact h.free_gt_original_S 2 (by decide)
  · rintro rfl; exact h.free_gt_t_S
  · rintro rfl
    have hh := h.free_gt_original_sum_I
    simp [Finset.sum_insert,add_assoc] at hh ⊢
    exact hh
  · rintro rfl; exact h.free_gt_t_I
  · rintro rfl; exact h.old.simple_pad_ge_free

theorem HardSoleContext.force_small_C
    (hJ : price w base low 3 0 {3} ≤ value w 3 (X 3))
    (i : Agent) (hi : i = 1 ∨ i = 2) (a : Fin 5)
    (ha : a ∈ ({0,1,2} : Finset (Fin 5))) :
    price w base low i 0 {3,a} ≤ value w i (X i) := by
  by_contra! hbad
  have ha3 : a ≠ 3 := by fin_cases a <;> simp_all
  have ha4 : a ≠ 4 := by fin_cases a <;> simp_all
  have hheads : OldPaidHeads w X (packet base low 0 {3,a}) := by
    intro r
    apply h.old.two_heads r 0 3 a ha3.symm _ (value_nonnegative w h.old.nonnegative r _)
    · by_cases hr : r = 3
      · simpa [hr] using hJ
      · exact h.plain_C r hr
    · exact h.old.source_subpacket r 0 (Or.inl rfl) {a} (by simp [threeOneTails,ha])
  have hr : Relation.ReflTransGen (StrictWholeEnvy w X) 1 i := by
    rcases hi with rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact h.T_reaches_I
  obtain ⟨hi0,e,hei,he0,hother⟩ := h.old.cross_T_root i hr
  exact h.old.no_old_paid_turnover_gain i 0 hi0 e hei he0 {3,a} {4}
    (by simp [Finset.disjoint_left,ha4]) (by simp [ha3.symm])
    hheads (h.old.simple_heads 1 (Or.inr rfl) 4)
    hbad.le h.hardD.le (Or.inr h.hardD) hother

end

/-- Expand only already-proved linear invoices.  `linarith` afterwards
constructs a proof term; no external solver result is trusted. -/
macro "hard_sole_prices " h:term " at " i:term : tactic =>
  `(tactic| rcases ($h).row_prices $i with
    ⟨hsn0,hsn1,hsn2,hsn3,hsl0,hsl1,hsl2,hsl3,hsl4,
      hsC,hsD,hsF,hsG,hsCv,hsDv,hsCt,hsDa,hsDb,hsDc,
      hsSG,hsTF,hsSE,hsIC,hsCD,hsDC,hsv0,hsv1,hsv2,hsv3,hsvA,hsvt,hstv⟩)

end Pro22TwoClans
