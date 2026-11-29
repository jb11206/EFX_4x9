import Pro22TwoClans.ScalarThreeOneSolePaidJIncompatibleMarkets

/-! Exact physical deletion receipts used by both incompatible G-head
quotes. The free tail and original remainder are not interchangeable. -/
set_option maxHeartbeats 1500000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

section
variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : SolePaidJIncompatibleContext w B base low lower X)
include h

def solePaidL (p : Fin 5) : Finset (Fin 5) := {3,0,p}

theorem SolePaidJIncompatibleContext.raw_old_J : value w 3 (X 3) = w 3 (base 3) := by
  simp [h.old.old_price,threeOneTails,price]

theorem SolePaidJIncompatibleContext.T_F : value w 1 (X 1) ≤ w 1 (base 2) :=
  h.j.sole.nh.disjoint.T_gain.le

theorem SolePaidJIncompatibleContext.T_raw_G : w 1 (base 3) ≤ w 1 (base 2) := by
  have hp := h.j.sole.nh.disjoint.old_budget 1 3 (by decide)
  exact (by simpa [h.old.old_price,threeOneTails,price] using hp.trans h.T_F)

theorem SolePaidJIncompatibleContext.padded_core (i c : Agent) (a : Fin 5) :
    w i (base c) ≤ price w base low i c {a} := by
  simp only [price,Finset.sum_singleton]
  linarith [h.old.nonnegative i (low a)]

theorem SolePaidJIncompatibleContext.receipt_L_J (p : Fin 5) :
    value w 3 (X 3) ≤ price w base low 3 0 (solePaidL p) := by
  rw [h.raw_old_J]
  exact h.j.offender_J.le.trans
    (h.old.price_mono 3 0 (Finset.insert_subset_iff.mpr ⟨by simp [solePaidL],by simp [solePaidL]⟩))

theorem SolePaidJIncompatibleContext.head_Lc_old
    (i : Agent) (hi : i ≠ 3) (k : Fin 5) (hk : k ∈ solePaidL 2) :
    price w base low i 0 ((solePaidL 2).erase k) ≤ value w i (X i) := by
  rcases (show k = 3 ∨ k = 0 ∨ k = 2 by simpa [solePaidL] using hk) with rfl|rfl|rfl
  · exact h.old.source_subpacket i 0 (Or.inl rfl) {0,2} (by decide)
  · exact h.j.sole.small_C i hi 2 (by decide)
  · exact h.j.sole.small_C i hi 0 (by decide)

theorem SolePaidJIncompatibleContext.head_Lv_S (k : Fin 5) (hk : k ∈ solePaidL 4) :
    price w base low 0 0 ((solePaidL 4).erase k) ≤ value w 0 (X 0) := by
  rcases (show k = 3 ∨ k = 0 ∨ k = 4 by simpa [solePaidL] using hk) with rfl|rfl|rfl
  · have hh := h.j.sole.nh.first_left 0 (Or.inl rfl) 0 (by decide)
    change price w base low 0 0 {0,4} ≤ value w 0 (X 0)
    simpa [price,add_comm] using hh
  · have hh := h.j.sole.small_C 0 (by decide) 1 (by decide)
    apply le_trans ?_ hh
    change price w base low 0 0 {3,4} ≤ price w base low 0 0 {3,1}
    have hp := h.free_le_witness_S
    simp [price]; linarith
  · exact h.j.sole.small_C 0 (by decide) 0 (by decide)

theorem SolePaidJIncompatibleContext.head_Lv_T
    (hT : price w base low 1 0 {3,4} ≤ w 1 (base 2)) (k : Fin 5) (hk : k ∈ solePaidL 4) :
    price w base low 1 0 ((solePaidL 4).erase k) ≤ w 1 (base 2) := by
  rcases (show k = 3 ∨ k = 0 ∨ k = 4 by simpa [solePaidL] using hk) with rfl|rfl|rfl
  · have hvt := h.old.simple_pad_ge_free
    have hsmall := h.j.sole.small_C 1 (by decide) 0 (by decide)
    have hbefore : price w base low 1 0 {0,4} ≤ price w base low 1 0 {3,0} := by
      simp [price]; linarith
    exact hbefore.trans (hsmall.trans h.T_F)
  · exact hT
  · exact (h.j.sole.small_C 1 (by decide) 0 (by decide)).trans h.T_F

theorem SolePaidJIncompatibleContext.head_Lc_at_U_J (k : Fin 5) (hk : k ∈ solePaidL 2) :
    price w base low 3 0 ((solePaidL 2).erase k) ≤ price w base low 3 0 {3,0} := by
  have gainU : value w 3 (X 3) ≤ price w base low 3 0 {3,0} := by
    rw [h.raw_old_J]; exact h.j.offender_J.le
  rcases (show k = 3 ∨ k = 0 ∨ k = 2 by simpa [solePaidL] using hk) with rfl|rfl|rfl
  · exact (h.old.source_subpacket 3 0 (Or.inl rfl) {0,2} (by decide)).trans gainU
  · change price w base low 3 0 {3,2} ≤ price w base low 3 0 {3,0}
    have hm := h.j.maximum_J 2 (by decide)
    simp [price]; linarith
  · rfl

theorem SolePaidJIncompatibleContext.head_Lv_at_U_J (hvc : w 3 (low 4) ≤ w 3 (low 2))
    (k : Fin 5) (hk : k ∈ solePaidL 4) :
    price w base low 3 0 ((solePaidL 4).erase k) ≤ price w base low 3 0 {3,0} := by
  rcases (show k = 3 ∨ k = 0 ∨ k = 4 by simpa [solePaidL] using hk) with rfl|rfl|rfl
  · change price w base low 3 0 {0,4} ≤ price w base low 3 0 {3,0}
    have hp := h.j.J_pad_above_remainders
    simp [price]; linarith [h.old.nonnegative 3 (low 1)]
  · change price w base low 3 0 {3,4} ≤ price w base low 3 0 {3,0}
    have hm := h.j.maximum_J 2 (by decide)
    simp [price]; linarith
  · rfl

end
end Pro22TwoClans
