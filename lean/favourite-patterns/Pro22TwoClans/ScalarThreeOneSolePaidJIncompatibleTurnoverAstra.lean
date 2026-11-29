import Pro22TwoClans.ScalarThreeOneSolePaidJIncompatibleSetup
import Pro22TwoClans.ScalarThreeOneSolePaidJMarketTurnoverAstra

/-! Two incompatible-J markets reuse literal packet acceptance rather
than enumerating all rows and all price combinations. -/

set_option maxHeartbeats 2100000
namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

section
variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : SolePaidJIncompatibleContext w B base low lower X)
include h

private theorem C_head_old (i : Agent) (a : Fin 5) (ha : a ∈ ({3,0} : Finset (Fin 5))) :
    price w base low i 0 (({3,0} : Finset (Fin 5)).erase a) ≤ value w i (X i) := by
  rcases (show a = 3 ∨ a = 0 by simpa using ha) with rfl|rfl
  · exact h.old.source_subpacket i 0 (Or.inl rfl) {0} (by decide)
  · exact h.j.sole.plain_C i

private theorem J_old : value w 3 (X 3) = w 3 (base 3) := by
  simp [h.old.old_price,threeOneTails,price]

private theorem J_U_gain : value w 3 (X 3) ≤ price w base low 3 0 {3,0} := by
  rw [J_old h]; exact h.j.offender_J.le

private theorem T_F_gain : value w 1 (X 1) ≤ price w base low 1 2 ∅ := by
  simpa [price] using h.j.sole.nh.disjoint.T_gain.le

private theorem T_G_old : w 1 (base 3) ≤ value w 1 (X 1) := by
  have hp := h.j.sole.nh.disjoint.old_budget 1 3 (by decide)
  simpa [h.old.old_price,threeOneTails,price] using hp

private theorem pad_gain (i c : Agent) (a : Fin 5) :
    w i (base c) ≤ price w base low i c {a} := by
  simp only [price,Finset.sum_singleton]
  linarith [h.old.nonnegative i (low a)]

private theorem head_cert (i r : Agent) (D G : Finset (Fin 5))
    (hD : ∀ a ∈ D, price w base low i 1 (D.erase a) ≤
      price w base low i ((![1,2,3,0] : Agent → Agent) r)
        ((![D,∅,G,{3,0}] : Agent → Finset (Fin 5)) r))
    (hG : ∀ a ∈ G, price w base low i 3 (G.erase a) ≤
      price w base low i ((![1,2,3,0] : Agent → Agent) r)
        ((![D,∅,G,{3,0}] : Agent → Finset (Fin 5)) r))
    (hC : ∀ a ∈ ({3,0} : Finset (Fin 5)),
      price w base low i 0 (({3,0} : Finset (Fin 5)).erase a) ≤
      price w base low i ((![1,2,3,0] : Agent → Agent) r)
        ((![D,∅,G,{3,0}] : Agent → Finset (Fin 5)) r)) :
    SolePaidReceiptSafe w base low ![1,2,3,0] ![D,∅,G,{3,0}] i r := by
  intro j a ha
  fin_cases j
  · exact hD a ha
  · simpa using ha
  · exact hG a ha
  · exact hC a ha

theorem SolePaidJIncompatibleContext.complete_weak_S
    (hS : price w base low 0 1 {1} ≤ price w base low 0 3 {4}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let D : Finset (Fin 5) := {1,2}
  let G : Finset (Fin 5) := {4}
  have gS : value w 0 (X 0) ≤ w 0 (base 3) := h.j.sole.nh.disjoint.S_gain.le
  have hD0 : w 0 (base 3) ≤ price w base low 0 1 D :=
    h.fails.le.trans (h.old.price_mono 0 1 (by decide))
  have hD2 : price w base low 0 1 {2} ≤ w 0 (base 3) :=
    (h.omitted_D_left 2 (Or.inr rfl) 0 (Or.inl rfl)).trans gS
  have headDT (a : Fin 5) (ha : a ∈ D) :
      price w base low 1 1 (D.erase a) ≤ value w 1 (X 1) := by
    rcases (show a = 1 ∨ a = 2 by simpa [D] using ha) with rfl|rfl
    · exact h.j.D_remainder_right 2 (Or.inr rfl) 1 (Or.inl rfl)
    · exact h.j.D_remainder_right 1 (Or.inl rfl) 1 (Or.inl rfl)
  have headDJ (a : Fin 5) (ha : a ∈ D) :
      price w base low 3 1 (D.erase a) ≤ value w 3 (X 3) := by
    rw [J_old h]
    rcases (show a = 1 ∨ a = 2 by simpa [D] using ha) with rfl|rfl
    · exact h.j.D_remainder_J 2 (Or.inr rfl)
    · exact h.j.D_remainder_J 1 (Or.inl rfl)
  refine h.j.three_packet_turnover_astra ![1,2,3,0] (by decide) ![D,∅,G,{3,0}]
    (by decide) (by decide) rfl ?_ ?_ ?_ ?_ ?_
  · apply head_cert h 0 0 D G
    · intro a _; exact h.old.price_mono 0 1 (Finset.erase_subset _ _)
    · intro a ha; have he : a = 4 := by simpa [G] using ha
      subst a; simpa [G,price] using hD0
    · intro a ha; exact (C_head_old h 0 a ha).trans (gS.trans hD0)
  · apply head_cert h 0 2 D G
    · intro a ha
      rcases (show a = 1 ∨ a = 2 by simpa [D] using ha) with rfl|rfl
      · exact hD2.trans (pad_gain h 0 3 4)
      · exact hS
    · intro a _; exact h.old.price_mono 0 3 (Finset.erase_subset _ _)
    · intro a ha; exact (C_head_old h 0 a ha).trans (gS.trans (pad_gain h 0 3 4))
  · apply head_cert h 1 1 D G
    · intro a ha; exact (headDT a ha).trans (T_F_gain h)
    · intro a ha; have he : a = 4 := by simpa [G] using ha
      subst a; simpa [G,price] using (T_G_old h).trans (T_F_gain h)
    · intro a ha; exact (C_head_old h 1 a ha).trans (T_F_gain h)
  · apply head_cert h 3 3 D G
    · intro a ha; exact (headDJ a ha).trans (J_U_gain h)
    · intro a ha; have he : a = 4 := by simpa [G] using ha
      subst a; simpa [G,price,J_old h] using J_U_gain h
    · intro a _; exact h.old.price_mono 3 0 (Finset.erase_subset _ _)
  · have hj : value w 3 (X 3) ≤ price w base low 3 3 G := by
      rw [J_old h]; exact pad_gain h 3 3 4
    apply head_cert h 3 2 D G
    · intro a ha; exact (headDJ a ha).trans hj
    · intro a _; exact h.old.price_mono 3 3 (Finset.erase_subset _ _)
    · intro a ha; exact (C_head_old h 3 a ha).trans hj

theorem SolePaidJIncompatibleContext.complete_X_market
    (hS : price w base low 0 3 {4} < price w base low 0 1 {1})
    (hT4 : price w base low 1 3 {4} ≤ w 1 (base 2))
    (hT2 : price w base low 1 3 {2} ≤ w 1 (base 2))
    (hJ4 : price w base low 3 3 {4} ≤ price w base low 3 0 {3,0})
    (hJ2 : price w base low 3 3 {2} ≤ price w base low 3 0 {3,0}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let D : Finset (Fin 5) := {1}
  let G : Finset (Fin 5) := {4,2}
  have gS := h.j.sole.nh.disjoint.S_gain.le
  have hD0 : w 0 (base 3) ≤ price w base low 0 1 D :=
    (pad_gain h 0 3 4).trans hS.le
  have h24 : price w base low 0 3 {2} ≤ price w base low 0 3 {4} := by
    have hcv := h.invoices.2.2.2.2.2.2.1
    simp [price]
    exact hcv.le
  have hd_head (i : Agent) (a : Fin 5) (ha : a ∈ D) :
      price w base low i 1 (D.erase a) ≤ value w i (X i) := by
    have he : a = 1 := by simpa [D] using ha
    subst a
    simpa [D,price] using h.old.core_budget i 1 (Or.inr rfl)
  have grow (i : Agent) : w i (base 3) ≤ price w base low i 3 G :=
    (pad_gain h i 3 4).trans (h.old.price_mono i 3 (by decide))
  refine h.j.three_packet_turnover_astra ![1,2,3,0] (by decide) ![D,∅,G,{3,0}]
    (by decide) (by decide) rfl ?_ ?_ ?_ ?_ ?_
  · apply head_cert h 0 0 D G
    · intro a _; exact h.old.price_mono 0 1 (Finset.erase_subset _ _)
    · intro a ha
      rcases (show a = 4 ∨ a = 2 by simpa [G] using ha) with rfl|rfl
      · exact h24.trans hS.le
      · exact hS.le
    · intro a ha; exact (C_head_old h 0 a ha).trans (gS.trans hD0)
  · apply head_cert h 0 2 D G
    · intro a ha; exact (hd_head 0 a ha).trans (gS.trans (grow 0))
    · intro a _; exact h.old.price_mono 0 3 (Finset.erase_subset _ _)
    · intro a ha; exact (C_head_old h 0 a ha).trans (gS.trans (grow 0))
  · apply head_cert h 1 1 D G
    · intro a ha; exact (hd_head 1 a ha).trans (T_F_gain h)
    · intro a ha
      rcases (show a = 4 ∨ a = 2 by simpa [G] using ha) with rfl|rfl
      · have hp : price w base low 1 3 {2} ≤ price w base low 1 2 ∅ := by simpa [price] using hT2
        exact hp
      · have hp : price w base low 1 3 {4} ≤ price w base low 1 2 ∅ := by simpa [price] using hT4
        exact hp
    · intro a ha; exact (C_head_old h 1 a ha).trans (T_F_gain h)
  · apply head_cert h 3 3 D G
    · intro a ha; exact (hd_head 3 a ha).trans (J_U_gain h)
    · intro a ha
      rcases (show a = 4 ∨ a = 2 by simpa [G] using ha) with rfl|rfl
      · exact hJ2
      · exact hJ4
    · intro a _; exact h.old.price_mono 3 0 (Finset.erase_subset _ _)
  · have hj : value w 3 (X 3) ≤ price w base low 3 3 G := (J_old h).le.trans (grow 3)
    apply head_cert h 3 2 D G
    · intro a ha; exact (hd_head 3 a ha).trans hj
    · intro a _; exact h.old.price_mono 3 3 (Finset.erase_subset _ _)
    · intro a ha; exact (C_head_old h 3 a ha).trans hj

end
end Pro22TwoClans
