import Pro22TwoClans.ScalarThreeOneSolePaidSetup

/-! Canonical J-small-guard failure in the sole-S, paid-plain market.
The label 0 is a J-dearest physical original.  Opposite-source turnovers
force every remainder D-single at I/T, including the strict T pad order.
                                          -/

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

structure SolePaidJContext (w : Valuation) (B : Finset Good)
    (base : Agent → Good) (low : Fin 5 → Good) (lower : Agent → ℝ)
    (X : Agent → Finset Good) : Prop where
  sole : SolePaidContext w B base low lower X
  maximum_J : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), w 3 (low a) ≤ w 3 (low 0)
  offender_J : w 3 (base 3) < price w base low 3 0 {3,0}

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : SolePaidJContext w B base low lower X)

include h

abbrev SolePaidJContext.old : ScalarThreeOneContext w B base low lower X := h.sole.old

theorem SolePaidJContext.U_heads : OldPaidHeads w X (packet base low 0 {3,0}) := by
  intro i
  exact h.old.two_heads i 0 3 0 (by decide) _
    (value_nonnegative w h.old.nonnegative i _) (h.sole.plain_C i)
    (h.old.source_subpacket i 0 (Or.inl rfl) {0} (by simp [threeOneTails]))

theorem SolePaidJContext.J_pad_above_remainders :
    w 3 (low 1) + w 3 (low 2) < w 3 (low 3) := by
  have hc := h.old.source_budget 3 0 (Or.inl rfl)
  have hu := h.offender_J
  simp [h.old.old_price,threeOneTails,price] at hc hu
  linarith

theorem SolePaidJContext.D_remainder_right (a : Fin 5) (ha : a = 1 ∨ a = 2) :
    ∀ i, i = 1 ∨ i = 2 → price w base low i 1 {a} ≤ value w i (X i) := by
  apply h.sole.nh.disjoint.force_D_on_T 3 (Or.inr rfl) {3,0} {a}
    (by rcases ha with rfl | rfl <;> decide)
    (by rcases ha with rfl | rfl <;> norm_num)
  · simpa [h.old.old_price,threeOneTails,price] using h.offender_J
  · exact h.U_heads
  · exact h.old.simple_heads 1 (Or.inr rfl) a

theorem SolePaidJContext.D_remainder_J (a : Fin 5) (ha : a = 1 ∨ a = 2) :
    price w base low 3 1 {a} ≤ w 3 (base 3) := by
  have ht := h.J_pad_above_remainders
  have hd := h.old.source_budget 3 1 (Or.inr rfl)
  have hn1 := h.old.nonnegative 3 (low 1)
  have hn2 := h.old.nonnegative 3 (low 2)
  rcases ha with rfl | rfl <;>
    simp [h.old.old_price,threeOneTails,price] at hd ⊢ <;> linarith

theorem SolePaidJContext.T_pad_above_remainder (a : Fin 5) (ha : a = 1 ∨ a = 2) :
    w 1 (low a) < w 1 (low 3) := by
  by_contra! hn
  let e : Equiv.Perm Agent := Equiv.ofBijective (![3,1,2,0] : Agent → Agent) (by decide)
  apply h.old.no_old_paid_turnover_gain 3 1 (by decide) e (by decide) (by decide)
    {3,0} {a} (by rcases ha with rfl | rfl <;> decide)
    (by rcases ha with rfl | rfl <;> norm_num) h.U_heads
    (h.old.simple_heads 1 (Or.inr rfl) a)
  · simpa [h.old.old_price,threeOneTails,price] using h.offender_J.le
  · simpa [h.old.old_price,threeOneTails,price] using add_le_add_left hn (w 1 (base 1))
  · exact Or.inl (by simpa [h.old.old_price,threeOneTails,price] using h.offender_J)
  · intro i hi3 hi1
    fin_cases i
    · simpa [e,h.old.old_price,threeOneTails,price] using h.sole.nh.disjoint.S_gain.le
    · exact False.elim (hi1 rfl)
    · simp [e]
    · exact False.elim (hi3 rfl)

theorem SolePaidJContext.swap_remainders :
    SolePaidJContext w B base (fun a => low (Equiv.swap 1 2 a)) lower X := by
  refine ⟨h.sole.permute_originals (Equiv.swap 1 2) (by decide) (by decide),?_,?_⟩
  · intro a ha
    have hm : Equiv.swap 1 2 a ∈ ({0,1,2} : Finset (Fin 5)) := by fin_cases a <;> simp_all [Equiv.swap_apply_def]
    simpa [Equiv.swap_apply_def] using h.maximum_J (Equiv.swap 1 2 a) hm
  · simpa [price,Equiv.swap_apply_def] using h.offender_J

theorem SolePaidJContext.finish_layout
    (e : Agent → Agent) (he : Function.Bijective e) (K : Agent → Finset (Fin 5))
    (hdis : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hsize : (∑ i : Agent, (K i).card) = 5)
    (hpaid : ∀ i j, i ≠ j → ∀ a ∈ K j,
      price w base low i (e j) ((K j).erase a) ≤ price w base low i (e i) (K i)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y :=
  h.sole.nh.disjoint.finish_layout e he K hdis hsize hpaid

theorem SolePaidJContext.row_prices (i : Agent) :
    (i = 1 ∨ i = 2 → price w base low i 1 {1} ≤ price w base low i i (threeOneTails i)) ∧
    (i = 1 ∨ i = 2 → price w base low i 1 {2} ≤ price w base low i i (threeOneTails i)) ∧
    (i = 3 → price w base low i 1 {1} ≤ w i (base 3)) ∧
    (i = 3 → price w base low i 1 {2} ≤ w i (base 3)) ∧
    (i = 3 → w i (base 3) < price w base low i 0 {3,0}) ∧
    (i = 3 → w i (low 1) ≤ w i (low 0)) ∧
    (i = 3 → w i (low 2) ≤ w i (low 0)) ∧
    (i = 3 → w i (low 1) + w i (low 2) < w i (low 3)) ∧
    (i = 1 → w i (low 1) < w i (low 3)) ∧
    (i = 1 → w i (low 2) < w i (low 3)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro hi; simpa [h.old.old_price] using h.D_remainder_right 1 (Or.inl rfl) i hi
  · intro hi; simpa [h.old.old_price] using h.D_remainder_right 2 (Or.inr rfl) i hi
  · rintro rfl; exact h.D_remainder_J 1 (Or.inl rfl)
  · rintro rfl; exact h.D_remainder_J 2 (Or.inr rfl)
  · rintro rfl; exact h.offender_J
  · rintro rfl; exact h.maximum_J 1 (by decide)
  · rintro rfl; exact h.maximum_J 2 (by decide)
  · rintro rfl; exact h.J_pad_above_remainders
  · rintro rfl; exact h.T_pad_above_remainder 1 (Or.inl rfl)
  · rintro rfl; exact h.T_pad_above_remainder 2 (Or.inr rfl)

end

macro "sole_j_prices " h:term " at " i:term : tactic =>
  `(tactic| (sole_paid_prices (($h).sole) at $i) <;>
    rcases ($h).row_prices $i with
      ⟨sjD1,sjD2,sjJ1,sjJ2,sjU,sjm1,sjm2,sjtr,sjt1,sjt2⟩)

end Pro22TwoClans
