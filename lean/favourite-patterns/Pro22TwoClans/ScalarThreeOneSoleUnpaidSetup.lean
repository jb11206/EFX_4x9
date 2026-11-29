import Pro22TwoClans.ScalarThreeOneNoHardSole

/-!
The sole-S, unpaid-J-plain 3+1 market.  Slot zero is the first
physical maximum original at the selected right-row witness.  All
invoices below are consequences of actual disjoint turnovers, rather
than assumptions about unassigned scalar packets.

                                                
-/

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

structure SoleUnpaidContext (w : Valuation) (B : Finset Good)
    (base : Agent → Good) (low : Fin 5 → Good) (lower : Agent → ℝ)
    (X : Agent → Finset Good) (witness : Agent) : Prop where
  nohard : NoHardThreeOneContext w B base low lower X
  right : witness = 1 ∨ witness = 2
  S_veto : value w 0 (X 0) < price w base low 0 1 {4}
  J_plain : w 3 (base 3) < price w base low 3 0 {3}
  first : value w witness (X witness) < price w base low witness 0 {4,0}
  native : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), w witness (low a) ≤ w witness (low 0)

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good} {r : Agent}
variable (h : SoleUnpaidContext w B base low lower X r)

include h

abbrev SoleUnpaidContext.old : ScalarThreeOneContext w B base low lower X :=
  h.nohard.disjoint.old

theorem SoleUnpaidContext.J_plain_old :
    value w 3 (X 3) < price w base low 3 0 {3} := by
  simpa [h.old.old_price,threeOneTails,price] using h.J_plain

theorem SoleUnpaidContext.D_single (i : Agent) (a : Fin 5)
    (ha : a ∈ ({1,2,3} : Finset (Fin 5))) :
    price w base low i 1 {a} ≤ value w i (X i) := by
  by_cases ha3 : a = 3
  · subst a
    simpa [threeOneTails] using h.old.source_budget i 1 (Or.inr rfl)
  have ha' : a = 1 ∨ a = 2 := by simpa [ha3] using ha
  by_cases hi : i = 1 ∨ i = 2
  · apply h.nohard.disjoint.force_D_on_T 3 (Or.inr rfl) {3} {a}
      (by rcases ha' with rfl | rfl <;> decide) (by simp)
      h.J_plain_old (h.old.simple_heads 0 (Or.inl rfl) 3)
      (h.old.simple_heads 1 (Or.inr rfl) a) i hi
  · have hi' : i = 0 ∨ i = 3 := by fin_cases i <;> simp_all
    apply h.nohard.disjoint.force_D r h.right {4,0} {a}
      (by rcases ha' with rfl | rfl <;> decide) (by norm_num)
      h.first (h.old.C_first_heads h.nohard.free_paid 0 (by decide))
      (h.old.simple_heads 1 (Or.inr rfl) a) i hi'

theorem SoleUnpaidContext.D_double_heads (a b : Fin 5)
    (ha : a ∈ ({1,2,3} : Finset (Fin 5)))
    (hb : b ∈ ({1,2,3} : Finset (Fin 5))) (hab : a ≠ b) :
    OldPaidHeads w X (packet base low 1 {a,b}) := by
  intro i
  exact h.old.two_heads i 1 a b hab _ (value_nonnegative w h.old.nonnegative i _)
    (h.D_single i a ha) (h.D_single i b hb)

theorem SoleUnpaidContext.D_double_left (i : Agent) (hi : i = 0 ∨ i = 3)
    (a b : Fin 5) (ha : a ∈ ({1,2,3} : Finset (Fin 5)))
    (hb : b ∈ ({1,2,3} : Finset (Fin 5))) (hab : a ≠ b) :
    price w base low i 1 {a,b} ≤ value w i (X i) := by
  apply h.nohard.disjoint.force_D r h.right {4,0} {a,b}
    (by fin_cases a <;> fin_cases b <;> simp_all)
    (by fin_cases a <;> fin_cases b <;> simp_all)
    h.first (h.old.C_first_heads h.nohard.free_paid 0 (by decide))
    (h.D_double_heads a b ha hb hab) i hi

theorem SoleUnpaidContext.D_pure (i : Agent) :
    price w base low i 1 {1,2} ≤ value w i (X i) := by
  by_cases hi : i = 0 ∨ i = 3
  · exact h.D_double_left i hi 1 2 (by decide) (by decide) (by decide)
  · apply h.nohard.disjoint.force_D_on_T 3 (Or.inr rfl) {3} {1,2}
      (by decide) (by norm_num) h.J_plain_old
      (h.old.simple_heads 0 (Or.inl rfl) 3)
      (h.D_double_heads 1 2 (by decide) (by decide) (by decide)) i
    fin_cases i <;> simp_all

/-- The two-used trial keeps T weakly above its old receipt and
strictly improves both left rows.  Its only nonzero heads are raw C,D. -/
theorem SoleUnpaidContext.T_pad_largest (a : Fin 5) (ha : a ≠ 3) :
    w 1 (low a) < w 1 (low 3) := by
  by_contra! hbad
  let e : Agent → Agent := ![3,1,2,0]
  let K : Agent → Finset (Fin 5) := ![∅,{a},∅,{3}]
  have he : Function.Bijective e := by decide
  have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [K,Finset.disjoint_left,ha.symm]
  have gains (i : Agent) : value w i (X i) ≤ price w base low i (e i) (K i) := by
    fin_cases i
    · simpa [e,K,price] using h.nohard.disjoint.S_gain.le
    · simp [h.old.old_price,threeOneTails,e,K,price]
      exact hbad
    · simp [h.old.old_price,threeOneTails,e,K,price]
    · simpa [e,K] using h.J_plain_old.le
  have hE : LiteralEFX w (scalarLayoutBy base low e K) := by
    apply layout_efx h.old.inventory w h.old.nonnegative h.old.premium e K
    intro i j hij b hb
    fin_cases j
    · simp [K] at hb
    · have heq : b = a := by simpa [K] using hb
      subst b
      simpa [e,K,price] using (h.old.core_budget i 1 (Or.inr rfl)).trans (gains i)
    · simp [K] at hb
    · have heq : b = 3 := by simpa [K] using hb
      subst b
      simpa [e,K,price] using (h.old.core_budget i 0 (Or.inl rfl)).trans (gains i)
  exact h.old.no_layout e he K hd (by norm_num [K,Fin.sum_univ_four]) hE gains
    ⟨0,by simpa [e,K,price] using h.nohard.disjoint.S_gain⟩

theorem SoleUnpaidContext.row_prices (i : Agent) :
    (0 ≤ w i (base 0)) ∧ (0 ≤ w i (base 1)) ∧
    (0 ≤ w i (base 2)) ∧ (0 ≤ w i (base 3)) ∧
    (0 ≤ w i (low 0)) ∧ (0 ≤ w i (low 1)) ∧ (0 ≤ w i (low 2)) ∧
    (0 ≤ w i (low 3)) ∧ (0 ≤ w i (low 4)) ∧
    price w base low i 0 {0,1,2} ≤ price w base low i i (threeOneTails i) ∧
    price w base low i 1 {3} ≤ price w base low i i (threeOneTails i) ∧
    price w base low i 0 {4} ≤ price w base low i i (threeOneTails i) ∧
    price w base low i 1 {1} ≤ price w base low i i (threeOneTails i) ∧
    price w base low i 1 {2} ≤ price w base low i i (threeOneTails i) ∧
    price w base low i 1 {1,2} ≤ price w base low i i (threeOneTails i) ∧
    (i = 0 ∨ i = 3 → price w base low i 0 {4,0} ≤ price w base low i i (threeOneTails i)) ∧
    (i = 0 ∨ i = 3 → price w base low i 0 {4,1} ≤ price w base low i i (threeOneTails i)) ∧
    (i = 0 ∨ i = 3 → price w base low i 0 {4,2} ≤ price w base low i i (threeOneTails i)) ∧
    (i = 0 ∨ i = 3 → price w base low i 1 {3,1} ≤ price w base low i i (threeOneTails i)) ∧
    (i = 0 ∨ i = 3 → price w base low i 1 {3,2} ≤ price w base low i i (threeOneTails i)) ∧
    (i ≠ 1 → w i (base 2) ≤ price w base low i i (threeOneTails i)) ∧
    (i ≠ 0 → w i (base 3) ≤ price w base low i i (threeOneTails i)) ∧
    (i = 0 → price w base low i 0 {0,1,2} < w i (base 3)) ∧
    (i = 1 → price w base low i 1 {3} < w i (base 2)) := by
  refine ⟨h.old.nonnegative i _,h.old.nonnegative i _,h.old.nonnegative i _,
    h.old.nonnegative i _,h.old.nonnegative i _,h.old.nonnegative i _,
    h.old.nonnegative i _,h.old.nonnegative i _,h.old.nonnegative i _,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [h.old.old_price,threeOneTails] using h.old.source_budget i 0 (Or.inl rfl)
  · simpa [h.old.old_price,threeOneTails] using h.old.source_budget i 1 (Or.inr rfl)
  · simpa [h.old.old_price] using h.nohard.free_paid i
  · simpa [h.old.old_price] using h.D_single i 1 (by decide)
  · simpa [h.old.old_price] using h.D_single i 2 (by decide)
  · simpa [h.old.old_price] using h.D_pure i
  · intro hi
    simpa [h.old.old_price] using h.nohard.first_left i hi 0 (by decide)
  · intro hi
    simpa [h.old.old_price] using h.nohard.first_left i hi 1 (by decide)
  · intro hi
    simpa [h.old.old_price] using h.nohard.first_left i hi 2 (by decide)
  · intro hi
    simpa [h.old.old_price] using h.D_double_left i hi 3 1 (by decide) (by decide) (by decide)
  · intro hi
    simpa [h.old.old_price] using h.D_double_left i hi 3 2 (by decide) (by decide) (by decide)
  · intro hi
    simpa [h.old.old_price,threeOneTails,price] using h.nohard.disjoint.old_budget i 2 (by simp [hi])
  · intro hi
    simpa [h.old.old_price,threeOneTails,price] using h.nohard.disjoint.old_budget i 3 (by simp [hi])
  · rintro rfl
    simpa [h.old.old_price,threeOneTails] using h.nohard.disjoint.S_gain
  · rintro rfl
    simpa [h.old.old_price,threeOneTails] using h.nohard.disjoint.T_gain

end

/-- Only the proved literal invoices are expanded by this tactic. -/
macro "sole_unpaid_prices " h:term " at " i:term : tactic =>
  `(tactic| rcases ($h).row_prices $i with
    ⟨sun0,sun1,sun2,sun3,sul0,sul1,sul2,sul3,sul4,
      suC,suD,suCv,suDq,suDr,suDqr,suLp,suLq,suLr,suDtq,suDtr,
      suF,suG,suSG,suTF⟩)

end Pro22TwoClans
