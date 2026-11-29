import Pro22TwoClans.ScalarThreeOneSolePaidJSetup

/-! Compatible J failure with S's prospective G paying E and the two
remainder D singles.  Opposite-source partial recuts derive the actual
D-pair invoices at both right rows; S is charged against G, not old C+A.
                                          -/

set_option maxHeartbeats 16000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

structure SolePaidJHighContext (w : Valuation) (B : Finset Good)
    (base : Agent → Good) (low : Fin 5 → Good) (lower : Agent → ℝ)
    (X : Agent → Finset Good) : Prop where
  j : SolePaidJContext w B base low lower X
  E : price w base low 0 1 {4} ≤ w 0 (base 3)
  D1 : price w base low 0 1 {1} ≤ w 0 (base 3)
  D2 : price w base low 0 1 {2} ≤ w 0 (base 3)

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : SolePaidJHighContext w B base low lower X)

include h

abbrev SolePaidJHighContext.old : ScalarThreeOneContext w B base low lower X := h.j.old

theorem SolePaidJHighContext.double_right (p q : Fin 5)
    (hp : p ∈ ({4,1,2} : Finset (Fin 5)))
    (hq : q ∈ ({4,1,2} : Finset (Fin 5))) (hpq : p ≠ q)
    (r : Agent) (hr : r = 1 ∨ r = 2) :
    price w base low r 1 {p,q} ≤ value w r (X r) := by
  by_contra! hbad
  let e : Agent → Agent := if r = 1 then ![3,1,2,0] else ![3,2,1,0]
  let K : Agent → Finset (Fin 5) :=
    if r = 1 then ![∅,{p,q},∅,{3,0}] else ![∅,∅,{p,q},{3,0}]
  have he0 : e 0 = 3 := by rcases hr with rfl|rfl <;> decide
  have he3 : e 3 = 0 := by rcases hr with rfl|rfl <;> decide
  have her : e r = 1 := by rcases hr with rfl|rfl <;> decide
  have hK0 : K 0 = ∅ := by rcases hr with rfl|rfl <;> rfl
  have hK3 : K 3 = {3,0} := by rcases hr with rfl|rfl <;> rfl
  have hKr : K r = {p,q} := by rcases hr with rfl|rfl <;> rfl
  have empty (j : Agent) (hj : j ≠ r) (hj3 : j ≠ 3) : K j = ∅ := by
    rcases hr with rfl|rfl <;> fin_cases j <;> simp_all [K]
  have hgains : ∀ i, value w i (X i) ≤ price w base low i (e i) (K i) := by
    intro i
    rcases hr with rfl|rfl
    · fin_cases i
      · simpa [e,K,price] using h.j.sole.nh.disjoint.S_gain.le
      · simpa [e,K] using hbad.le
      · simp [e,K,h.j.sole.receipt,threeOneTails]
      · simpa [e,K,h.j.sole.receipt,threeOneTails,price] using h.j.offender_J.le
    · fin_cases i
      · simpa [e,K,price] using h.j.sole.nh.disjoint.S_gain.le
      · simpa [e,K,price] using h.j.sole.nh.disjoint.T_gain.le
      · simpa [e,K] using hbad.le
      · simpa [e,K,h.j.sole.receipt,threeOneTails,price] using h.j.offender_J.le
  have Dpaid (i : Agent) (a : Fin 5) (ha : a ∈ ({4,1,2} : Finset (Fin 5))) :
      price w base low i 1 {a} ≤ price w base low i (e i) (K i) := by
    have ha' : a = 4 ∨ a = 1 ∨ a = 2 := by simpa using ha
    by_cases hi : i = 0
    · subst i
      rw [he0,hK0]
      have hb : price w base low 0 1 {a} ≤ w 0 (base 3) := by
        rcases ha' with rfl|rfl|rfl
        · exact h.E
        · exact h.D1
        · exact h.D2
      simpa [price] using hb
    apply le_trans ?_ (hgains i)
    rcases ha' with rfl | hr'
    · exact h.j.sole.sole_D i hi
    by_cases hi3 : i = 3
    · subst i
      simpa [h.j.sole.receipt,threeOneTails,price] using h.j.D_remainder_J a hr'
    exact h.j.D_remainder_right a hr' i (by fin_cases i <;> simp_all)
  refine h.old.no_layout e (by rcases hr with rfl|rfl <;> decide) K ?_ ?_ ?_ hgains ?_
  · intro i j hij
    have hp0 : p ≠ 0 := by intro hh; subst p; simpa using hp
    have hp3 : p ≠ 3 := by intro hh; subst p; simpa using hp
    have hq0 : q ≠ 0 := by intro hh; subst q; simpa using hq
    have hq3 : q ≠ 3 := by intro hh; subst q; simpa using hq
    rcases hr with rfl|rfl <;> fin_cases i <;> fin_cases j <;>
      simp_all [K,Finset.disjoint_left,hp0.symm,hp3.symm,hq0.symm,hq3.symm]
  · rcases hr with rfl|rfl <;>
      simp [K,Fin.sum_univ_four,Finset.card_insert_of_notMem,hpq]
  · apply layout_efx h.old.inventory w h.old.nonnegative h.old.premium e K
    intro i j hij k hk
    by_cases hjr : j = r
    · subst j
      rw [her,hKr]
      rw [hKr] at hk
      rcases Finset.mem_insert.mp hk with hk | hk
      · subst k
        rw [Finset.erase_insert (by simpa using hpq : p ∉ ({q} : Finset (Fin 5)))]
        exact Dpaid i q hq
      · have he := Finset.mem_singleton.mp hk
        subst k
        rw [Finset.erase_insert_of_ne hpq, Finset.erase_singleton,Finset.insert_empty]
        exact Dpaid i p hp
    by_cases hj3 : j = 3
    · subst j
      rw [he3,hK3]
      rw [hK3] at hk
      apply le_trans ?_ (hgains i)
      have hk' : k = 3 ∨ k = 0 := by simpa using hk
      rcases hk' with rfl|rfl
      · rw [show ({3,0} : Finset (Fin 5)).erase 3 = {0} by decide]
        exact h.old.source_subpacket i 0 (Or.inl rfl) {0} (by decide)
      · rw [show ({3,0} : Finset (Fin 5)).erase 0 = {3} by decide]
        exact h.j.sole.plain_C i
    rw [empty j hjr hj3] at hk
    exact False.elim (by simpa using hk)
  · refine ⟨0,?_⟩
    rw [he0,hK0]
    simpa [price] using h.j.sole.nh.disjoint.S_gain

theorem SolePaidJHighContext.row_prices (i : Agent) :
    price w base low 0 1 {4} ≤ w 0 (base 3) ∧
    price w base low 0 1 {1} ≤ w 0 (base 3) ∧
    price w base low 0 1 {2} ≤ w 0 (base 3) ∧
    (i = 1 ∨ i = 2 → price w base low i 1 {4,1} ≤ price w base low i i (threeOneTails i)) ∧
    (i = 1 ∨ i = 2 → price w base low i 1 {4,2} ≤ price w base low i i (threeOneTails i)) ∧
    (i = 1 ∨ i = 2 → price w base low i 1 {1,2} ≤ price w base low i i (threeOneTails i)) := by
  refine ⟨h.E,h.D1,h.D2,?_,?_,?_⟩
  · intro hi
    simpa [h.j.sole.receipt] using h.double_right 4 1 (by decide) (by decide) (by decide) i hi
  · intro hi
    simpa [h.j.sole.receipt] using h.double_right 4 2 (by decide) (by decide) (by decide) i hi
  · intro hi
    simpa [h.j.sole.receipt] using h.double_right 1 2 (by decide) (by decide) (by decide) i hi

theorem SolePaidJHighContext.swap_remainders :
    SolePaidJHighContext w B base (fun a => low (Equiv.swap 1 2 a)) lower X := by
  exact ⟨h.j.swap_remainders,by simpa [price,Equiv.swap_apply_def] using h.E,
    by simpa [price,Equiv.swap_apply_def] using h.D2,by simpa [price,Equiv.swap_apply_def] using h.D1⟩

end

macro "sole_high_prices " h:term " at " i:term : tactic =>
  `(tactic| (sole_j_prices (($h).j) at $i) <;>
    rcases ($h).row_prices $i with ⟨shE,shD1,shD2,sh41,sh42,sh12⟩)

end Pro22TwoClans
