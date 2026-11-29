import Pro22TwoClans.ScalarThreeOneSolePaidJLowReduction

/-! Final compatible low-G exits under the actual J remainder quote.
Raw D and G and the three literal extended-C heads are charged explicitly. -/
set_option maxHeartbeats 2000000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo
section
variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : SolePaidJContext w B base low lower X)
include h

private theorem low_old_J : value w 3 (X 3) = w 3 (base 3) := by
  simp [h.old.old_price,threeOneTails,price]

private theorem low_T_F : value w 1 (X 1) ≤ w 1 (base 2) :=
  h.sole.nh.disjoint.T_gain.le

private theorem low_T_G : w 1 (base 3) ≤ w 1 (base 2) := by
  have hp := h.sole.nh.disjoint.old_budget 1 3 (by decide)
  simpa [h.old.old_price,threeOneTails,price] using hp.trans (low_T_F h)

private theorem low_pad (i c : Agent) (j : Fin 5) :
    w i (base c) ≤ price w base low i c {j} := by
  simp only [price,Finset.sum_singleton]; linarith [h.old.nonnegative i (low j)]

private theorem low_J_gain (c : Fin 5) :
    value w 3 (X 3) ≤ price w base low 3 0 {3,0,c} := by
  rw [low_old_J h]
  exact h.offender_J.le.trans (h.old.price_mono 3 0 (by simp))

private theorem low_C_old (c : Fin 5) (hc : c = 1 ∨ c = 2)
    (i : Agent) (hi : i ≠ 3) (k : Fin 5) (hk : k ∈ ({3,0,c} : Finset (Fin 5))) :
    price w base low i 0 (({3,0,c} : Finset (Fin 5)).erase k) ≤ value w i (X i) := by
  have h3 : (3 : Fin 5) ≠ c := by rcases hc with rfl|rfl <;> decide
  have h0 : (0 : Fin 5) ≠ c := by rcases hc with rfl|rfl <;> decide
  have ha : c ∈ ({0,1,2} : Finset (Fin 5)) := by rcases hc with rfl|rfl <;> decide
  have hk' : k = 3 ∨ k = 0 ∨ k = c := by simpa using hk
  rcases hk' with he|he|he
  · subst k
    rw [Finset.erase_insert (by simp [h3] : (3 : Fin 5) ∉ ({0,c} : Finset (Fin 5)))]
    exact h.old.source_subpacket i 0 (Or.inl rfl) {0,c}
      (by simp [threeOneTails,Finset.insert_subset_iff,ha])
  · subst k
    rw [Finset.erase_insert_of_ne (by decide : (3 : Fin 5) ≠ 0),
      Finset.erase_insert (by simpa using h0)]
    exact h.sole.small_C i hi c ha
  · subst k
    rw [Finset.erase_insert_of_ne h3,Finset.erase_insert_of_ne h0,Finset.erase_singleton,Finset.insert_empty]
    exact h.sole.small_C i hi 0 (by decide)

theorem SolePaidJContext.low_L_complete
    (hE : w 0 (base 3) < price w base low 0 1 {4})
    (hJ : price w base low 3 0 {3,0} < price w base low 3 3 {1})
    (hG : w 2 (base 3) ≤ price w base low 2 0 {3,0,2})
    (hD : w 2 (base 1) ≤ price w base low 2 0 {3,0,2}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let L : Finset (Fin 5) := {3,0,2}
  let e : Agent → Agent := ![1,2,0,3]
  let K : Agent → Finset (Fin 5) := ![{4},∅,L,{1}]
  have jgain := (low_old_J h).le.trans (low_pad h 3 3 1)
  have jhead (k : Fin 5) (hk : k ∈ L) :
      price w base low 3 0 (L.erase k) ≤ price w base low 3 0 {3,0} := by
    rcases (show k = 3 ∨ k = 0 ∨ k = 2 by simpa [L] using hk) with rfl|rfl|rfl
    · exact (h.old.source_subpacket 3 0 (Or.inl rfl) {0,2} (by decide)).trans
        ((low_old_J h).le.trans h.offender_J.le)
    · change price w base low 3 0 {3,2} ≤ price w base low 3 0 {3,0}
      have hm := h.maximum_J 2 (by decide); simp [price]; linarith
    · rfl
  apply h.finish_layout e (by decide) K (by decide) (by decide)
  intro i j hij k hk
  fin_cases j
  · have he : k = 4 := by simpa [K] using hk
    subst k
    fin_cases i
    · exact False.elim (hij rfl)
    · simpa [e,K,price] using (h.old.core_budget 1 1 (Or.inr rfl)).trans (low_T_F h)
    · simpa [e,K,price,L] using hD
    · simpa [e,K,price] using (h.old.core_budget 3 1 (Or.inr rfl)).trans jgain
  · simp [K] at hk
  · change k ∈ L at hk
    fin_cases i
    · exact (low_C_old h 2 (Or.inr rfl) 0 (by decide) k hk).trans h.sole.S_veto.le
    · exact (low_C_old h 2 (Or.inr rfl) 1 (by decide) k hk).trans
        (by simpa [e,K,price] using low_T_F h)
    · exact False.elim (hij rfl)
    · exact (jhead k hk).trans hJ.le
  · have he : k = 1 := by simpa [K] using hk
    subst k
    fin_cases i
    · simpa [e,K,price] using hE.le
    · simpa [e,K,price] using low_T_G h
    · simpa [e,K,price,L] using hG
    · exact False.elim (hij rfl)

private theorem low_D_layout (c d g : Fin 5)
    (hc : c = 1 ∨ c = 2) (hd : d = 1 ∨ d = 2 ∨ d = 4) (hg : g = 1 ∨ g = 2 ∨ g = 4)
    (hcd : c ≠ d) (hcg : c ≠ g) (hdg : d ≠ g)
    (hG : w 2 (base 3) ≤ price w base low 2 1 {d})
    (hheads : ∀ k ∈ ({3,0,c} : Finset (Fin 5)),
      price w base low 2 0 (({3,0,c} : Finset (Fin 5)).erase k) ≤ price w base low 2 1 {d}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let L : Finset (Fin 5) := {3,0,c}
  let e : Agent → Agent := ![3,2,1,0]
  let K : Agent → Finset (Fin 5) := ![{g},∅,{d},L]
  have sgain := h.sole.nh.disjoint.S_gain.le.trans (low_pad h 0 3 g)
  apply h.finish_layout e (by decide) K
  · rcases hc with rfl|rfl <;> rcases hd with rfl|rfl|rfl <;> rcases hg with rfl|rfl|rfl <;>
      first | exact False.elim (hcd rfl) | exact False.elim (hcg rfl) | exact False.elim (hdg rfl) | decide
  · rcases hc with rfl|rfl <;> rcases hd with rfl|rfl|rfl <;> rcases hg with rfl|rfl|rfl <;>
      first | exact False.elim (hcd rfl) | exact False.elim (hcg rfl) | exact False.elim (hdg rfl) | decide
  · intro i j hij k hk
    fin_cases j
    · have he : k = g := by simpa [K] using hk
      subst k
      fin_cases i
      · exact False.elim (hij rfl)
      · simpa [e,K,price] using low_T_G h
      · simpa [e,K,price] using hG
      · simpa [e,K,price,L,low_old_J h] using low_J_gain h c
    · simp [K] at hk
    · have he : k = d := by simpa [K] using hk
      subst k
      fin_cases i
      · simpa [e,K,price] using (h.old.core_budget 0 1 (Or.inr rfl)).trans sgain
      · simpa [e,K,price] using (h.old.core_budget 1 1 (Or.inr rfl)).trans (low_T_F h)
      · exact False.elim (hij rfl)
      · simpa [e,K,price,L] using (h.old.core_budget 3 1 (Or.inr rfl)).trans (low_J_gain h c)
    · change k ∈ L at hk
      fin_cases i
      · exact (low_C_old h c hc 0 (by decide) k hk).trans sgain
      · exact (low_C_old h c hc 1 (by decide) k hk).trans
          (by simpa [e,K,price] using low_T_F h)
      · exact hheads k hk
      · exact False.elim (hij rfl)

theorem SolePaidJContext.low_D_one_complete
    (hE : w 0 (base 3) < price w base low 0 1 {4})
    (hJ : price w base low 3 0 {3,0} < price w base low 3 3 {1})
    (hG : w 2 (base 3) ≤ price w base low 2 1 {1})
    (hU : price w base low 2 0 {3,0} ≤ price w base low 2 1 {1})
    (hP : price w base low 2 0 {3,2} ≤ price w base low 2 1 {1})
    (hA : price w base low 2 0 {0,2} ≤ price w base low 2 1 {1}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  refine low_D_layout h 2 1 4 (Or.inr rfl) (Or.inl rfl) (Or.inr (Or.inr rfl))
    (by decide) (by decide) (by decide) hG ?_
  intro k hk
  rcases (show k = 3 ∨ k = 0 ∨ k = 2 by simpa using hk) with rfl|rfl|rfl
  · exact hA
  · exact hP
  · exact hU

theorem SolePaidJContext.low_D_two_complete
    (hE : w 0 (base 3) < price w base low 0 1 {4})
    (hJ : price w base low 3 0 {3,0} < price w base low 3 3 {1})
    (hL : price w base low 2 0 {3,0,2} < w 2 (base 3))
    (hD : price w base low 2 1 {1} < w 2 (base 3))
    (hG : w 2 (base 3) ≤ price w base low 2 1 {2}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  have hwhole : price w base low 2 0 {3,0,1} ≤ price w base low 2 0 {3,0,2} := by
    simp [price] at hD hG ⊢
    linarith
  refine low_D_layout h 1 2 4 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
    (by decide) (by decide) (by decide) hG ?_
  intro k _
  exact (h.old.price_mono 2 0 (Finset.erase_subset _ _)).trans (hwhole.trans (hL.le.trans hG))

theorem SolePaidJContext.low_E_complete
    (hE : w 0 (base 3) < price w base low 0 1 {4})
    (hJ : price w base low 3 0 {3,0} < price w base low 3 3 {1})
    (hL : price w base low 2 0 {3,0,2} ≤ w 2 (base 3))
    (hEI : w 2 (base 3) ≤ price w base low 2 1 {4}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  refine low_D_layout h 2 4 1 (Or.inr rfl) (Or.inr (Or.inr rfl)) (Or.inl rfl)
    (by decide) (by decide) (by decide) hEI ?_
  intro k _
  exact (h.old.price_mono 2 0 (Finset.erase_subset _ _)).trans (hL.trans hEI)

theorem SolePaidJContext.low_G_bare_complete
    (hE : w 0 (base 3) < price w base low 0 1 {4})
    (hJ : price w base low 3 0 {3,0} < price w base low 3 3 {1})
    (hL : price w base low 2 0 {3,0,2} ≤ w 2 (base 3))
    (hD : price w base low 2 1 {1} ≤ w 2 (base 3))
    (hEI : price w base low 2 1 {4} ≤ w 2 (base 3)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let D : Finset (Fin 5) := {4,1}
  let L : Finset (Fin 5) := {3,0,2}
  let e : Agent → Agent := ![1,2,3,0]
  let K : Agent → Finset (Fin 5) := ![D,∅,∅,L]
  have sgain := h.sole.S_veto.le.trans
    (h.old.price_mono 0 1 (by decide : ({4} : Finset (Fin 5)) ⊆ D))
  have dc (i : Agent) (hi : i = 1 ∨ i = 3) (a : Fin 5) (ha : a ∈ D) :
      price w base low i 1 (D.erase a) ≤ value w i (X i) := by
    rcases (show a = 4 ∨ a = 1 by simpa [D] using ha) with rfl|rfl
    · rcases hi with rfl|rfl
      · exact h.D_remainder_right 1 (Or.inl rfl) 1 (Or.inl rfl)
      · rw [low_old_J h]; exact h.D_remainder_J 1 (Or.inl rfl)
    · exact h.sole.sole_D i (by rcases hi with rfl|rfl <;> decide)
  apply h.finish_layout e (by decide) K (by decide) (by decide)
  intro i j hij k hk
  fin_cases j
  · change k ∈ D at hk
    fin_cases i
    · exact False.elim (hij rfl)
    · exact (dc 1 (Or.inl rfl) k hk).trans (by simpa [e,K,price] using low_T_F h)
    · rcases (show k = 4 ∨ k = 1 by simpa [D] using hk) with rfl|rfl
      · have hp : price w base low 2 1 {1} ≤ price w base low 2 3 ∅ := by simpa [price,Equiv.swap_apply_def] using hD
        exact hp
      · have hp : price w base low 2 1 {4} ≤ price w base low 2 3 ∅ := by simpa [price,Equiv.swap_apply_def] using hEI
        exact hp
    · exact (dc 3 (Or.inr rfl) k hk).trans (low_J_gain h 2)
  · simp [K] at hk
  · simp [K] at hk
  · change k ∈ L at hk
    fin_cases i
    · exact (low_C_old h 2 (Or.inr rfl) 0 (by decide) k hk).trans sgain
    · exact (low_C_old h 2 (Or.inr rfl) 1 (by decide) k hk).trans
        (by simpa [e,K,price] using low_T_F h)
    · exact (h.old.price_mono 2 0 (Finset.erase_subset _ _)).trans (by simpa [e,K,price,L] using hL)
    · exact False.elim (hij rfl)
theorem SolePaidJContext.complete_G_remainder_quote
    (hE : w 0 (base 3) < price w base low 0 1 {4})
    (hJ : price w base low 3 0 {3,0} < price w base low 3 3 {1}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  classical
  by_contra hno
  have n0 := h.old.nonnegative 2 (low 0)
  have n1 := h.old.nonnegative 2 (low 1)
  have n2 := h.old.nonnegative 2 (low 2)
  have n3 := h.old.nonnegative 2 (low 3)
  have n4 := h.old.nonnegative 2 (low 4)
  have hL : price w base low 2 0 {3,0,2} < w 2 (base 3) := by
    by_contra! hg
    by_cases hd : w 2 (base 1) ≤ price w base low 2 0 {3,0,2}
    · exact hno (h.low_L_complete hE hJ hg hd)
    have hdraw := lt_of_not_ge hd
    apply hno
    apply h.low_D_one_complete hE hJ
    all_goals simp [price] at hg hdraw ⊢
    all_goals linarith
  have hD1 : price w base low 2 1 {1} < w 2 (base 3) := by
    by_contra! hd
    apply hno
    apply h.low_D_one_complete hE hJ hd
    all_goals simp [price] at hL hd ⊢
    all_goals linarith
  have hD2 : price w base low 2 1 {2} < w 2 (base 3) := by
    by_contra! hd
    exact hno (h.low_D_two_complete hE hJ hL hD1 hd)
  by_cases he : price w base low 2 1 {4} ≤ w 2 (base 3)
  · exact hno (h.low_G_bare_complete hE hJ hL.le hD1.le he)
  · exact hno (h.low_E_complete hE hJ hL.le (lt_of_not_ge he).le)

end

theorem SolePaidJLowPrices.complete
    {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : SolePaidJLowPrices w B base low lower X) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  classical
  by_contra hno
  obtain ⟨a,ha,hq⟩ := h.J_wants_G_single hno
  obtain ⟨p,hp,hm,_⟩ := exists_first_low_max w low 3 {1,2} (by simp)
  have hpq : price w base low 3 0 {3,0} < price w base low 3 3 {p} := by
    have hh := hm a ha
    simp [price] at hq ⊢
    linarith
  have hp12 : p = 1 ∨ p = 2 := by simpa using hp
  rcases hp12 with rfl | rfl
  · exact hno (h.ctx.complete_G_remainder_quote h.low_G hpq)
  · apply hno
    apply h.ctx.swap_remainders.complete_G_remainder_quote
    · simpa [price,Equiv.swap_apply_def] using h.low_G
    · simpa [price,Equiv.swap_apply_def] using hpq

theorem SolePaidJContext.complete_compatible_low_G
    {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : SolePaidJContext w B base low lower X)
    (hD1 : price w base low 0 1 {1} ≤ w 0 (base 3))
    (hD2 : price w base low 0 1 {2} ≤ w 0 (base 3))
    (hE : w 0 (base 3) < price w base low 0 1 {4}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y :=
  (SolePaidJLowPrices.mk h hD1 hD2 hE).complete

end Pro22TwoClans


#print axioms Pro22TwoClans.SolePaidJContext.complete_compatible_low_G
