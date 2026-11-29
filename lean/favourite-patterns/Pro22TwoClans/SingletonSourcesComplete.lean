import Pro22TwoClans.SingletonSourceReduction

/-!
# Entire two-singleton-source / doubled-nonsource occupancy

The source appends are tested literally.  If both are blocked, actual
path improvements exclude source-root witnesses, the distinct opposite
nonsources are derived, and the completed normalized recuts apply in
either source orientation.  No theorem callback remains.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

variable {w : Valuation} {priority : Equiv.Perm Agent}
  {C D F G x y t p q : Good} {X : Agent → Finset Good}

theorem SingletonSourcesConfig.complete_from_paid_append
    (h : SingletonSourcesConfig w priority C D F G x y t p q X)
    (s : Agent) (hh : OldPaidHeads w X (insert q (X s))) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore {C,D,F,G} Y := by
  let Y := appendFree X s q
  have hs : PartialCoreState {C,D,F,G} Y := h.maximum.state.append s q h.free
  have hl : physicalLoad Y = 9 := by
    rw [physicalLoad_append X s q (h.free s),h.maximum.load]
  exact ⟨Y,hs.complete hl,
    append_literalEFX_of_old_paid_heads w h.nonnegative X h.maximum.efx s q (h.free s) hh,
    hs.cores⟩

theorem SingletonSourcesConfig.complete_from_paid_C
    (h : SingletonSourcesConfig w priority C D F G x y t p q X)
    (hh : ∀ i, w i C + w i q ≤ value w i (X i)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore {C,D,F,G} Y := by
  apply h.complete_from_paid_append 0
  have he : insert q (X 0) = ({C,x,q} : Finset Good) := by
    ext g
    simp [h.shape,or_comm,or_left_comm,or_assoc]
  intro i g hg
  rw [he] at hg ⊢
  exact opposite_triple_heads w i C x q (h.inventory.base_ne_low 0 0)
    (h.inventory.base_ne_low 0 4) (h.inventory.low_ne 0 4 (by decide)) _
    (h.premium i C (by simp) q (h.inventory.low 4)) (h.sourceC i) (hh i) g hg

theorem SingletonSourcesConfig.complete_from_paid_D
    (h : SingletonSourcesConfig w priority C D F G x y t p q X)
    (hh : ∀ i, w i D + w i q ≤ value w i (X i)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore {C,D,F,G} Y := by
  apply h.complete_from_paid_append 1
  have he : insert q (X 1) = ({D,y,q} : Finset Good) := by
    ext g
    simp [h.shape,or_comm,or_left_comm,or_assoc]
  intro i g hg
  rw [he] at hg ⊢
  exact opposite_triple_heads w i D y q (h.inventory.base_ne_low 1 1)
    (h.inventory.base_ne_low 1 4) (h.inventory.low_ne 1 4 (by decide)) _
    (h.premium i D (by simp) q (h.inventory.low 4)) (h.sourceD i) (hh i) g hg

/-- Full fixed-priority scalar occupancy with two singleton-padded
sources and one doubled nonsource, for all nonnegative real prices. -/
theorem complete_scalar_singleton_sources
    (h : SingletonSourcesConfig w priority C D F G x y t p q X) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore {C,D,F,G} Y := by
  classical
  by_cases hCpaid : ∀ i, w i C + w i q ≤ value w i (X i)
  · exact h.complete_from_paid_C hCpaid
  by_cases hDpaid : ∀ i, w i D + w i q ≤ value w i (X i)
  · exact h.complete_from_paid_D hDpaid
  have hC : ∃ i, value w i (X i) < w i C + w i q := by push_neg at hCpaid; exact hCpaid
  have hD : ∃ i, value w i (X i) < w i D + w i q := by push_neg at hDpaid; exact hDpaid
  obtain ⟨c,hc⟩ := hC
  obtain ⟨d,hd⟩ := hD
  have cnot0 : c ≠ 0 := by
    intro he
    subst c
    exact h.no_S_reaches_C_quote 0 hc Relation.ReflTransGen.refl
  have cnot1 : c ≠ 1 := by
    intro he
    subst c
    exact (not_lt_of_ge (h.root_C_paid d hd)) hc
  have dnot0 : d ≠ 0 := by
    intro he
    subst d
    exact (not_lt_of_ge (h.root_D_paid c hc)) hd
  have dnot1 : d ≠ 1 := by
    intro he
    subst d
    exact h.no_T_reaches_D_quote 1 hd Relation.ReflTransGen.refl
  have hcd : c ≠ d := by
    intro he
    subst d
    exact h.no_T_reaches_D_quote c hd (h.T_reaches_C_quote c hc)
  fin_cases c
  · exact False.elim (cnot0 rfl)
  · exact False.elim (cnot1 rfl)
  · fin_cases d
    · exact False.elim (dnot0 rfl)
    · exact False.elim (dnot1 rfl)
    · exact False.elim (hcd rfl)
    · exact h.complete_reversed_hard hc hd
  · fin_cases d
    · exact False.elim (dnot0 rfl)
    · exact False.elim (dnot1 rfl)
    · exact complete_scalar_singleton_hard ⟨h,hd,hc⟩
    · exact False.elim (hcd rfl)

end Pro22TwoClans
