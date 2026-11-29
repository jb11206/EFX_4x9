import Pro4AllShared.EightGraphD
import Pro4AllShared.EightGraphDirectC
import Pro4AllShared.EightGraphThreeC

/-!
# Exhaustive unsafe triple-source dispatch

The selected pair debt is reduced to its actual zero terminal at the triple
owner. The one explicit input is the separately proved indirect C graph
endpoint, instantiated in EightUnsafeCompletion. Every other unsafe row is discharged by the existing D or sole-bare
graph adapters. No numerical cash premise is supplied by this dispatcher.
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem exists_fourth_physical_agent (A B C : Agent)
    (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    ∃ D : Agent, D ≠ A ∧ D ≠ B ∧ D ≠ C := by
  fin_cases A <;> fin_cases B <;> fin_cases C <;>
    norm_num at * <;> decide

/-- In the four physical roles, a non-direct path from B to the bare
holder must pass through the other pair holder. -/
theorem EightMaximum.path_to_bare_via_pair
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x : Good}
    (hm : EightMaximum v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t)
    (hDr : D ≠ r) (hDt : D ≠ t) (hBD : B ≠ D)
    (hT : SeedSource v X t)
    (hr : Relation.ReflTransGen (StrictWholeEnvy v X) B r)
    (hNoBC : ¬ StrictWholeEnvy v X B r) :
    StrictWholeEnvy v X B D ∧ StrictWholeEnvy v X D r := by
  have hroles := four_agent_roles_exhaust t B r D hBt.symm hm.state.triple_ne
    hDt.symm hBr hBD hDr.symm
  have hp : Relation.TransGen (StrictWholeEnvy v X) B r := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hr with heq | hp
    · exact False.elim (hBr heq.symm)
    · exact hp
  cases hp with
  | single h => exact False.elim (hNoBC h)
  | @tail k _ hp hk =>
    rcases hroles k with hh | hh | hh | hh
    · subst k
      exact False.elim (seedSource_no_transGen hT B hp)
    · subst k
      exact False.elim (hm.envy_acyclic B hp)
    · subst k
      exact False.elim (lt_irrefl _ hk)
    · subst k
      refine ⟨?_,hk⟩
      cases hp with
      | single h => exact h
      | @tail j _ hj hlast =>
        rcases hroles j with hh | hh | hh | hh
        · subst j
          exact False.elim (seedSource_no_transGen hT B hj)
        · subst j
          exact False.elim (hm.envy_acyclic B hj)
        · subst j
          exact False.elim (hm.envy_acyclic r
            (Relation.TransGen.tail (Relation.TransGen.single hlast) hk))
        · subst j
          exact False.elim (lt_irrefl _ hlast)

/-- Exhaustive unsafe T-source completion from original graph data.
No cash or width statement is a theorem parameter. -/
def IndirectUnsafeGraphTarget : Prop :=
  ∀ {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x p m₀ : Good},
    Nonnegative v → (∀ i, Favorite v i e) → IsLocalFloor v e f →
    EightMaximum v e f X r t x →
    B ≠ r → B ≠ t → D ≠ r → D ≠ t → B ≠ D →
    SeedSource v X t → SeedSource v X B →
    StrictWholeEnvy v X B D → StrictWholeEnvy v X D r →
    (¬ StrictWholeEnvy v X B r) →
    MarkDebt v X x B t p → MarkDebt v X x t r m₀ →
    (∀ i, i ≠ r → ∀ a ∈ X t, v i a + v i x ≤ value v i (X i)) →
    HasCompleteEFX v

theorem EightMaximum.unsafe_triple_source_complete_of_indirect
    (finish : IndirectUnsafeGraphTarget)
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hT : SeedSource v X t)
    (hunsafe : ∃ U m, MarkDebt v X x t U m) :
    HasCompleteEFX v := by
  classical
  by_contra hNo
  have hbare : ¬ SeedSource v X r :=
    fun hs => hNo (local_eight_bare_source_complete hn he hm.state hs)
  obtain ⟨B,K,p,hBr,hBt,hB,hBK,hreach⟩ :=
    hm.exists_selected_pair_source_debt hn he hf hNo hT
  have hKt : K = t :=
    hm.selected_debtor_eq_triple_of_unsafe hn he hf hNo
      hT hBr hBt hB hBK hreach hunsafe
  have hPA : MarkDebt v X x B t p := by
    simpa only [hKt] using hBK
  obtain ⟨D,hDt,hDB,hDr⟩ :=
    exists_fourth_physical_agent t B r hBt.symm hm.state.triple_ne hBr
  have hBD : B ≠ D := hDB.symm
  have hroles := four_agent_roles_exhaust t B r D hBt.symm hm.state.triple_ne
    hDt.symm hBr hBD hDr.symm
  have hDsafe : ∀ a ∈ X t, v D a + v D x ≤ value v D (X D) := by
    intro a ha
    by_contra! hbad
    exact hNo (hm.complete_of_d_unsafe_zero_graph hn he hf
      hBr hBt hDr hDt hBD hT hB hPA ⟨hDt,ha,hbad⟩)
  have hSole : ∀ i, i ≠ r → ∀ a ∈ X t,
      v i a + v i x ≤ value v i (X i) := by
    intro i hir a ha
    rcases hroles i with hh | hh | hh | hh
    · subst i
      exact hm.triple_cone_mixed_paid hn he hf hNo
        (Relation.ReflTransGen.refl) ha
    · subst i
      exact hm.selected_pair_owner_triple_mixed_paid hn he hf hNo hBr hBt hB
        hPA (Relation.ReflTransGen.refl) ha
    · exact False.elim (hir hh)
    · subst i
      exact hDsafe a ha
  obtain ⟨U,m,hTU⟩ := hunsafe
  have hUr : U = r := by
    by_contra hne
    exact (not_lt_of_ge (hSole U hne m hTU.2.1)) hTU.2.2
  have hCU : MarkDebt v X x t r m := by
    simpa only [hUr] using hTU
  have noTR : ¬ Relation.ReflTransGen (StrictWholeEnvy v X) t r := by
    intro hp
    exact hNo (hm.complete_of_triple_mark_gain_reach hn he hf hp hCU.2.1 hCU.2.2)
  by_cases hD : SeedSource v X D
  · have hsource : ∀ i, i ≠ r → SeedSource v X i := by
      intro i hir
      rcases hroles i with hh | hh | hh | hh
      · subst i
        exact hT
      · subst i
        exact hB
      · exact False.elim (hir hh)
      · subst i
        exact hD
    obtain ⟨S,hS,hSr⟩ := hm.some_source_reaches r
    rcases hroles S with hh | hh | hh | hh
    · subst S
      exact noTR hSr
    · subst S
      have hBC := reach_bare_edge_of_three_sources hsource hBr hSr
      exact hNo (hm.complete_of_three_source_sole_unsafe_bare_graph hn he hf
        hBr hBt hDr hDt hBD hT hB hD hBC hCU hSole)
    · subst S
      exact hbare hS
    · subst S
      have hDC := reach_bare_edge_of_three_sources hsource hDr hSr
      exact hNo (hm.complete_of_three_source_sole_unsafe_bare_graph hn he hf
        hDr hDt hBr hBt hBD.symm hT hD hB hDC hCU hSole)
  · have hpBR : Relation.ReflTransGen (StrictWholeEnvy v X) B r := by
      obtain ⟨S,hS,hSr⟩ := hm.some_source_reaches r
      rcases hroles S with hh | hh | hh | hh
      · subst S
        exact False.elim (noTR hSr)
      · simpa only [hh] using hSr
      · subst S
        exact False.elim (hbare hS)
      · subst S
        exact False.elim (hD hS)
    by_cases hBC : StrictWholeEnvy v X B r
    · exact hNo (hm.complete_of_direct_sole_unsafe_bare_graph hn he hf
        hBr hBt hDr hDt hBD hT hB hD hBC hPA hCU hSole)
    · obtain ⟨hBDedge,hDCedge⟩ :=
        hm.path_to_bare_via_pair hBr hBt hDr hDt hBD hT hpBR hBC
      exact hNo (finish hn he hf hm
        hBr hBt hDr hDt hBD hT hB hBDedge hDCedge hBC hPA hCU hSole)

#print axioms EightMaximum.unsafe_triple_source_complete_of_indirect

end Pro4AllShared
