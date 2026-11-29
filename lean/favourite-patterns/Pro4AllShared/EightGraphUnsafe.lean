import Pro4AllShared.EightGraphCrossings
import Pro4AllShared.EightGraphOther

/-! Every unresolved unsafe T-source lane has an actual zero-length P
debtor at T. A positive selected T-cone debtor is reduced to the proved
forward/reverse crossing or to the proved unsafe-other-source branch. -/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem EightMaximum.four_role_crossed_edges
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t A B C D : Agent} {x : Good}
    (hm : EightMaximum v e f X r t x)
    (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D)
    (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D)
    (hA : SeedSource v X A) (hB : SeedSource v X B)
    (hpAC : Relation.ReflTransGen (StrictWholeEnvy v X) A C)
    (hpBD : Relation.ReflTransGen (StrictWholeEnvy v X) B D)
    (hnotAD : ¬ Relation.ReflTransGen (StrictWholeEnvy v X) A D)
    (hnotBC : ¬ Relation.ReflTransGen (StrictWholeEnvy v X) B C) :
    StrictWholeEnvy v X A C ∧ StrictWholeEnvy v X B D := by
  have hroles := four_agent_roles_exhaust A B C D hAB hAC hAD hBC hBD hCD
  have hpA : Relation.TransGen (StrictWholeEnvy v X) A C := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hpAC with heq | hp
    · exact False.elim (hAC heq.symm)
    · exact hp
  have hpB : Relation.TransGen (StrictWholeEnvy v X) B D := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hpBD with heq | hp
    · exact False.elim (hBD heq.symm)
    · exact hp
  constructor
  · cases hpA with
    | single h => exact h
    | @tail k _ hp hk =>
      rcases hroles k with hh | hh | hh | hh
      · subst k
        exact False.elim (hm.envy_acyclic A hp)
      · subst k
        exact False.elim (seedSource_no_transGen hB A hp)
      · subst k
        exact False.elim (lt_irrefl _ hk)
      · subst k
        exact False.elim (hnotBC (Relation.ReflTransGen.tail hpBD hk))
  · cases hpB with
    | single h => exact h
    | @tail k _ hp hk =>
      rcases hroles k with hh | hh | hh | hh
      · subst k
        exact False.elim (seedSource_no_transGen hA B hp)
      · subst k
        exact False.elim (hm.envy_acyclic B hp)
      · subst k
        exact False.elim (hnotAD (Relation.ReflTransGen.tail hpAC hk))
      · subst k
        exact False.elim (lt_irrefl _ hk)

theorem EightMaximum.complete_of_positive_selected_debtor_and_unsafe
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B K U : Agent} {x p m : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hT : SeedSource v X t) (hBr : B ≠ r) (hBt : B ≠ t) (hB : SeedSource v X B)
    (hBK : MarkDebt v X x B K p)
    (hr : Relation.ReflTransGen (StrictWholeEnvy v X) t K) (hKt : K ≠ t)
    (hTU : MarkDebt v X x t U m) : HasCompleteEFX v := by
  classical
  by_contra hNo
  have hbare : ¬ SeedSource v X r :=
    fun hh => hNo (local_eight_bare_source_complete hn he hm.state hh)
  have hUB : U ≠ B := by
    intro hh
    subst U
    exact hNo (hm.complete_of_selected_pair_owner_unsafe hn he hf hBr hBt hB
      hBK hr hTU.2.1 hTU.2.2)
  have hUK : U ≠ K := by
    intro hh
    subst U
    exact hNo (hm.complete_of_triple_mark_gain_reach hn he hf hr hTU.2.1 hTU.2.2)
  have noTU : ¬ Relation.ReflTransGen (StrictWholeEnvy v X) t U := by
    intro hp
    exact hNo (hm.complete_of_triple_mark_gain_reach hn he hf hp hTU.2.1 hTU.2.2)
  have noBK := hm.no_pair_debt_along_reach hn hf hBr hBt hBK
  have hroles := four_agent_roles_exhaust t B K U hBt.symm hKt.symm hTU.1.symm
    hBK.1.symm hUB.symm hUK.symm
  have hBareRole : r = K ∨ r = U := by
    rcases hroles r with hh | hh | hh | hh
    · exact False.elim (hm.state.triple_ne hh.symm)
    · exact False.elim (hBr hh.symm)
    · exact Or.inl hh
    · exact Or.inr hh
  rcases hBareRole with hrK | hrU
  · subst K
    have hUr : U ≠ r := hUK
    have hUt : U ≠ t := hTU.1
    have hBU : B ≠ U := hUB.symm
    have hUNot : ¬ SeedSource v X U := by
      intro hU
      exact hNo (hm.complete_of_other_pair_source_unsafe hn he hf
        hBr hBt hUr hUt hBU hT hB hU hBK hr hTU)
    have hpBU : Relation.ReflTransGen (StrictWholeEnvy v X) B U := by
      obtain ⟨S, hS, hp⟩ := hm.some_source_reaches U
      rcases hroles S with hh | hh | hh | hh
      · subst S
        exact False.elim (noTU hp)
      · simpa only [hh] using hp
      · subst S
        exact False.elim (hbare hS)
      · subst S
        exact False.elim (hUNot hS)
    obtain ⟨hTR, hBUedge⟩ := hm.four_role_crossed_edges hBt.symm
      hm.state.triple_ne hUt.symm hBr hBU hUr.symm hT hB hr hpBU noTU noBK
    exact hNo (hm.complete_of_forward_crossed_graph hn he hf hBr hBt hUr hUt hBU
      hT hB hTR hBUedge hBK hTU)
  · subst U
    have hKr : K ≠ r := hUK.symm
    have hKB : K ≠ B := hBK.1
    have hKNot : ¬ SeedSource v X K := by
      intro hK
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hr with heq | hp
      · exact hKt heq
      · exact seedSource_no_transGen hK t hp
    have hpBR : Relation.ReflTransGen (StrictWholeEnvy v X) B r := by
      obtain ⟨S, hS, hp⟩ := hm.some_source_reaches r
      rcases hroles S with hh | hh | hh | hh
      · subst S
        exact False.elim (noTU hp)
      · simpa only [hh] using hp
      · subst S
        exact False.elim (hKNot hS)
      · subst S
        exact False.elim (hbare hS)
    obtain ⟨hTK, hBR⟩ := hm.four_role_crossed_edges hBt.symm hKt.symm
      hm.state.triple_ne hKB.symm hBr hKr hT hB hr hpBR noTU noBK
    exact hNo (hm.complete_of_reverse_crossed_graph hn he hf hBr hBt hKr hKt hKB.symm
      hT hB hTK hBR hTU hBK)

theorem EightMaximum.selected_debtor_eq_triple_of_unsafe
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B K : Agent} {x p : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x) (hNo : ¬ HasCompleteEFX v)
    (hT : SeedSource v X t) (hBr : B ≠ r) (hBt : B ≠ t) (hB : SeedSource v X B)
    (hBK : MarkDebt v X x B K p)
    (hr : Relation.ReflTransGen (StrictWholeEnvy v X) t K)
    (hunsafe : ∃ U m, MarkDebt v X x t U m) : K = t := by
  by_contra hKt
  obtain ⟨U, m, hTU⟩ := hunsafe
  exact hNo (hm.complete_of_positive_selected_debtor_and_unsafe hn he hf
    hT hBr hBt hB hBK hr hKt hTU)

/-- In the unresolved two-source unsafe lane, every true pair-source
mixed debt is at the original T owner. Thus all other literal Pmark+x
invoices are paid at their original receipts. -/
theorem EightMaximum.pair_mixed_paid_off_triple_of_two_sources_unsafe
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B : Agent} {x : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x) (hNo : ¬ HasCompleteEFX v)
    (hT : SeedSource v X t) (hBr : B ≠ r) (hBt : B ≠ t) (hB : SeedSource v X B)
    (hsources : ∀ S, SeedSource v X S → S = t ∨ S = B)
    (hunsafe : ∃ U m, MarkDebt v X x t U m)
    (i : Agent) (hit : i ≠ t) (p : Good) (hp : p ∈ X B) :
    v i p + v i x ≤ value v i (X i) := by
  by_contra! hbad
  have hiB : i ≠ B := by
    intro hh
    subst i
    have hpaid := hm.pair_cone_mixed_paid hn hf hBr hBt
      (Relation.ReflTransGen.refl) hp
    exact (not_lt_of_ge hpaid) hbad
  have hd : MarkDebt v X x B i p := ⟨hiB, hp, hbad⟩
  have hr : Relation.ReflTransGen (StrictWholeEnvy v X) t i := by
    obtain ⟨S, hS, hSi⟩ := hm.some_source_reaches i
    rcases hsources S hS with hh | hh
    · simpa only [hh] using hSi
    · subst S
      exact False.elim (hm.no_pair_debt_along_reach hn hf hBr hBt hd hSi)
  exact hit (hm.selected_debtor_eq_triple_of_unsafe hn he hf hNo
    hT hBr hBt hB hd hr hunsafe)

end Pro4AllShared
