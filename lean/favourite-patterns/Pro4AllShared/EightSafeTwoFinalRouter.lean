import Pro4AllShared.EightGraphSafeTwoStrictGoal
import Pro4AllShared.EightSafeTwoDirectIsolatedPro
import Pro4AllShared.EightSafeTwoPairEndpointPro

/-!
# Weak-price refund case dispatch against the two Pro proof leaves

This interface leaves exactly the explicitly named bare endpoint with a
nonsource original Q owner. All other routes use exact physical proofs.
The stated bare-nonsource target is not an axiom or a theorem here.
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

def SafeTwoBareNonsourceTarget : Prop :=
  ∀ {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B : Agent} {x p q m : Good},
    Nonnegative v → (∀ i, Favorite v i e) → IsLocalFloor v e f →
    EightMaximum v e f X r t x → SeedSource v X t →
    B ≠ r → B ≠ t → SeedSource v X B →
    X B = {p,q} → p ≠ q → v B x ≤ v B q →
    (∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i)) →
    m ∈ X t →
    value v B (X B) < value v B (insert x ((X t).erase m)) →
    MarkDebt v X x B r p →
    Relation.TransGen (StrictWholeEnvy v X) t r →
    ∀ (σ : Equiv.Perm Agent), σ r = t → σ B = B →
    (∀ i, i ≠ r → σ i ≠ i → StrictWholeEnvy v X i (σ i)) →
    ∀ (i : Agent), i ≠ B → i ≠ r → i ≠ σ.symm r →
    ¬ SeedSource v X (σ i) →
    ∀ a ∈ (X t).erase m,
      value v i (X (σ i)) < v i q + v i a → HasCompleteEFX v

private theorem t_path_to_other_pair
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x : Good}
    (hm : EightMaximum v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t) (hDr : D ≠ r) (hDt : D ≠ t) (hBD : B ≠ D)
    (hB : SeedSource v X B)
    (hpath : Relation.TransGen (StrictWholeEnvy v X) t D) :
    StrictWholeEnvy v X t D ∨ (StrictWholeEnvy v X t r ∧ StrictWholeEnvy v X r D) := by
  have hroles := four_agent_roles_exhaust t B r D hBt.symm hm.state.triple_ne
    hDt.symm hBr hBD hDr.symm
  cases hpath with
  | single h => exact Or.inl h
  | @tail k _ hp hk =>
    rcases hroles k with hh | hh | hh | hh
    · subst k
      exact False.elim (hm.envy_acyclic t hp)
    · subst k
      exact False.elim (seedSource_no_transGen hB t hp)
    · subst k
      refine Or.inr ⟨?_,hk⟩
      cases hp with
      | single h => exact h
      | @tail j _ hj hlast =>
        rcases hroles j with hh | hh | hh | hh
        · subst j
          exact False.elim (hm.envy_acyclic t hj)
        · subst j
          exact False.elim (seedSource_no_transGen hB t hj)
        · subst j
          exact False.elim (lt_irrefl _ hlast)
        · subst j
          exact False.elim (hm.envy_acyclic D
            (Relation.TransGen.tail (Relation.TransGen.single hlast) hk))
    · subst k
      exact False.elim (lt_irrefl _ hk)

theorem safeTwoWeak_of_bare_nonsource
    (bareFinish : SafeTwoBareNonsourceTarget) : SafeTwoWeakQTarget := by
  intro v e f X r t B K x p q m hn he hf hm hT hBr hBt hB
    hP hpq hRefund hmixed hmT hcrop hpair hpath
    σ hσK hσB hstrict i hiB hiK hiBare a ha hdebt
  have hKt : K ≠ t := by
    intro ht
    subst K
    exact hm.envy_acyclic t hpath
  by_cases hKr : K = r
  · subst K
    by_cases hD : SeedSource v X (σ i)
    · let D := σ i
      have hDt : D ≠ t := by
        intro hh
        exact hiK (σ.injective (hh.trans hσK.symm))
      have hDr : D ≠ r := by
        intro hh
        apply hiBare
        apply σ.injective
        simpa using hh
      have hDB : D ≠ B := by
        intro hh
        exact hiB (σ.injective (hh.trans hσB.symm))
      have hiD : i = D := by
        by_contra hh
        exact hD i (hstrict i hiK (Ne.symm hh))
      have hσi : σ i = i := hiD.symm
      have hσD : σ D = D := by rwa [← hiD]
      have hroles := four_agent_roles_exhaust t B r D hBt.symm hm.state.triple_ne
        hDt.symm hBr hDB.symm hDr.symm
      have hσt : σ t = r := by
        have htfix : σ t ≠ t := by
          intro hh
          exact hm.state.triple_ne (σ.injective (hh.trans hσK.symm))
        rcases hroles (σ t) with h | h | h | h
        · exact False.elim (htfix h)
        · exact False.elim (hBt (σ.injective (h.trans hσB.symm)).symm)
        · exact h
        · exact False.elim (hDt (σ.injective (h.trans hσD.symm)).symm)
      have hpathDirect : StrictWholeEnvy v X t r := by
        simpa only [hσt] using hstrict t hm.state.triple_ne
          (by rw [hσt]; exact hm.state.triple_ne.symm)
      have hDdebt : value v D (X D) < v D q + v D a := by
        rw [← hiD]
        simpa only [hσi] using hdebt
      by_cases hDF : v D e ≤ value v D (X D)
      · exact hm.complete_of_safe_direct_q_atom hn he hf hT
          hBr hBt hDr hDt hDB.symm hD hmixed hmT ha hP hpq hpair hpathDirect hDF hDdebt
      have hDToBare : StrictWholeEnvy v X D r := by
        simpa [StrictWholeEnvy, hm.state.bare, value] using lt_of_not_ge hDF
      rcases hm.pair_source_append_or_debt hn hDr hDt hD with
        hfull | ⟨J,d,hd⟩
      · exact hfull
      rcases hroles J with hJ | hJ | hJ | hJ
      · subst J
        exact threePairPath_complete hn he hf hm hT
          hDr hDt hBr hBt hDB hD hB hmixed hmT hcrop hpair hd
          (Relation.TransGen.single hDToBare)
      · subst J
        exact False.elim (hm.no_mixed_two_pair_source_reach hn hf
          hDr hDt hBr hBt hB hd hpair (Relation.ReflTransGen.single hDToBare))
      · subst J
        exact False.elim (hm.no_pair_debt_along_reach hn hf hDr hDt hd
          (Relation.ReflTransGen.single hDToBare))
      · subst J
        exact False.elim (hd.1 rfl)
    · exact bareFinish hn he hf hm hT hBr hBt hB hP hpq hRefund
        hmixed hmT hcrop hpair hpath σ hσK hσB hstrict i hiB hiK hiBare hD a ha hdebt
  · exact hm.complete_of_safe_two_pair_endpoint_graph hn he hf hT hBr hBt
      hKr hmixed hmT hcrop hpair hB
      (t_path_to_other_pair hm hBr hBt hKr hKt hpair.1.symm hB hpath)

theorem safeZeroOne_of_bare_nonsource
    (bareFinish : SafeTwoBareNonsourceTarget) : SafeZeroOneCompletion :=
  safeZeroOne_completion_of_remaining_two
    (safeTwo_of_weak_q (safeTwoWeak_of_bare_nonsource bareFinish))

#print axioms safeTwoWeak_of_bare_nonsource
#print axioms safeZeroOne_of_bare_nonsource

end Pro4AllShared
