import Pro4AllShared.EightGraphSafeCrossings
import Pro4AllShared.EightMovesSafeCircuits
import Pro4AllShared.EightGraphSafeOne

/-! Exhaustive globally safe triple-source routing.  Actual zero and
positive T-crop cash circuits are proved by physical fragment moves;
both positive paths are the two completed scalar crossings.  Exactly the
three opposite zero/one orientations remain explicit theorem parameters. -/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem strictPath_of_reflPath_ne
    {v : Valuation} {X : Agent → Finset Good} {a b : Agent}
    (hab : a ≠ b) (hp : Relation.ReflTransGen (StrictWholeEnvy v X) a b) :
    Relation.TransGen (StrictWholeEnvy v X) a b := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hp with heq | hp
  · exact False.elim (hab heq.symm)
  · exact hp

/-- Conditional only on the three precisely stated T-zero/pair-positive
physical circuits in `SafeZeroOneCompletion`. -/
theorem EightMaximum.safe_triple_source_complete
    (finish : SafeZeroOneCompletion)
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hT : SeedSource v X t)
    (hmixed : ∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i)) :
    HasCompleteEFX v := by
  classical
  by_contra hNo
  have hbare : ¬ SeedSource v X r :=
    fun hs => hNo (local_eight_bare_source_complete hn he hm.state hs)
  obtain ⟨B,K,p,hBr,hBt,hB,hBK,hTK⟩ :=
    hm.exists_selected_pair_source_debt hn he hf hNo hT
  obtain ⟨U,m,hUt,hmT,hcrop⟩ : ∃ U m, U ≠ t ∧ m ∈ X t ∧
      value v U (X U) < value v U (insert x ((X t).erase m)) := by
    rcases hm.triple_source_append_or_crop hn hT with hfull | hh
    · exact False.elim (hNo hfull)
    · exact hh
  have noTU := hm.safe_crop_not_reachable hmixed hmT hcrop
  obtain ⟨D,hD,hDU⟩ := hm.some_source_reaches U
  have hDt : D ≠ t := by
    intro hh
    subst D
    exact noTU hDU
  have hDr : D ≠ r := by intro hh; subst D; exact hbare hD
  by_cases hDB : D = B
  · subst D
    by_cases hKt : K = t
    · subst K
      exact hm.no_safe_two_source_crop_reach hn hf hT hBr hBt hmixed hmT hcrop hBK hDU
    by_cases hUB : U = B
    · subst U
      exact hNo (finish.two hn he hf hm hT hBr hBt hB hmixed hmT hcrop hBK
        (strictPath_of_reflPath_ne (Ne.symm hKt) hTK))
    · exact hNo (hm.complete_of_safe_two_positive_graph hn he hf hT hBr hBt hB
        hmixed hmT hcrop hBK hTK hDU hKt hUB)
  have hBD : B ≠ D := Ne.symm hDB
  have hroles := four_agent_roles_exhaust t B r D hBt.symm hm.state.triple_ne
    hDt.symm hBr hBD hDr.symm
  have hsource : ∀ i, i ≠ r → SeedSource v X i := by
    intro i hir
    rcases hroles i with hh | hh | hh | hh
    · simpa only [hh] using hT
    · simpa only [hh] using hB
    · exact False.elim (hir hh)
    · simpa only [hh] using hD
  have hKcases : K = t ∨ K = r := reach_eq_or_bare_of_three_sources hsource hTK
  have hUcases : U = D ∨ U = r := reach_eq_or_bare_of_three_sources hsource hDU
  obtain ⟨J,q,hDJ⟩ : ∃ J q, MarkDebt v X x D J q := by
    rcases hm.pair_source_append_or_debt hn hDr hDt hD with hfull | hh
    · exact False.elim (hNo hfull)
    · exact hh
  rcases hroles J with hJt | hJB | hJr | hJD
  · subst J
    exact hm.no_safe_two_source_crop_reach hn hf hT hDr hDt hmixed hmT hcrop hDJ hDU
  · subst J
    rcases hKcases with hKt | hKr
    · subst K
      exact hm.no_safe_three_source_crop_reach hn hf hBr hBt hDr hDt hBD
        hT hB hmixed hmT hcrop hDJ hBK hDU
    · subst K
      have hUD : U = D := by
        rcases hUcases with hh | hh
        · exact hh
        · subst U
          exact False.elim (noTU hTK)
      subst U
      exact hNo (finish.threeTPath hn he hf hm hT hBr hBt hDr hDt hBD hB hD
        hmixed hmT hcrop hDJ hBK
        (strictPath_of_reflPath_ne hm.state.triple_ne hTK))
  · subst J
    have noDr := hm.no_pair_debt_along_reach hn hf hDr hDt hDJ
    have hUD : U = D := by
      rcases hUcases with hh | hh
      · exact hh
      · subst U
        exact False.elim (noDr hDU)
    subst U
    obtain ⟨S,hS,hSr⟩ := hm.some_source_reaches r
    rcases hroles S with hSt | hSB | hSrEq | hSD
    · subst S
      exact hNo (finish.two hn he hf hm hT hDr hDt hD hmixed hmT hcrop hDJ
        (strictPath_of_reflPath_ne hm.state.triple_ne hSr))
    · subst S
      have hKt : K = t := by
        rcases hKcases with hh | hh
        · exact hh
        · subst K
          exact False.elim (hm.no_pair_debt_along_reach hn hf hBr hBt hBK hSr)
      subst K
      exact hNo (finish.threePairPath hn he hf hm hT hBr hBt hDr hDt hBD hB hD
        hmixed hmT hcrop hDJ hBK (strictPath_of_reflPath_ne hBr hSr))
    · subst S
      exact hbare hS
    · subst S
      exact noDr hSr
  · subst J
    exact hDJ.1 rfl

end Pro4AllShared
