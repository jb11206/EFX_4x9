import Pro4AllShared.EightGraphThreeCLabels

/-!
# Complete original-physical three-source sole-unsafe-bare route

The selected pair's genuine marked debtor is acquired by the actual
append-or-debt theorem. It can only be T or the other pair source. In the
latter case a genuine other-pair debt must be at T: the two possible debt
circuits and the selected source's path to bare exclude all other rows.
The normalized physical closures discharge both cases. UNCHECKED SOURCE.
-/

set_option maxHeartbeats 0
set_option linter.unusedTactic false

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem EightMaximum.complete_of_three_source_sole_unsafe_bare_graph
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x m₀ : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t) (hDr : D ≠ r) (hDt : D ≠ t) (hBD : B ≠ D)
    (hT : SeedSource v X t) (hB : SeedSource v X B) (hD : SeedSource v X D)
    (hBC : StrictWholeEnvy v X B r)
    (hCU : MarkDebt v X x t r m₀)
    (hSole : ∀ i, i ≠ r → ∀ a ∈ X t, v i a + v i x ≤ value v i (X i)) :
    HasCompleteEFX v := by
  classical
  by_contra hNo
  have hroles := four_agent_roles_exhaust t B r D hBt.symm
    hm.state.triple_ne hDt.symm hBr hBD hDr.symm
  obtain ⟨K,p,hPK⟩ : ∃ K p, MarkDebt v X x B K p := by
    rcases hm.pair_source_append_or_debt hn hBr hBt hB with hFull | hd
    · exact False.elim (hNo hFull)
    · exact hd
  have hK : K = t ∨ K = D := by
    rcases hroles K with hh | hh | hh | hh
    · exact Or.inl hh
    · exact False.elim (hPK.1 hh)
    · subst K
      exact False.elim (hm.no_pair_debt_along_reach hn hf hBr hBt hPK
        (Relation.ReflTransGen.single hBC))
    · exact Or.inr hh
  rcases hK with hKt | hKD
  · subst K
    obtain ⟨a,haD,hQMax,hQTie⟩ := exists_fixed_physical_max v r (X D)
      ((EightFrame.ofLocal hm.state).nonempty D)
    exact hNo (hm.complete_of_three_c_actual_debts hn he hf
      hBr hBt hDr hDt hBD hT hB hD hBC hPK.2.1 haD
      (Or.inl ⟨hPK,hQMax⟩) hCU hSole)
  · subst K
    obtain ⟨J,a,hQJ⟩ : ∃ J a, MarkDebt v X x D J a := by
      rcases hm.pair_source_append_or_debt hn hDr hDt hD with hFull | hd
      · exact False.elim (hNo hFull)
      · exact hd
    have hJt : J = t := by
      rcases hroles J with hh | hh | hh | hh
      · exact hh
      · subst J
        exact False.elim (hm.no_mixed_two_pair_source_reach hn hf
          hBr hBt hDr hDt hD hPK hQJ (Relation.ReflTransGen.refl))
      · subst J
        exact False.elim (hm.no_mixed_two_pair_source_reach hn hf
          hBr hBt hDr hDt hD hPK hQJ (Relation.ReflTransGen.single hBC))
      · exact False.elim (hQJ.1 hh)
    subst J
    exact hNo (hm.complete_of_three_c_actual_debts hn he hf
      hBr hBt hDr hDt hBD hT hB hD hBC hPK.2.1 hQJ.2.1
      (Or.inr ⟨hPK,hQJ⟩) hCU hSole)

end Pro4AllShared

