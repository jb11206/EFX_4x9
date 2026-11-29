import Pro4AllShared.EightMovesShrink
import Pro4AllShared.EightGraphLabels
import Pro4AllShared.EightOtherUnsafe

/-! Complete three-source routing when the source other than the selected
P owner is unsafe. The graph facts and all cash-price premises are derived
from actual marked debts and the four-objective maximum. -/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem reach_eq_or_bare_of_three_sources
    {v : Valuation} {X : Agent → Finset Good} {r S K : Agent}
    (hsource : ∀ i, i ≠ r → SeedSource v X i)
    (hr : Relation.ReflTransGen (StrictWholeEnvy v X) S K) : K = S ∨ K = r := by
  by_cases hKr : K = r
  · exact Or.inr hKr
  · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hr with heq | hp
    · exact Or.inl heq
    · exact False.elim (seedSource_no_transGen (hsource K hKr) S hp)

theorem reach_bare_edge_of_three_sources
    {v : Valuation} {X : Agent → Finset Good} {r S : Agent}
    (hsource : ∀ i, i ≠ r → SeedSource v X i) (hSr : S ≠ r)
    (hr : Relation.ReflTransGen (StrictWholeEnvy v X) S r) :
    StrictWholeEnvy v X S r := by
  have hp : Relation.TransGen (StrictWholeEnvy v X) S r := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hr with heq | hp
    · exact False.elim (hSr heq.symm)
    · exact hp
  cases hp with
  | single h => exact h
  | @tail j _ hj hlast =>
    by_cases hjr : j = r
    · subst j
      exact False.elim (lt_irrefl _ hlast)
    · exact False.elim (seedSource_no_transGen (hsource j hjr) S hj)

theorem EightMaximum.other_pair_unsafe_graph
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D K : Agent} {x p m : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x) (hNo : ¬ HasCompleteEFX v)
    (hBr : B ≠ r) (hBt : B ≠ t) (hDr : D ≠ r) (hDt : D ≠ t) (hBD : B ≠ D)
    (hT : SeedSource v X t) (hB : SeedSource v X B) (hD : SeedSource v X D)
    (hBK : MarkDebt v X x B K p)
    (hr : Relation.ReflTransGen (StrictWholeEnvy v X) t K)
    (hTD : MarkDebt v X x t D m) :
    ∃ a, K = t ∧ MarkDebt v X x D r a ∧ StrictWholeEnvy v X B r := by
  classical
  have hbare : ¬ SeedSource v X r :=
    fun h => hNo (local_eight_bare_source_complete hn he hm.state h)
  have hroles := four_agent_roles_exhaust t B r D hBt.symm hm.state.triple_ne
    hDt.symm hBr hBD hDr.symm
  have hsource : ∀ i, i ≠ r → SeedSource v X i := by
    intro i hir
    rcases hroles i with hh | hh | hh | hh
    · simpa only [hh] using hT
    · simpa only [hh] using hB
    · exact False.elim (hir hh)
    · simpa only [hh] using hD
  have noDToT {J : Agent} {a : Good} (hd : MarkDebt v X x D J a) :
      ¬ Relation.ReflTransGen (StrictWholeEnvy v X) t J := by
    intro hp
    exact hNo (hm.complete_of_selected_pair_owner_unsafe hn he hf hDr hDt hD
      hd hp hTD.2.1 hTD.2.2)
  obtain ⟨J, a, hDJ⟩ : ∃ J a, MarkDebt v X x D J a := by
    rcases hm.pair_source_append_or_debt hn hDr hDt hD with hfull | hd
    · exact False.elim (hNo hfull)
    · exact hd
  have hBJ : Relation.ReflTransGen (StrictWholeEnvy v X) B J := by
    obtain ⟨S, hS, hSJ⟩ := hm.some_source_reaches J
    rcases hroles S with hh | hh | hh | hh
    · subst S
      exact False.elim (noDToT hDJ hSJ)
    · simpa only [hh] using hSJ
    · subst S
      exact False.elim (hbare hS)
    · subst S
      exact False.elim (hm.no_pair_debt_along_reach hn hf hDr hDt hDJ hSJ)
  have hJr : J = r := by
    rcases reach_eq_or_bare_of_three_sources hsource hBJ with hJB | hJr
    · subst J
      exact False.elim (hNo (hm.complete_of_unsafe_three_source_reach hn he hf
        hBr hBt hDr hDt hBD hB hD hTD hDJ hBK hr))
    · exact hJr
  subst J
  have hKt : K = t := by
    rcases reach_eq_or_bare_of_three_sources hsource hr with hKt | hKr
    · exact hKt
    · subst K
      exact False.elim (noDToT hDJ hr)
  exact ⟨a, hKt, hDJ, reach_bare_edge_of_three_sources hsource hBr hBJ⟩

/-- The normalized graph invoices imply every exact premise of the native
seven cash theorem in chapter 11. -/
theorem other_pair_unsafe_complete_of_normalized_graph
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f reverseOld 2 0 8)
    (hT : SeedSource v reverseOld 0) (hB : SeedSource v reverseOld 1)
    (hD : SeedSource v reverseOld 3)
    (hBA : MarkDebt v reverseOld 8 1 0 4)
    (hDC : MarkDebt v reverseOld 8 3 2 6)
    (hTD : MarkDebt v reverseOld 8 0 3 1)
    (hBC : StrictWholeEnvy v reverseOld 1 2) : HasCompleteEFX v := by
  classical
  by_contra hNo
  have noTC : ¬ Relation.ReflTransGen (StrictWholeEnvy v reverseOld) 0 2 := by
    intro hp
    exact hNo (hm.complete_of_selected_pair_owner_unsafe hn he hf
      (by decide) (by decide) hD hDC hp hTD.2.1 hTD.2.2)
  have hAF : v 0 0 ≤ value v 0 ({1,2,3} : Finset Good) := by
    by_contra! hbad
    apply noTC
    apply Relation.ReflTransGen.single
    simpa [StrictWholeEnvy, reverseOld, value] using hbad
  have hDF : v 3 0 ≤ value v 3 ({6,7} : Finset Good) := by
    by_contra! hbad
    apply hm.no_pair_debt_along_reach hn hf (by decide) (by decide) hDC
    apply Relation.ReflTransGen.single
    simpa [StrictWholeEnvy, reverseOld, value] using hbad
  have hDP : v 3 4 + v 3 8 ≤ value v 3 ({6,7} : Finset Good) := by
    by_contra! hbad
    have hd : MarkDebt v reverseOld 8 1 3 4 :=
      ⟨by decide, by simp [reverseOld], by simpa [reverseOld] using hbad⟩
    exact hm.no_mixed_two_pair_source_reach hn hf (by decide) (by decide)
      (by decide) (by decide) hD hd hDC (Relation.ReflTransGen.single hBC)
  have hCP : v 2 4 + v 2 8 ≤ v 2 0 := by
    simpa [reverseOld, value] using hm.pair_cone_mixed_paid hn hf
      (by decide) (by decide) (Relation.ReflTransGen.single hBC)
      (show (4 : Good) ∈ reverseOld 1 by simp [reverseOld])
  have hAM : v 0 1 + v 0 8 ≤ value v 0 ({1,2,3} : Finset Good) := by
    simpa [reverseOld] using hm.triple_cone_mixed_paid hn he hf hNo
      (Relation.ReflTransGen.refl)
      (show (1 : Good) ∈ reverseOld 0 by simp [reverseOld])
  have hRefund : v 3 8 ≤ v 3 7 :=
    hm.pair_free_price_le_atom hn hf (by decide) (by decide)
      (show (7 : Good) ∈ reverseOld 3 by simp [reverseOld])
  have pr : OtherPairUnsafePrices v := by
    refine ⟨?_, hAF, hDF, ?_, ?_, ?_, hAM, hDP, hCP, hRefund⟩
    · intro i
      exact le_of_not_gt (hT i)
    · simpa [reverseOld] using hBA.2.2
    · simpa [reverseOld, value] using hDC.2.2
    · simpa [reverseOld] using hTD.2.2
  exact hNo (other_pair_unsafe_complete hn he hf pr)

/-- Complete original-physical endpoint for the unsafe other pair source.
It derives the source circuit normal form, transports only by bijections,
and calls the proved original-price cash theorem. -/
theorem EightMaximum.complete_of_other_pair_source_unsafe
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D K : Agent} {x p m : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t) (hDr : D ≠ r) (hDt : D ≠ t) (hBD : B ≠ D)
    (hT : SeedSource v X t) (hB : SeedSource v X B) (hD : SeedSource v X D)
    (hBK : MarkDebt v X x B K p)
    (hr : Relation.ReflTransGen (StrictWholeEnvy v X) t K)
    (hTD : MarkDebt v X x t D m) : HasCompleteEFX v := by
  classical
  by_contra hNo
  obtain ⟨a, hKt, hDC, hBC⟩ := hm.other_pair_unsafe_graph hn he hf hNo
    hBr hBt hDr hDt hBD hT hB hD hBK hr hTD
  subst K
  obtain ⟨ρ, γ, ρ0, ρ1, ρ2, ρ3, γ0, γ1, γ4, γ6, γ8, hAlloc⟩ :=
    exists_triple_pair_labeling hm.state hBr hBt hDr hDt hBD hTD.2.1 hBK.2.1 hDC.2.1
  have γe : γ.symm e = 0 := by rw [← γ0]; simp
  have γx : γ.symm x = 8 := by rw [← γ8]; simp
  have ρr : ρ.symm r = 2 := by rw [← ρ2]; simp
  have ρt : ρ.symm t = 0 := by rw [← ρ0]; simp
  let w := relabelValuation ρ γ v
  have hn' : Nonnegative w := relabel_nonnegative ρ γ hn
  have he' : ∀ i, Favorite w i (0 : Good) := by
    simpa only [γe] using relabel_common_favorite ρ γ he
  have hf' : IsLocalFloor w 0 (fun i => f (ρ i)) := by
    simpa only [γe] using relabel_local_floor ρ γ hf
  have hm' : EightMaximum w 0 (fun i => f (ρ i)) reverseOld 2 0 8 := by
    simpa only [γe, γx, ρr, ρt, hAlloc] using hm.relabel ρ γ
  have hT' : SeedSource w reverseOld 0 := by
    have hh := (seedSource_relabel_iff ρ γ v X 0).mpr (by simpa only [ρ0] using hT)
    simpa only [hAlloc] using hh
  have hB' : SeedSource w reverseOld 1 := by
    have hh := (seedSource_relabel_iff ρ γ v X 1).mpr (by simpa only [ρ1] using hB)
    simpa only [hAlloc] using hh
  have hD' : SeedSource w reverseOld 3 := by
    have hh := (seedSource_relabel_iff ρ γ v X 3).mpr (by simpa only [ρ3] using hD)
    simpa only [hAlloc] using hh
  have hBA' : MarkDebt w reverseOld 8 1 0 4 := by
    have hh := (markDebt_relabel_iff ρ γ v X 8 1 0 4).mpr
      (by simpa only [ρ0, ρ1, γ4, γ8] using hBK)
    simpa only [hAlloc] using hh
  have hDC' : MarkDebt w reverseOld 8 3 2 6 := by
    have hh := (markDebt_relabel_iff ρ γ v X 8 3 2 6).mpr
      (by simpa only [ρ2, ρ3, γ6, γ8] using hDC)
    simpa only [hAlloc] using hh
  have hTD' : MarkDebt w reverseOld 8 0 3 1 := by
    have hh := (markDebt_relabel_iff ρ γ v X 8 0 3 1).mpr
      (by simpa only [ρ0, ρ3, γ1, γ8] using hTD)
    simpa only [hAlloc] using hh
  have hBC' : StrictWholeEnvy w reverseOld 1 2 := by
    have hh := (strictWholeEnvy_relabel_iff ρ γ v X 1 2).mpr
      (by simpa only [ρ1, ρ2] using hBC)
    simpa only [hAlloc] using hh
  exact hNo (unrelabel_complete_efx ρ γ
    (other_pair_unsafe_complete_of_normalized_graph hn' he' hf' hm' hT' hB' hD'
      hBA' hDC' hTD' hBC'))

end Pro4AllShared
