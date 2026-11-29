import Pro4AllShared.EightGraphUnsafe
import Pro4AllShared.EightDEntrance

/-! Complete graph adapters for direct and indirect unsafe D. Physical
refund names are sorted at the actual cashier. In the indirect case the
cashier is the original bare row and is not assumed T-mixed-safe before
the initial splice; that safety is derived inside the cash entrance. -/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem d_unsafe_pair_mixed_paid
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f reverseOld 2 0 8)
    (hNo : ¬ HasCompleteEFX v)
    (hT : SeedSource v reverseOld 0) (hB : SeedSource v reverseOld 1)
    (hPA : MarkDebt v reverseOld 8 1 0 4) (hDU : MarkDebt v reverseOld 8 0 3 1)
    (i : Agent) (hi : i ≠ 0) (p : Good) (hp : p ∈ reverseOld 1) :
    v i p + v i 8 ≤ value v i (reverseOld i) := by
  have hsources : ∀ S, SeedSource v reverseOld S → S = 0 ∨ S = 1 := by
    intro S hS
    fin_cases S
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact False.elim (hNo (local_eight_bare_source_complete hn he hm.state hS))
    · exact False.elim (hNo (hm.complete_of_other_pair_source_unsafe hn he hf
        (by decide) (by decide) (by decide) (by decide) (by decide)
        hT hB hS hPA (Relation.ReflTransGen.refl) hDU))
  exact hm.pair_mixed_paid_off_triple_of_two_sources_unsafe hn he hf hNo hT
    (by decide) (by decide) hB hsources ⟨3,1,hDU⟩ i hi p hp

theorem d_direct_complete_of_normalized_graph
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f reverseOld 2 0 8)
    (hT : SeedSource v reverseOld 0) (hB : SeedSource v reverseOld 1)
    (hPA : MarkDebt v reverseOld 8 1 0 4) (hDU : MarkDebt v reverseOld 8 0 3 1)
    (hBD : StrictWholeEnvy v reverseOld 1 3)
    (horder : v 1 3 ≤ v 1 2) : HasCompleteEFX v := by
  classical
  by_contra hNo
  have hPair := d_unsafe_pair_mixed_paid hn he hf hm hNo hT hB hPA hDU
  have hAQ : value v 0 ({6,7} : Finset Good) ≤ value v 0 {1,2,3} := by
    by_contra! hbad
    have hp : Relation.ReflTransGen (StrictWholeEnvy v reverseOld) 0 3 := by
      apply Relation.ReflTransGen.single
      simpa [StrictWholeEnvy, reverseOld] using hbad
    exact hNo (hm.complete_of_triple_mark_gain_reach hn he hf hp hDU.2.1 hDU.2.2)
  have hA : ∀ g ∈ ({1,2,3} : Finset Good),
      v 0 g + v 0 8 ≤ value v 0 {1,2,3} := by
    intro g hg
    simpa [reverseOld] using hm.triple_cone_mixed_paid hn he hf hNo
      (Relation.ReflTransGen.refl) (show g ∈ reverseOld 0 by simpa [reverseOld] using hg)
  have hDP : v 3 4 + v 3 8 ≤ value v 3 ({6,7} : Finset Good) := by
    simpa [reverseOld] using hPair 3 (by decide) 4 (by simp [reverseOld])
  have hCP : v 2 4 + v 2 8 ≤ v 2 0 := by
    simpa [reverseOld, value] using hPair 2 (by decide) 4 (by simp [reverseOld])
  have hBP : v 1 4 + v 1 8 ≤ value v 1 (reverseOld 1) :=
    hPair 1 (by decide) 4 (by simp [reverseOld])
  have hD6 : v 3 8 ≤ v 3 6 := hm.pair_free_price_le_atom hn hf
    (by decide) (by decide) (show (6 : Good) ∈ reverseOld 3 by simp [reverseOld])
  have hD7 : v 3 8 ≤ v 3 7 := hm.pair_free_price_le_atom hn hf
    (by decide) (by decide) (show (7 : Good) ∈ reverseOld 3 by simp [reverseOld])
  have ctx : DEntranceContext v f reverseOld 2 := {
    nonnegative := hn
    common := he
    local_floor := hf
    maximum := hm
    old_A := by simp [reverseOld]
    old_D := by simp [reverseOld]
    verifier_cap := by simp [reverseOld, value]
    prices := {
      triple_source := fun i => le_of_not_gt (hT i)
      pair_source := fun i => le_of_not_gt (hB i)
      a_pair_debt := by simpa [reverseOld] using hPA.2.2
      b_Q_gain := by simpa [StrictWholeEnvy, reverseOld] using hBD
      d_unsafe := by simpa [reverseOld] using hDU.2.2
      a_mixed_paid := hA
      d_pair_paid := hDP
      c_pair_paid := hCP
      b_pair_free_paid := hBP
      d_refunds := ⟨hD6,hD7⟩
      a_Q_cap := hAQ } }
  exact hNo (ctx.complete_ordered horder)

theorem d_indirect_complete_of_normalized_graph
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f) (hm : EightMaximum v 0 f reverseOld 2 0 8)
    (hT : SeedSource v reverseOld 0) (hB : SeedSource v reverseOld 1)
    (hPA : MarkDebt v reverseOld 8 1 0 4) (hDU : MarkDebt v reverseOld 8 0 3 1)
    (hBC : StrictWholeEnvy v reverseOld 1 2)
    (hCD : StrictWholeEnvy v reverseOld 2 3)
    (horder : v 2 3 ≤ v 2 2) : HasCompleteEFX v := by
  classical
  by_contra hNo
  have hPair := d_unsafe_pair_mixed_paid hn he hf hm hNo hT hB hPA hDU
  have hBdef : value v 1 ({4,5} : Finset Good) < v 1 0 := by
    simpa [StrictWholeEnvy, reverseOld, value] using hBC
  have hAQ : value v 0 ({6,7} : Finset Good) ≤ value v 0 {1,2,3} := by
    by_contra! hbad
    have hp : Relation.ReflTransGen (StrictWholeEnvy v reverseOld) 0 3 := by
      apply Relation.ReflTransGen.single
      simpa [StrictWholeEnvy, reverseOld] using hbad
    exact hNo (hm.complete_of_triple_mark_gain_reach hn he hf hp hDU.2.1 hDU.2.2)
  have hA : ∀ g ∈ ({1,2,3} : Finset Good),
      v 0 g + v 0 8 ≤ value v 0 {1,2,3} := by
    intro g hg
    simpa [reverseOld] using hm.triple_cone_mixed_paid hn he hf hNo
      (Relation.ReflTransGen.refl) (show g ∈ reverseOld 0 by simpa [reverseOld] using hg)
  have hDP : v 3 4 + v 3 8 ≤ value v 3 ({6,7} : Finset Good) := by
    simpa [reverseOld] using hPair 3 (by decide) 4 (by simp [reverseOld])
  have hOldBPair : v 1 4 + v 1 8 ≤ value v 1 ({4,5} : Finset Good) := by
    simpa [reverseOld] using hPair 1 (by decide) 4 (by simp [reverseOld])
  have hOldCPair : v 2 4 + v 2 8 ≤ v 2 0 := by
    simpa [reverseOld, value] using hPair 2 (by decide) 4 (by simp [reverseOld])
  have hD6 : v 3 8 ≤ v 3 6 := hm.pair_free_price_le_atom hn hf
    (by decide) (by decide) (show (6 : Good) ∈ reverseOld 3 by simp [reverseOld])
  have hD7 : v 3 8 ≤ v 3 7 := hm.pair_free_price_le_atom hn hf
    (by decide) (by decide) (show (7 : Good) ∈ reverseOld 3 by simp [reverseOld])
  let σ : Equiv.Perm Agent := Equiv.swap 1 2
  have σ0 : σ 0 = 0 := by decide
  have σ1 : σ 1 = 2 := by decide
  have σ2 : σ 2 = 1 := by decide
  have σ3 : σ 3 = 3 := by decide
  have σs0 : σ.symm 0 = 0 := by decide
  have σs2 : σ.symm 2 = 1 := by decide
  let w := relabelValuation σ (Equiv.refl Good) v
  let Y := relabelAllocation σ (Equiv.refl Good) reverseOld
  have hW : EightMaximum w 0 (fun i => f (σ i)) Y 1 0 8 := by
    simpa [w, Y, σs0, σs2] using hm.relabel σ (Equiv.refl Good)
  have receipt (i : Agent) : value w i (Y i) = value v (σ i) (reverseOld (σ i)) :=
    value_relabel_receipt σ (Equiv.refl Good) v reverseOld i
  have ctx : DEntranceContext w (fun i => f (σ i)) Y 1 := by
    refine {
      nonnegative := relabel_nonnegative σ (Equiv.refl Good) hn
      common := by simpa using relabel_common_favorite σ (Equiv.refl Good) he
      local_floor := by simpa using relabel_local_floor σ (Equiv.refl Good) hf
      maximum := hW
      old_A := by simp [Y, relabelAllocation, σ0, σ3, reverseOld]
      old_D := by simp [Y, relabelAllocation, σ0, σ3, reverseOld]
      verifier_cap := ?_
      prices := {
        triple_source := ?_
        pair_source := ?_
        a_pair_debt := ?_
        b_Q_gain := ?_
        d_unsafe := ?_
        a_mixed_paid := ?_
        d_pair_paid := ?_
        c_pair_paid := ?_
        b_pair_free_paid := ?_
        d_refunds := ?_
        a_Q_cap := ?_ } }
    · rw [receipt]
      simpa [w, relabelValuation, σ0, σ1, σ2, σ3, reverseOld] using hBdef.le
    · intro i
      rw [receipt]
      simpa [w, relabelValuation, reverseOld, value] using (le_of_not_gt (hT (σ i)))
    · intro i
      rw [receipt]
      simpa [w, relabelValuation, reverseOld, value] using (le_of_not_gt (hB (σ i)))
    · simpa [w, relabelValuation, σ0, σ1, σ2, σ3, reverseOld, value] using hPA.2.2
    · rw [receipt]
      simpa [w, relabelValuation, σ0, σ1, σ2, σ3, StrictWholeEnvy, reverseOld, value] using hCD
    · simpa [w, relabelValuation, σ0, σ1, σ2, σ3, reverseOld, value] using hDU.2.2
    · intro g hg
      simpa [w, relabelValuation, σ0, σ1, σ2, σ3, value] using hA g hg
    · simpa [w, relabelValuation, σ0, σ1, σ2, σ3, value] using hDP
    · simpa [w, relabelValuation, σ0, σ1, σ2, σ3] using hOldBPair.trans hBdef.le
    · rw [receipt]
      simpa [w, relabelValuation, σ0, σ1, σ2, σ3, reverseOld, value] using hOldCPair
    · simpa [w, relabelValuation, σ0, σ1, σ2, σ3] using (show v 3 8 ≤ v 3 6 ∧ v 3 8 ≤ v 3 7 from ⟨hD6,hD7⟩)
    · simpa [w, relabelValuation, σ0, σ1, σ2, σ3, value] using hAQ
  have horder' : w 1 3 ≤ w 1 2 := by simpa [w, relabelValuation, σ0, σ1, σ2, σ3] using horder
  exact hNo (unrelabel_complete_efx σ (Equiv.refl Good) (ctx.complete_ordered horder'))

/-- A source-to-D strict path in four roles is either direct or goes
through the only remaining row, the original bare favourite holder. -/
theorem EightMaximum.path_to_pair_direct_or_via_bare
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x : Good}
    (hm : EightMaximum v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t) (hDr : D ≠ r) (hDt : D ≠ t) (hBD : B ≠ D)
    (hT : SeedSource v X t)
    (hr : Relation.ReflTransGen (StrictWholeEnvy v X) B D) :
    StrictWholeEnvy v X B D ∨
      (StrictWholeEnvy v X B r ∧ StrictWholeEnvy v X r D) := by
  by_cases hdir : StrictWholeEnvy v X B D
  · exact Or.inl hdir
  have hroles := four_agent_roles_exhaust t B r D hBt.symm hm.state.triple_ne
    hDt.symm hBr hBD hDr.symm
  have hp : Relation.TransGen (StrictWholeEnvy v X) B D := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hr with heq | hp
    · exact False.elim (hBD heq.symm)
    · exact hp
  cases hp with
  | single h => exact False.elim (hdir h)
  | @tail k _ hp hk =>
    rcases hroles k with hh | hh | hh | hh
    · subst k
      exact False.elim (seedSource_no_transGen hT B hp)
    · subst k
      exact False.elim (hm.envy_acyclic B hp)
    · subst k
      refine Or.inr ⟨?_, hk⟩
      cases hp with
      | single h => exact h
      | @tail j _ hj hlast =>
        rcases hroles j with hh | hh | hh | hh
        · subst j
          exact False.elim (seedSource_no_transGen hT B hj)
        · subst j
          exact False.elim (hm.envy_acyclic B hj)
        · subst j
          exact False.elim (lt_irrefl _ hlast)
        · subst j
          exact False.elim (hm.envy_acyclic D
            (Relation.TransGen.tail (Relation.TransGen.single hlast) hk))
    · subst k
      exact False.elim (lt_irrefl _ hk)

/-- Complete physical D-unsafe zero-debtor branch. This includes direct
B→D and indirect B→bare→D, even with simultaneous unsafe prices at bare. -/
theorem EightMaximum.complete_of_d_unsafe_zero_graph
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x p m : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t) (hDr : D ≠ r) (hDt : D ≠ t) (hBD : B ≠ D)
    (hT : SeedSource v X t) (hB : SeedSource v X B)
    (hPA : MarkDebt v X x B t p) (hDU : MarkDebt v X x t D m) : HasCompleteEFX v := by
  classical
  by_contra hNo
  have hbare : ¬ SeedSource v X r :=
    fun hs => hNo (local_eight_bare_source_complete hn he hm.state hs)
  have hDNot : ¬ SeedSource v X D := by
    intro hD
    exact hNo (hm.complete_of_other_pair_source_unsafe hn he hf
      hBr hBt hDr hDt hBD hT hB hD hPA (Relation.ReflTransGen.refl) hDU)
  have noTD : ¬ Relation.ReflTransGen (StrictWholeEnvy v X) t D := by
    intro hp
    exact hNo (hm.complete_of_triple_mark_gain_reach hn he hf hp hDU.2.1 hDU.2.2)
  have hroles := four_agent_roles_exhaust t B r D hBt.symm hm.state.triple_ne
    hDt.symm hBr hBD hDr.symm
  have hpBD : Relation.ReflTransGen (StrictWholeEnvy v X) B D := by
    obtain ⟨S, hS, hp⟩ := hm.some_source_reaches D
    rcases hroles S with hh | hh | hh | hh
    · subst S
      exact False.elim (noTD hp)
    · simpa only [hh] using hp
    · subst S
      exact False.elim (hbare hS)
    · subst S
      exact False.elim (hDNot hS)
  have finish (cashier : Agent)
      (hcase : (cashier = B ∧ StrictWholeEnvy v X B D) ∨
        (cashier = r ∧ StrictWholeEnvy v X B r ∧ StrictWholeEnvy v X r D)) :
      HasCompleteEFX v := by
    obtain ⟨a, ha⟩ := (EightFrame.ofLocal hm.state).nonempty D
    obtain ⟨ρ, γ, ρ0, ρ1, ρ2, ρ3, γ0, γ1, γ4, γ6, γ8, hAlloc, horder, _⟩ :=
      exists_triple_pair_labeling_ordered hm.state hBr hBt hDr hDt hBD hDU.2.1 hPA.2.1 ha cashier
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
    have hPA' : MarkDebt w reverseOld 8 1 0 4 := by
      have hh := (markDebt_relabel_iff ρ γ v X 8 1 0 4).mpr
        (by simpa only [ρ0, ρ1, γ4, γ8] using hPA)
      simpa only [hAlloc] using hh
    have hDU' : MarkDebt w reverseOld 8 0 3 1 := by
      have hh := (markDebt_relabel_iff ρ γ v X 8 0 3 1).mpr
        (by simpa only [ρ0, ρ3, γ1, γ8] using hDU)
      simpa only [hAlloc] using hh
    rcases hcase with ⟨hCash, hBDedge⟩ | ⟨hCash, hBCedge, hCDedge⟩
    · have hBD' : StrictWholeEnvy w reverseOld 1 3 := by
        have hh := (strictWholeEnvy_relabel_iff ρ γ v X 1 3).mpr
          (by simpa only [ρ1, ρ3] using hBDedge)
        simpa only [hAlloc] using hh
      have horder' : w 1 3 ≤ w 1 2 := by
        simpa only [w, relabelValuation, ρ1, hCash] using horder
      exact unrelabel_complete_efx ρ γ
        (d_direct_complete_of_normalized_graph hn' he' hf' hm' hT' hB' hPA' hDU' hBD' horder')
    · have hBC' : StrictWholeEnvy w reverseOld 1 2 := by
        have hh := (strictWholeEnvy_relabel_iff ρ γ v X 1 2).mpr
          (by simpa only [ρ1, ρ2] using hBCedge)
        simpa only [hAlloc] using hh
      have hCD' : StrictWholeEnvy w reverseOld 2 3 := by
        have hh := (strictWholeEnvy_relabel_iff ρ γ v X 2 3).mpr
          (by simpa only [ρ2, ρ3] using hCDedge)
        simpa only [hAlloc] using hh
      have horder' : w 2 3 ≤ w 2 2 := by
        simpa only [w, relabelValuation, ρ2, hCash] using horder
      exact unrelabel_complete_efx ρ γ
        (d_indirect_complete_of_normalized_graph hn' he' hf' hm' hT' hB' hPA' hDU' hBC' hCD' horder')
  rcases hm.path_to_pair_direct_or_via_bare hBr hBt hDr hDt hBD hT hpBD with hd | ⟨hBC,hCD⟩
  · exact hNo (finish B (Or.inl ⟨rfl,hd⟩))
  · exact hNo (finish r (Or.inr ⟨rfl,hBC,hCD⟩))

end Pro4AllShared
