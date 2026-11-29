import EFXFourThird.PathPerm

/-! Actual strict DAG and reachability lemmas for the pinned four-pair
    argument, including the complete one-source branch. -/

namespace EFXFourThird

open EFXThirdMethod.Foundation

private theorem lastD_append_cons {α : Type*} (U L : List α) (a z : α) :
    (U ++ a :: L).getLastD z = L.getLastD a := by
  induction U generalizing z with
  | nil => simp only [List.nil_append, List.getLastD_cons]
  | cons b U ih =>
    simp only [List.cons_append, List.getLastD_cons]
    exact ih b

theorem simple_chain_of_transGen
    {α : Type*} {R : α → α → Prop} {a b : α}
    (h : Relation.TransGen R a b) (hab : a ≠ b) :
    ∃ L : List α, (a :: L).Nodup ∧ List.IsChain R (a :: L) ∧ L.getLastD a = b := by
  classical
  revert hab
  induction h using Relation.TransGen.head_induction_on with
  | single h =>
    intro hne
    exact ⟨[b], by simp [hne], List.isChain_pair.mpr h, by simp only [List.getLastD_cons, List.getLastD_nil]⟩
  | @head a c hac hcb ih =>
    intro hne
    by_cases hcb' : c = b
    · subst c
      exact ⟨[b], by simp [hne], List.isChain_pair.mpr hac, by simp only [List.getLastD_cons, List.getLastD_nil]⟩
    obtain ⟨L, hnL, hcL, hlL⟩ := ih hcb'
    by_cases hamem : a ∈ c :: L
    · obtain ⟨U, M, hu⟩ := List.mem_iff_append.mp hamem
      have hlast : (c :: L).getLastD a = b := by
        rw [List.getLastD_cons, hlL]
      rw [hu, lastD_append_cons U M a a] at hlast
      rw [hu] at hnL hcL
      exact ⟨M, hnL.of_append_right, (List.isChain_append.mp hcL).2.1, hlast⟩
    · exact ⟨c :: L, List.nodup_cons.mpr ⟨hamem, hnL⟩,
        List.isChain_cons_cons.mpr ⟨hac, hcL⟩, by simpa only [List.getLastD_cons] using hlL⟩

theorem no_debt_along_reach
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good}
    {ρ s i : Agent} {g a : Good}
    (hm : PriorityMaximal v p ρ P g) (hd : MarkDebt v P g s i a) :
    ¬ Relation.ReflTransGen (StrictWholeEnvy v P) s i := by
  intro hr
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hr with heq | hpath
  · exact hd.1 heq
  · obtain ⟨L, hn, hc, hl⟩ := simple_chain_of_transGen hpath (Ne.symm hd.1)
    exact no_debt_along_simple_chain hm hd L hn hc hl

theorem envy_acyclic
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good}
    {ρ : Agent} {g : Good} (hm : PriorityMaximal v p ρ P g) :
    ∀ i : Agent, ¬ Relation.TransGen (StrictWholeEnvy v P) i i := by
  intro i h
  cases h with
  | single he =>
    exact lt_irrefl _ he
  | @tail j _ hr he =>
    have hne : i ≠ j := by
      intro hij
      subst j
      exact lt_irrefl _ he
    obtain ⟨L, hn, hc, hl⟩ := simple_chain_of_transGen hr hne
    exact no_simple_whole_envy_cycle hm i L hn hc (by simpa only [hl] using he)

theorem some_source_reaches
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good}
    {ρ : Agent} {g : Good} (hm : PriorityMaximal v p ρ P g) (i : Agent) :
    ∃ s, SeedSource v P s ∧ Relation.ReflTransGen (StrictWholeEnvy v P) s i := by
  classical
  let E := StrictWholeEnvy v P
  let R := Relation.TransGen E
  have : IsTrans Agent R := ⟨fun _ _ _ h1 h2 => h1.trans h2⟩
  have : Std.Irrefl R := ⟨envy_acyclic hm⟩
  have hw : WellFounded R := Finite.wellFounded_of_trans_of_irrefl R
  refine hw.induction (C := fun i => ∃ s, SeedSource v P s ∧ Relation.ReflTransGen E s i) i ?_
  intro j ih
  by_cases hsource : SeedSource v P j
  · exact ⟨j, hsource, Relation.ReflTransGen.refl⟩
  · have hex : ∃ k, E k j := by
      by_contra! h
      exact hsource h
    obtain ⟨k, hk⟩ := hex
    obtain ⟨s, hs, hr⟩ := ih k (Relation.TransGen.single hk)
    exact ⟨s, hs, Relation.ReflTransGen.tail hr hk⟩

/-- The exact one-source stratum of the pinned four-pair problem. -/
theorem pair_seed_unique_source
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good}
    {ρ : Agent} {g : Good} (hm : PriorityMaximal v p ρ P g)
    (hn : Nonnegative v) (hp : ∀ i, Favorite v i (p i))
    (hs : ∃! s, SeedSource v P s) :
    CanAppend v P g := by
  obtain ⟨s, hsource, huniq⟩ := hs
  rcases source_append_or_mark_debt v hn p hp P g hm.seed s hsource with hgood | hbad
  · exact ⟨s, hgood⟩
  · obtain ⟨i, a, hd⟩ := hbad
    obtain ⟨t, ht, hr⟩ := some_source_reaches hm i
    have htEq : t = s := huniq t ht
    subst t
    exact False.elim (no_debt_along_reach hm hd hr)

end EFXFourThird
