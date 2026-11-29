import EFXFourThird.CrossedPaths

/-! Exhaust the source counts of the pinned four-paid-pair proof. -/

namespace EFXFourThird

open EFXThirdMethod.Foundation

private theorem source_avoided_in_chain
    {v : Valuation} {P : Agent → Finset Good}
    (t s : Agent) (L : List Agent) (ht : SeedSource v P t) (hst : s ≠ t)
    (hc : List.IsChain (StrictWholeEnvy v P) (s :: L)) : t ∉ s :: L := by
  induction L generalizing s with
  | nil => simp [Ne.symm hst]
  | cons b L ih =>
    obtain ⟨hsb, hbc⟩ := List.isChain_cons_cons.mp hc
    have hbt : b ≠ t := by intro h; subst b; exact ht s hsb
    intro hm
    rcases List.mem_cons.mp hm with hh | hh
    · exact hst hh.symm
    · exact ih b hbt hbc hh

private theorem strict_first_edge
    {v : Valuation} {P : Agent → Finset Good} {s u : Agent}
    (hsu : s ≠ u) (hReach : Relation.ReflTransGen (StrictWholeEnvy v P) s u)
    (hOnly : ∀ i, StrictWholeEnvy v P s i → i = u) :
    StrictWholeEnvy v P s u := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hReach with he | hp
  · exact False.elim (hsu he.symm)
  obtain ⟨L, _, hc, hlast⟩ := simple_chain_of_transGen hp hsu
  cases L with
  | nil => exact False.elim (hsu hlast)
  | cons b L =>
    have hs := (List.isChain_cons_cons.mp hc).1
    simpa only [hOnly b hs] using hs

private theorem no_source_debt_to_source_chain
    {v : Valuation} {P : Agent → Finset Good} {s u t : Agent}
    (hst : s ≠ t) (hsu : s ≠ u) (hsource : SeedSource v P t)
    (hr : Relation.ReflTransGen (StrictWholeEnvy v P) s u) :
    ∃ L : List Agent, (s :: L).Nodup ∧
      List.IsChain (StrictWholeEnvy v P) (s :: L) ∧ L.getLastD s = u ∧ t ∉ s :: L := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hr with he | hp
  · exact False.elim (hsu he.symm)
  obtain ⟨L, hn, hc, hlast⟩ := simple_chain_of_transGen hp hsu
  exact ⟨L, hn, hc, hlast, source_avoided_in_chain t s L hsource hst hc⟩

/-- Complete remaining two-source stratum: two source debtors are a cycle,
one source debtor gives a mixed path, and two nonsource debtors give the
two crossed direct paths and the pinned priority reorientation. -/
theorem pair_seed_two_sources
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good}
    {g : Good} {ρ s t : Agent} (hm : PriorityMaximal v p ρ P g)
    (hn : Nonnegative v) (hp : ∀ i, Favorite v i (p i)) (hst : s ≠ t)
    (hs : SeedSource v P s) (ht : SeedSource v P t)
    (honly : ∀ i, SeedSource v P i → i = s ∨ i = t) :
    CanAppend v P g := by
  classical
  by_contra hf
  have getDebt : ∀ i, SeedSource v P i → ∃ j a, MarkDebt v P g i j a := by
    intro i hi
    rcases source_append_or_mark_debt v hn p hp P g hm.seed i hi with hb | hd
    · exact False.elim (hf ⟨i, hb⟩)
    · exact hd
  obtain ⟨w, a, hdw⟩ := getDebt s hs
  obtain ⟨u, c, hdu⟩ := getDebt t ht
  have hrw : Relation.ReflTransGen (StrictWholeEnvy v P) t w := by
    obtain ⟨i, hi, hr⟩ := some_source_reaches hm w
    rcases honly i hi with hh | hh
    · subst i
      exact False.elim ((no_debt_along_reach hm hdw) hr)
    · subst i
      exact hr
  have hru : Relation.ReflTransGen (StrictWholeEnvy v P) s u := by
    obtain ⟨i, hi, hr⟩ := some_source_reaches hm u
    rcases honly i hi with hh | hh
    · subst i
      exact hr
    · subst i
      exact False.elim ((no_debt_along_reach hm hdu) hr)
  by_cases hwt : w = t
  · subst w
    by_cases hus : u = s
    · subst u
      exact debt_acyclic hm s (Relation.TransGen.tail
        (Relation.TransGen.single ⟨a, hdw⟩) ⟨c, hdu⟩)
    · obtain ⟨L, hnd, hc, hl, hno⟩ :=
        no_source_debt_to_source_chain hst (Ne.symm hus) ht hru
      exact no_mixed_two_source_chain hm hdw hdu L hnd hc hl hno
  by_cases hus : u = s
  · subst u
    obtain ⟨L, hnd, hc, hl, hno⟩ :=
      no_source_debt_to_source_chain hst.symm (Ne.symm hwt) hs hrw
    exact no_mixed_two_source_chain hm hdu hdw L hnd hc hl hno
  have huw : u ≠ w := by
    intro h
    rw [h] at hru
    exact no_debt_along_reach hm hdw hru
  have cover := four_rows_cover s t u w hst (Ne.symm hus) hdw.1.symm hdu.1.symm (Ne.symm hwt) huw
  have he_u : StrictWholeEnvy v P s u := by
    apply strict_first_edge (Ne.symm hus) hru
    intro i hi
    rcases cover i with h | h | h | h
    · subst i
      exact False.elim (lt_irrefl _ hi)
    · subst i
      exact False.elim (ht s hi)
    · exact h
    · subst i
      exact False.elim (no_debt_along_edge hm hdw hi)
  have he_w : StrictWholeEnvy v P t w := by
    apply strict_first_edge (Ne.symm hwt) hrw
    intro i hi
    rcases cover i with h | h | h | h
    · subst i
      exact False.elim (hs t hi)
    · subst i
      exact False.elim (lt_irrefl _ hi)
    · subst i
      exact False.elim (no_debt_along_edge hm hdu hi)
    · exact h
  by_cases hprio : ρ = u ∨ ρ = t
  · exact no_crossed_paths_priority hm hn hp hst (Ne.symm hus) hdw.1.symm hdu.1.symm
      (Ne.symm hwt) huw hs he_u he_w hdw hdu hprio
  · have hprime : ρ = w ∨ ρ = s := by
      rcases cover ρ with h | h | h | h
      · exact Or.inr h
      · exact False.elim (hprio (Or.inr h))
      · exact False.elim (hprio (Or.inl h))
      · exact Or.inl h
    exact no_crossed_paths_priority hm hn hp hst.symm (Ne.symm hwt) hdu.1.symm hdw.1.symm
      (Ne.symm hus) huw.symm ht he_w he_u hdu hdw hprime

/-- An actual source at the priority optimum can take the free good. -/
theorem priority_maximal_can_append
    {v : Valuation} {p : Agent → Good} {P : Agent → Finset Good} {g : Good}
    {ρ : Agent} (hm : PriorityMaximal v p ρ P g)
    (hn : Nonnegative v) (hp : ∀ i, Favorite v i (p i)) : CanAppend v P g := by
  classical
  by_cases hall : ∀ i, SeedSource v P i
  · exact pair_seed_all_sources hm hn hp hall
  by_cases hone : ∃! s, SeedSource v P s
  · exact pair_seed_unique_source hm hn hp hone
  by_cases hthree : ∃! c, ¬ SeedSource v P c
  · obtain ⟨c, hc, hu⟩ := hthree
    apply pair_seed_three_sources hm hn hp hc
    intro i hi
    by_contra h
    exact hi (hu i h)
  obtain ⟨s, hs, _⟩ := some_source_reaches hm 0
  have hex : ∃ t, SeedSource v P t ∧ s ≠ t := by
    by_contra! h
    exact hone ⟨s, hs, fun t ht => (h t ht).symm⟩
  obtain ⟨t, ht, hst⟩ := hex
  push Not at hall
  obtain ⟨u, hu⟩ := hall
  have hex' : ∃ w, ¬ SeedSource v P w ∧ u ≠ w := by
    by_contra! h
    exact hthree ⟨u, hu, fun w hw => (h w hw).symm⟩
  obtain ⟨w, hw, huw⟩ := hex'
  have different (a b : Agent) (ha : SeedSource v P a) (hb : ¬ SeedSource v P b) :
      a ≠ b := by
    intro h
    exact hb (h ▸ ha)
  have cover := four_rows_cover s t u w hst (different s u hs hu) (different s w hs hw)
    (different t u ht hu) (different t w ht hw) huw
  apply pair_seed_two_sources hm hn hp hst hs ht
  intro i hi
  rcases cover i with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact False.elim (hu (h ▸ hi))
  · exact False.elim (hw (h ▸ hi))


/-- Published four-pair completion, retaining the designated row's initial
receipt even when it exceeds its literal favorite price. The returned shape is
exactly 2/2/2/3. No guarantee of retaining other rows' initial receipts is used. -/
theorem complete_four_paid_pairs_preserving_priority
    {v : Valuation} {p : Agent → Good} {P0 : Agent → Finset Good} {g0 : Good}
    (hn : Nonnegative v) (hp : ∀ i, Favorite v i (p i))
    (h0 : PairSeed v p P0 g0) (ρ : Agent) :
    ∃ X : Agent → Finset Good, Complete X ∧ LiteralEFX v X ∧
      (∃ s : Agent, ∀ i, (X i).card = if i = s then 3 else 2) ∧
      (∀ i, v i (p i) ≤ value v i (X i)) ∧
      value v ρ (P0 ρ) ≤ value v ρ (X ρ) := by
  obtain ⟨P, g, hm⟩ := exists_priority_maximal v p ρ P0 g0 h0
  obtain ⟨s, hc, he⟩ := priority_maximal_can_append hm hn hp
  have hmono : ∀ i, value v i (P i) ≤ value v i (appendFree P s g i) := by
    intro i
    by_cases hi : i = s
    · subst i
      simp only [appendFree, ite_true]
      rw [value_insert v s g (P s) (hm.seed.free s)]
      linarith [hn s g]
    · simp [appendFree, hi]
  refine ⟨appendFree P s g, hc, he, ⟨s, ?_⟩,
    fun i => (hm.seed.native i).trans (hmono i), (hm.priority P0 g0 h0).trans (hmono ρ)⟩
  · intro i
    by_cases hi : i = s
    · subst i
      simp [appendFree, Finset.card_insert_of_notMem (hm.seed.free s), hm.seed.size]
    · simp [appendFree, hi, hm.seed.size]

/-- The published four-native-pairs completion, without an extra floor. -/
theorem complete_four_paid_pairs
    {v : Valuation} {p : Agent → Good} {P0 : Agent → Finset Good} {g0 : Good}
    (hn : Nonnegative v) (hp : ∀ i, Favorite v i (p i))
    (h0 : PairSeed v p P0 g0) : HasCompleteEFX v := by
  obtain ⟨X, hC, hE, _⟩ := complete_four_paid_pairs_preserving_priority hn hp h0 0
  exact ⟨X, hC, hE⟩

end EFXFourThird
