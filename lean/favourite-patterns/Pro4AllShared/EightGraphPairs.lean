import Pro4AllShared.EightMovesPairs

/-! Exact graph reduction when the old triple is not a strict source.
The only surviving graph data are the two actual positive crossed paths
and their two physical marked debts. No cash-price conclusion is assumed. -/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem four_agent_roles_exhaust (s q r t : Agent)
    (hsq : s ≠ q) (hsr : s ≠ r) (hst : s ≠ t)
    (hqr : q ≠ r) (hqt : q ≠ t) (hrt : r ≠ t) (i : Agent) :
    i = s ∨ i = q ∨ i = r ∨ i = t := by
  classical
  have hc : ({s,q,r,t} : Finset Agent).card = 4 := by
    simp [hsq, hsr, hst, hqr, hqt, hrt]
  have heq : ({s,q,r,t} : Finset Agent) = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
      (by rw [hc]; decide)
  have hi : i ∈ ({s,q,r,t} : Finset Agent) := by rw [heq]; simp
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hi

theorem seedSource_no_transGen
    {v : Valuation} {X : Agent → Finset Good} {s : Agent}
    (hs : SeedSource v X s) (i : Agent) :
    ¬ Relation.TransGen (StrictWholeEnvy v X) i s := by
  intro h
  cases h with
  | single hi => exact hs i hi
  | @tail j _ _ hj => exact hs j hj

theorem EightMaximum.two_pair_sources_of_triple_nonsource
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x) (hNo : ¬ HasCompleteEFX v)
    (ht : ¬ SeedSource v X t) :
    ∃ s q, s ≠ q ∧ s ≠ r ∧ s ≠ t ∧ q ≠ r ∧ q ≠ t ∧
      SeedSource v X s ∧ SeedSource v X q ∧
      ∀ j, SeedSource v X j → j = s ∨ j = q := by
  classical
  have hr : ¬ SeedSource v X r :=
    fun hs => hNo (local_eight_bare_source_complete hn he hm.state hs)
  obtain ⟨s, hs, _⟩ := hm.some_source_reaches r
  have hsr : s ≠ r := by intro h; subst s; exact hr hs
  have hst : s ≠ t := by intro h; subst s; exact ht hs
  have hex : ∃ q, SeedSource v X q ∧ q ≠ s := by
    by_contra! hu
    exact hNo (hm.unique_source_complete hn he hf ⟨s, hs, hu⟩)
  obtain ⟨q, hq, hqs⟩ := hex
  have hqr : q ≠ r := by intro h; subst q; exact hr hq
  have hqt : q ≠ t := by intro h; subst q; exact ht hq
  refine ⟨s, q, hqs.symm, hsr, hst, hqr, hqt, hs, hq, ?_⟩
  intro j hj
  rcases four_agent_roles_exhaust s q r t hqs.symm hsr hst hqr hqt
      hm.state.triple_ne.symm j with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · subst j
    exact False.elim (hr hj)
  · subst j
    exact False.elim (ht hj)

/-- With two sources and two distinct positive terminal cones, the four
physical roles leave no intermediate vertex in either strict path. -/
theorem EightMaximum.crossed_reach_implies_edges
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t s q : Agent} {x : Good}
    (hm : EightMaximum v e f X r t x)
    (hsq : s ≠ q) (hsr : s ≠ r) (hst : s ≠ t) (hqr : q ≠ r) (hqt : q ≠ t)
    (hs : SeedSource v X s) (hq : SeedSource v X q)
    (hsrPath : Relation.ReflTransGen (StrictWholeEnvy v X) s r)
    (hqtPath : Relation.ReflTransGen (StrictWholeEnvy v X) q t)
    (hnotST : ¬ Relation.ReflTransGen (StrictWholeEnvy v X) s t)
    (hnotQR : ¬ Relation.ReflTransGen (StrictWholeEnvy v X) q r) :
    StrictWholeEnvy v X s r ∧ StrictWholeEnvy v X q t := by
  have hroles := four_agent_roles_exhaust s q r t hsq hsr hst hqr hqt
    hm.state.triple_ne.symm
  have hpS : Relation.TransGen (StrictWholeEnvy v X) s r := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hsrPath with heq | hp
    · exact False.elim (hsr heq.symm)
    · exact hp
  have hpQ : Relation.TransGen (StrictWholeEnvy v X) q t := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hqtPath with heq | hp
    · exact False.elim (hqt heq.symm)
    · exact hp
  constructor
  · cases hpS with
    | single h => exact h
    | @tail k _ hp hk =>
      rcases hroles k with h | h | h | h
      · subst k
        exact False.elim (hm.envy_acyclic s hp)
      · subst k
        exact False.elim (seedSource_no_transGen hq s hp)
      · subst k
        exact False.elim (lt_irrefl _ hk)
      · subst k
        exact False.elim (hnotQR (Relation.ReflTransGen.tail hqtPath hk))
  · cases hpQ with
    | single h => exact h
    | @tail k _ hp hk =>
      rcases hroles k with h | h | h | h
      · subst k
        exact False.elim (seedSource_no_transGen hs q hp)
      · subst k
        exact False.elim (hm.envy_acyclic q hp)
      · subst k
        exact False.elim (hnotST (Relation.ReflTransGen.tail hsrPath hk))
      · subst k
        exact False.elim (lt_irrefl _ hk)

/-- Raw physical data for the completed nonsource-triple cash crossing.
The later normal form sends s,q,r,t to 0,1,2,3 respectively. -/
structure PairCrossedGraph (v : Valuation) (X : Agent → Finset Good)
    (r t : Agent) (x : Good) (s q : Agent) (a b : Good) : Prop where
  sources_ne : s ≠ q
  left_ne_bare : s ≠ r
  left_ne_triple : s ≠ t
  right_ne_bare : q ≠ r
  right_ne_triple : q ≠ t
  sourceP : SeedSource v X s
  sourceQ : SeedSource v X q
  pathP : StrictWholeEnvy v X s r
  pathQ : StrictWholeEnvy v X q t
  cashC : MarkDebt v X x q r b
  cashD : MarkDebt v X x s t a

theorem EightMaximum.pair_crossed_graph_of_triple_nonsource
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x) (hNo : ¬ HasCompleteEFX v)
    (ht : ¬ SeedSource v X t) :
    ∃ s q a b, PairCrossedGraph v X r t x s q a b := by
  classical
  obtain ⟨s, q, hsq, hsr, hst, hqr, hqt, hs, hq, hsource⟩ :=
    hm.two_pair_sources_of_triple_nonsource hn he hf hNo ht
  have debt (j : Agent) (hjr : j ≠ r) (hjt : j ≠ t) (hj : SeedSource v X j) :
      ∃ i a, MarkDebt v X x j i a := by
    rcases hm.pair_source_append_or_debt hn hjr hjt hj with hfull | hd
    · exact False.elim (hNo hfull)
    · exact hd
  obtain ⟨u, a, hsu⟩ := debt s hsr hst hs
  obtain ⟨w, b, hqw⟩ := debt q hqr hqt hq
  have hqU : Relation.ReflTransGen (StrictWholeEnvy v X) q u := by
    obtain ⟨j, hj, hp⟩ := hm.some_source_reaches u
    rcases hsource j hj with hj | hj
    · subst j
      exact False.elim (hm.no_pair_debt_along_reach hn hf hsr hst hsu hp)
    · simpa only [hj] using hp
  have hsW : Relation.ReflTransGen (StrictWholeEnvy v X) s w := by
    obtain ⟨j, hj, hp⟩ := hm.some_source_reaches w
    rcases hsource j hj with hj | hj
    · simpa only [hj] using hp
    · subst j
      exact False.elim (hm.no_pair_debt_along_reach hn hf hqr hqt hqw hp)
  have huq : u ≠ q := by
    intro huq
    subst u
    exact hm.no_mixed_two_pair_source_reach hn hf hsr hst hqr hqt hq hsu hqw hsW
  have hws : w ≠ s := by
    intro hws
    subst w
    exact hm.no_mixed_two_pair_source_reach hn hf hqr hqt hsr hst hs hqw hsu hqU
  have huw : u ≠ w := by
    intro huw
    subst u
    exact hm.no_pair_debt_along_reach hn hf hsr hst hsu hsW
  have hroles := four_agent_roles_exhaust s q r t hsq hsr hst hqr hqt
    hm.state.triple_ne.symm
  have hu : u = r ∨ u = t := by
    rcases hroles u with hh | hh | hh | hh
    · exact False.elim (hsu.1 hh)
    · exact False.elim (huq hh)
    · exact Or.inl hh
    · exact Or.inr hh
  have hw : w = r ∨ w = t := by
    rcases hroles w with hh | hh | hh | hh
    · exact False.elim (hws hh)
    · exact False.elim (hqw.1 hh)
    · exact Or.inl hh
    · exact Or.inr hh
  rcases hu with hu | hu
  · subst u
    have hwt : w = t := hw.resolve_left (Ne.symm huw)
    subst w
    have hnotQT := hm.no_pair_debt_along_reach hn hf hqr hqt hqw
    have hnotSR := hm.no_pair_debt_along_reach hn hf hsr hst hsu
    obtain ⟨hqrEdge, hstEdge⟩ := hm.crossed_reach_implies_edges
      hsq.symm hqr hqt hsr hst hq hs hqU hsW hnotQT hnotSR
    exact ⟨q, s, b, a, hsq.symm, hqr, hqt, hsr, hst, hq, hs,
      hqrEdge, hstEdge, hsu, hqw⟩
  · subst u
    have hwr : w = r := hw.resolve_right (Ne.symm huw)
    subst w
    have hnotST := hm.no_pair_debt_along_reach hn hf hsr hst hsu
    have hnotQR := hm.no_pair_debt_along_reach hn hf hqr hqt hqw
    obtain ⟨hsrEdge, hqtEdge⟩ := hm.crossed_reach_implies_edges
      hsq hsr hst hqr hqt hs hq hsW hqU hnotST hnotQR
    exact ⟨s, q, a, b, hsq, hsr, hst, hqr, hqt, hs, hq,
      hsrEdge, hqtEdge, hqw, hsu⟩

end Pro4AllShared
