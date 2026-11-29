import Pro4AllShared.EightMoves

/-!
# Strict graph and actual marked crops at the eight-state maximum

Whole-packet cycles are excluded by the four-objective maximum. Path
rotations use the checkpoint's literal path permutation. A cropped pair
keeps the old triple; a cropped triple invokes the proved seven revival.
No positivity assumption is used on a physical deleted good.
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem EightMaximum.no_whole_envy_permutation
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x : Good}
    (hm : EightMaximum v e f X r t x) (σ : Equiv.Perm Agent)
    (hmove : ∀ i, σ i ≠ i → StrictWholeEnvy v X i (σ i))
    (hne : ∃ i, σ i ≠ i) : False := by
  have hmono : ∀ i, value v i (X i) ≤ value v i (X (σ i)) := by
    intro i
    by_cases hi : σ i = i
    · rw [hi]
    · exact (hmove i hi).le
  have h8 := hm.state.reindex σ hmono
  have hsize : WeakMovePreservesSize v X (fun i => X (σ i)) := by
    intro i heq
    have hi : σ i = i := by
      by_contra hi
      exact (ne_of_lt (hmove i hi)) heq
    simp [hi]
  obtain ⟨i, hi⟩ := hne
  exact hm.no_strict_receipt_improvement h8 hmono hsize ⟨i, hmove i hi⟩

theorem EightMaximum.no_simple_whole_envy_cycle
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x : Good}
    (hm : EightMaximum v e f X r t x)
    (s : Agent) (L : List Agent) (hn : (s :: L).Nodup)
    (hc : List.IsChain (StrictWholeEnvy v X) (s :: L))
    (hclose : StrictWholeEnvy v X (L.getLastD s) s) : False := by
  have hlast : L.getLastD s ≠ s := by
    intro h
    rw [h] at hclose
    exact lt_irrefl _ hclose
  apply hm.no_whole_envy_permutation (pathPerm s L)
  · intro i hi
    by_cases hilast : i = L.getLastD s
    · subst i
      rw [pathPerm_last]
      exact hclose
    · have hmem : i ∈ s :: L := by
        by_contra hh
        exact hi (pathPerm_fix_outside s L i hh)
      exact pathPerm_strict_before_last v X s L hn hc i hmem hilast
  · refine ⟨L.getLastD s, ?_⟩
    rw [pathPerm_last]
    exact Ne.symm hlast

theorem EightMaximum.envy_acyclic
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x : Good}
    (hm : EightMaximum v e f X r t x) :
    ∀ i, ¬ Relation.TransGen (StrictWholeEnvy v X) i i := by
  intro i h
  cases h with
  | single he => exact lt_irrefl _ he
  | @tail j _ hr he =>
    have hij : i ≠ j := by intro h; subst j; exact lt_irrefl _ he
    obtain ⟨L, hnd, hc, hl⟩ := simple_chain_of_transGen hr hij
    exact hm.no_simple_whole_envy_cycle i L hnd hc (by simpa only [hl] using he)

theorem EightMaximum.some_source_reaches
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x : Good}
    (hm : EightMaximum v e f X r t x) (i : Agent) :
    ∃ s, SeedSource v X s ∧ Relation.ReflTransGen (StrictWholeEnvy v X) s i := by
  classical
  let E := StrictWholeEnvy v X
  let R := Relation.TransGen E
  have : IsTrans Agent R := ⟨fun _ _ _ h1 h2 => h1.trans h2⟩
  have : Std.Irrefl R := ⟨hm.envy_acyclic⟩
  have hw : WellFounded R := Finite.wellFounded_of_trans_of_irrefl R
  refine hw.induction (C := fun i => ∃ s, SeedSource v X s ∧
    Relation.ReflTransGen E s i) i ?_
  intro j ih
  by_cases hs : SeedSource v X j
  · exact ⟨j, hs, Relation.ReflTransGen.refl⟩
  · have hex : ∃ k, E k j := by by_contra! h; exact hs h
    obtain ⟨k, hk⟩ := hex
    obtain ⟨s, hs, hr⟩ := ih k (Relation.TransGen.single hk)
    exact ⟨s, hs, Relation.ReflTransGen.tail hr hk⟩

/-- Send a pure-pair source's actual mark with the free good to the end of
a strict whole-packet rotation. Every changed row strictly gains. -/
theorem EightMaximum.no_pair_mark_gain_permutation
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t s i : Agent} {x a : Good}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hsr : s ≠ r) (hst : s ≠ t) (ha : a ∈ X s)
    (σ : Equiv.Perm Agent) (hreturn : σ i = s)
    (hpath : ∀ j, j ≠ i → σ j ≠ j → StrictWholeEnvy v X j (σ j))
    (hgain : value v i (X i) < v i a + v i x) : False := by
  classical
  let Y := takeMarkWithFree (fun j => X (σ j)) i a x
  have hax : a ≠ x := by
    intro h
    subst a
    exact hm.state.inventory.free x (Finset.mem_singleton_self x) s ha
  have hiGain : value v i (X i) < value v i (Y i) := by
    simpa [Y, takeMarkWithFree, value, hax] using hgain
  have hmono : ∀ j, value v j (X j) ≤ value v j (Y j) := by
    intro j
    by_cases hji : j = i
    · subst j
      exact hiGain.le
    · by_cases hfix : σ j = j
      · simp [Y, takeMarkWithFree, hji, hfix]
      · simpa [Y, takeMarkWithFree, hji] using (hpath j hji hfix).le
  obtain ⟨y, hY⟩ := local_eight_pair_mark_move hn hf hm.state hsr hst ha
    σ hreturn hmono
  have hsize : WeakMovePreservesSize v X Y := by
    intro j heq
    have hji : j ≠ i := by
      intro h
      subst j
      exact (ne_of_lt hiGain) heq
    have hfix : σ j = j := by
      by_contra hfix
      have hlt : value v j (X j) < value v j (Y j) := by
        simpa [Y, takeMarkWithFree, hji, StrictWholeEnvy] using hpath j hji hfix
      exact (ne_of_lt hlt) heq
    simp [Y, takeMarkWithFree, hji, hfix]
  exact hm.no_strict_receipt_improvement hY hmono hsize ⟨i, hiGain⟩

theorem EightMaximum.no_pair_mark_gain_simple_chain
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t s i : Agent} {x a : Good}
    (hnn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hsr : s ≠ r) (hst : s ≠ t) (ha : a ∈ X s)
    (L : List Agent) (hn : (s :: L).Nodup)
    (hc : List.IsChain (StrictWholeEnvy v X) (s :: L))
    (hterminal : L.getLastD s = i)
    (hgain : value v i (X i) < v i a + v i x) : False := by
  apply hm.no_pair_mark_gain_permutation hnn hf hsr hst ha (pathPerm s L)
    (by rw [← hterminal, pathPerm_last]) ?_ hgain
  intro j hj hmove
  have hmem : j ∈ s :: L := by
    by_contra hnot
    exact hmove (pathPerm_fix_outside s L j hnot)
  exact pathPerm_strict_before_last v X s L hn hc j hmem
    (fun h => hj (h.trans hterminal))

theorem EightMaximum.no_pair_debt_along_reach
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t s i : Agent} {x a : Good}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hsr : s ≠ r) (hst : s ≠ t) (hd : MarkDebt v X x s i a) :
    ¬ Relation.ReflTransGen (StrictWholeEnvy v X) s i := by
  intro hr
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hr with heq | hpath
  · exact hd.1 heq
  · obtain ⟨L, hnd, hc, hl⟩ := simple_chain_of_transGen hpath (Ne.symm hd.1)
    exact hm.no_pair_mark_gain_simple_chain hn hf hsr hst hd.2.1
      L hnd hc hl hd.2.2

/-- A pair owner's actual free-good comparison is non-strict and valid
even if the replaced atom is worth zero. -/
theorem EightMaximum.pair_free_price_le_atom
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t i : Agent} {x a : Good}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hir : i ≠ r) (hit : i ≠ t) (ha : a ∈ X i) : v i x ≤ v i a := by
  by_contra! hgt
  have hcard : (X i).card = 2 := by simpa [hit] using hm.state.sizes i hir
  obtain ⟨b, hab, hpair⟩ := Seven.pair_repr (X i) hcard ha
  have hb : b ∈ X i := by simp [hpair]
  have hgain : value v i (X i) < v i b + v i x := by
    have hv : value v i (X i) = v i a + v i b := by simp [hpair, value, hab]
    rw [hv]
    linarith
  apply hm.no_pair_mark_gain_permutation hn hf hir hit hb (Equiv.refl Agent)
    rfl ?_ hgain
  intro j _ hj
  exact False.elim (hj rfl)

/-- Every actual marked mixed pair from a pair row is paid throughout its
strict cone, including the row itself. -/
theorem EightMaximum.pair_cone_mixed_paid
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t s i : Agent} {x a : Good}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hsr : s ≠ r) (hst : s ≠ t)
    (hr : Relation.ReflTransGen (StrictWholeEnvy v X) s i) (ha : a ∈ X s) :
    v i a + v i x ≤ value v i (X i) := by
  by_contra! hgain
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hr with heq | hpath
  · subst i
    apply hm.no_pair_mark_gain_permutation hn hf hsr hst ha (Equiv.refl Agent)
      rfl ?_ hgain
    intro j _ hj
    exact False.elim (hj rfl)
  · by_cases hsi : s = i
    · subst i
      exact hm.envy_acyclic s hpath
    · obtain ⟨L, hnd, hc, hl⟩ := simple_chain_of_transGen hpath hsi
      exact hm.no_pair_mark_gain_simple_chain hn hf hsr hst ha L hnd hc hl hgain

/-- Cropping the old triple along a strict path makes a seven-state and
strictly improves the original triple holder before revival. -/
theorem EightMaximum.complete_of_triple_mark_gain_permutation
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t i : Agent} {x a : Good}
    (hn : Nonnegative v) (he : ∀ j, Favorite v j e)
    (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x) (ha : a ∈ X t)
    (σ : Equiv.Perm Agent) (hreturn : σ i = t)
    (hpath : ∀ j, j ≠ i → σ j ≠ j → StrictWholeEnvy v X j (σ j))
    (hgain : value v i (X i) < v i a + v i x) : HasCompleteEFX v := by
  classical
  let Y := takeMarkWithFree (fun j => X (σ j)) i a x
  have hax : a ≠ x := by
    intro h
    subst a
    exact hm.state.inventory.free x (Finset.mem_singleton_self x) t ha
  have hiGain : value v i (X i) < value v i (Y i) := by
    simpa [Y, takeMarkWithFree, value, hax] using hgain
  have hmono : ∀ j, value v j (X j) ≤ value v j (Y j) := by
    intro j
    by_cases hji : j = i
    · subst j
      exact hiGain.le
    · by_cases hfix : σ j = j
      · simp [Y, takeMarkWithFree, hji, hfix]
      · simpa [Y, takeMarkWithFree, hji] using (hpath j hji hfix).le
  have h7 := local_seven_triple_mark_move hn hf hm.state ha σ hreturn hmono
  have htGain : value v t (X t) < value v t (Y t) := by
    by_cases hti : t = i
    · simpa [hti] using hiGain
    · have htMove : σ t ≠ t := by
        intro hfix
        exact hti (σ.injective (hfix.trans hreturn.symm))
      simpa [Y, takeMarkWithFree, hti, StrictWholeEnvy] using hpath t hti htMove
  exact hm.complete_of_monotone_seven hn he hf h7 hmono htGain

theorem EightMaximum.complete_of_triple_mark_gain_simple_chain
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t i : Agent} {x a : Good}
    (hnn : Nonnegative v) (he : ∀ j, Favorite v j e)
    (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x) (ha : a ∈ X t)
    (L : List Agent) (hn : (t :: L).Nodup)
    (hc : List.IsChain (StrictWholeEnvy v X) (t :: L))
    (hterminal : L.getLastD t = i)
    (hgain : value v i (X i) < v i a + v i x) : HasCompleteEFX v := by
  apply hm.complete_of_triple_mark_gain_permutation hnn he hf ha (pathPerm t L)
    (by rw [← hterminal, pathPerm_last]) ?_ hgain
  intro j hj hmove
  have hmem : j ∈ t :: L := by
    by_contra hnot
    exact hmove (pathPerm_fix_outside t L j hnot)
  exact pathPerm_strict_before_last v X t L hn hc j hmem
    (fun h => hj (h.trans hterminal))

theorem EightMaximum.complete_of_triple_mark_gain_reach
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t i : Agent} {x a : Good}
    (hn : Nonnegative v) (he : ∀ j, Favorite v j e)
    (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hr : Relation.ReflTransGen (StrictWholeEnvy v X) t i) (ha : a ∈ X t)
    (hgain : value v i (X i) < v i a + v i x) : HasCompleteEFX v := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hr with heq | hpath
  · subst i
    apply hm.complete_of_triple_mark_gain_permutation hn he hf ha (Equiv.refl Agent)
      rfl ?_ hgain
    intro j _ hj
    exact False.elim (hj rfl)
  · by_cases hti : t = i
    · subst i
      exact False.elim (hm.envy_acyclic t hpath)
    · obtain ⟨L, hnd, hc, hl⟩ := simple_chain_of_transGen hpath hti
      exact hm.complete_of_triple_mark_gain_simple_chain hn he hf ha L hnd hc hl hgain

/-- Under the no-completion branch, every literal T-mark plus the free
good is paid by every row in T's strict cone. -/
theorem EightMaximum.triple_cone_mixed_paid
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t i : Agent} {x a : Good}
    (hn : Nonnegative v) (he : ∀ j, Favorite v j e)
    (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x) (hNo : ¬ HasCompleteEFX v)
    (hr : Relation.ReflTransGen (StrictWholeEnvy v X) t i) (ha : a ∈ X t) :
    v i a + v i x ≤ value v i (X i) := by
  by_contra! hgain
  exact hNo (hm.complete_of_triple_mark_gain_reach hn he hf hr ha hgain)

end Pro4AllShared
