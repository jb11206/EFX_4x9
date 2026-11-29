import Pro22TwoClans.ScalarKnownOccupancies

/-!
# Exhaustive reduction to the 3+1 source occupancy

The completed literal exits cover a bare source, a unique source, both
2+1+1 source topologies, three sources, and the entire 2+2 source module.
The only residual physical shape is exactly the pinned 3+1 scalar module.

This is a structural reduction, not a claim that 3+1 is complete.
                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

def LargeSourceCardShape (c : Agent → ℕ) : Prop :=
  c 0 = 4 ∧ c 1 = 2 ∧ c 2 = 1 ∧ c 3 = 1

theorem ScalarClanContext.complete_or_large_sources
    {v : Valuation} {native : Agent → Good} {x y : Good}
    {B : Finset Good} {z : Agent → ℝ} {priority : Equiv.Perm Agent}
    {X : Agent → Finset Good}
    (h : ScalarClanContext v native x y B z priority X) :
    (∃ Y, Complete Y ∧ LiteralEFX (coreShift v B z) Y ∧ oneCore B Y) ∨
      ∃ e : Equiv.Perm Agent,
        (∀ i, SeedSource (coreShift v B z) X (e i) ↔ i = 0 ∨ i = 1) ∧
        LargeSourceCardShape (fun i => (X (e i)).card) := by
  classical
  let w := coreShift v B z
  by_cases hbare : ∃ s, SeedSource w X s ∧ (X s).card = 1
  · obtain ⟨s,hs,hsize⟩ := hbare
    exact Or.inl (h.maximum.complete_of_bare_source h.shift_nonneg h.premium s hs hsize)
  by_cases hunique : ∃! s, SeedSource w X s
  · obtain ⟨Y,hY,hE,hO,_⟩ := h.bounded.unique_source_complete h.shift_nonneg h.premium hunique
    exact Or.inl ⟨Y,hY,hE,hO⟩
  have hoccupied (s : Agent) (hs : SeedSource w X s) : 2 ≤ (X s).card := by
    have hp := h.maximum.state.card_pos s
    have hn : (X s).card ≠ 1 := fun he => hbare ⟨s,hs,he⟩
    omega
  rcases h.maximum.source_count_two_or_three h.shift_nonneg h.premium
      hoccupied h.not_all_pairs hunique with hc2 | hc3
  · have hcard : ((Finset.univ : Finset Agent).filter (SeedSource w X)).card = 2 := hc2
    obtain ⟨e,hsrc,hshape⟩ := two_source_card_normalization (fun i => (X i).card)
      (SeedSource w X) h.maximum.state.card_pos h.maximum.load hoccupied hcard h.not_all_pairs
    have hren := h.reindex e
    have hsrc' (i : Agent) :
        SeedSource (coreShift (fun i g => v (e i) g) B (fun i => z (e i)))
          (fun i => X (e i)) i ↔ i = 0 ∨ i = 1 :=
      (scalar_source_reindex w X e i).trans (hsrc i)
    rcases hshape with ⟨h3,h31 | h22 | h211 | h112⟩
    · exact Or.inr ⟨e,hsrc,h31.1,h31.2.1,h31.2.2,h3⟩
    · exact Or.inl (unpermute_complete_scalar e
        (complete_double_double_sources_of_cards hren.shift_nonneg hren.maximum hren.premium
          hsrc' h22.1 h22.2.1 h22.2.2 h3))
    · exact Or.inl (unpermute_complete_scalar e
        (hren.complete_double_single hsrc' h211.1 h211.2.1 h211.2.2 h3))
    · exact Or.inl (unpermute_complete_scalar e
        (complete_singleton_sources_of_cards hren.shift_nonneg hren.maximum hren.premium
          hsrc' h112.1 h112.2.1 h112.2.2 h3))
  · have hcard : ((Finset.univ : Finset Agent).filter (SeedSource w X)).card = 3 := hc3
    obtain ⟨e,hsrc,h0,h1,h2,h3⟩ := three_source_card_normalization (fun i => (X i).card)
      (SeedSource w X) h.maximum.state.card_pos h.maximum.load hoccupied hcard h.not_all_pairs
    have hren := h.reindex e
    have hsrc' (i : Agent) :
        SeedSource (coreShift (fun i g => v (e i) g) B (fun i => z (e i)))
          (fun i => X (e i)) i ↔ i ≠ 3 :=
      (scalar_source_reindex w X e i).trans (hsrc i)
    exact Or.inl (unpermute_complete_scalar e (hren.complete_three_sources hsrc' h0 h1 h2 h3))

end Pro22TwoClans
