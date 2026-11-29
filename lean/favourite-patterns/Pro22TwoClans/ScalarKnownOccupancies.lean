import Pro22TwoClans.ScalarClanContext
import Pro22TwoClans.SingletonSourcesComplete
import Pro22TwoClans.ScalarGlobalComplete
import Pro22TwoClans.ScalarOccupancy
import Pro22TwoClans.ScalarDominantIntegrationPro22

/-!
# Joining the physical double/single and three-source repairs

Only packet cardinalities and actual source predicates are inputs to
these joins.  Physical stock extraction and every repair are proved in
the imported same-route modules; no existence callback is used.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

variable {v : Valuation} {native : Agent → Good} {x y : Good}
  {B : Finset Good} {z : Agent → ℝ} {priority : Equiv.Perm Agent}
  {X : Agent → Finset Good}

theorem ScalarClanContext.complete_double_single
    (h : ScalarClanContext v native x y B z priority X)
    (hsrc : ∀ i, SeedSource (coreShift v B z) X i ↔ i = 0 ∨ i = 1)
    (h0 : (X 0).card = 3) (h1 : (X 1).card = 2)
    (h2 : (X 2).card = 2) (h3 : (X 3).card = 1) :
    ∃ Y, Complete Y ∧ LiteralEFX (coreShift v B z) Y ∧ oneCore B Y := by
  obtain ⟨base,low,hinv,hshape,hq⟩ := extract_double_single_single
    h.maximum.state h.maximum.load h0 h1 h2 h3
  have hB := hinv.bases_eq
  subst B
  have hcfg : DoubleSingleConfig (coreShift v {base 0,base 1,base 2,base 3} z)
      priority (base 0) (base 1) (base 2) (base 3)
      (low 0) (low 1) (low 2) (low 3) (low 4) X := {
    nonnegative := h.shift_nonneg
    inventory := by simpa only [scalar_vec_four_eta,scalar_vec_five_eta] using hinv
    maximum := h.maximum
    shape := hshape
    premium := h.premium
    sourceS := (hsrc 0).mpr (Or.inl rfl)
    sourceT := (hsrc 1).mpr (Or.inr rfl)
    onlySources := fun i hi => (hsrc i).mp hi
    free := hq }
  exact complete_scalar_double_single_source_pattern v h.nonnegative native x y h.distinct
    h.choice h.fiber_x h.fiber_y h.strict h.intersecting
    (base 0) (base 1) (base 2) (base 3) (low 0) (low 1) (low 2) (low 3) (low 4)
    h.native_core z h.shift_nonnegative priority X hcfg
    (by simpa only [hinv.lows_eq] using h.peak_first)

theorem complete_singleton_sources_of_cards
    {w : Valuation} {B : Finset Good} {priority : Equiv.Perm Agent}
    {X : Agent → Finset Good}
    (hn : Nonnegative w) (hm : ScalarLexMaximum w B priority X)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c)
    (hsrc : ∀ i, SeedSource w X i ↔ i = 0 ∨ i = 1)
    (h0 : (X 0).card = 2) (h1 : (X 1).card = 2)
    (h2 : (X 2).card = 3) (h3 : (X 3).card = 1) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  obtain ⟨base,low,hinv,hshape,hq⟩ := extract_single_single_double
    hm.state hm.load h0 h1 h2 h3
  have hB := hinv.bases_eq
  subst B
  apply complete_scalar_singleton_sources
    (C := base 0) (D := base 1) (F := base 2) (G := base 3)
    (x := low 0) (y := low 1) (t := low 2) (p := low 3) (q := low 4)
    (priority := priority) (X := X)
  exact {
    nonnegative := hn
    inventory := by simpa only [scalar_vec_four_eta,scalar_vec_five_eta] using hinv
    maximum := hm
    shape := hshape
    premium := hpremium
    sourceS := (hsrc 0).mpr (Or.inl rfl)
    sourceT := (hsrc 1).mpr (Or.inr rfl)
    onlySources := fun i hi => (hsrc i).mp hi
    free := hq }

theorem ScalarClanContext.complete_three_sources
    (h : ScalarClanContext v native x y B z priority X)
    (hsrc : ∀ i, SeedSource (coreShift v B z) X i ↔ i ≠ 3)
    (h0 : (X 0).card = 3) (h1 : (X 1).card = 2)
    (h2 : (X 2).card = 2) (h3 : (X 3).card = 1) :
    ∃ Y, Complete Y ∧ LiteralEFX (coreShift v B z) Y ∧ oneCore B Y := by
  obtain ⟨base,low,hinv,hshape,_⟩ := extract_double_single_single
    h.maximum.state h.maximum.load h0 h1 h2 h3
  have hcfg : GlobalThreeContext v native x y B z base low
      (fun i => value (coreShift v B z) i (X i)) X := {
    nonnegative := h.nonnegative
    shift_nonnegative := h.shift_nonnegative
    distinct := h.distinct
    choice := h.choice
    fiber_x := h.fiber_x
    fiber_y := h.fiber_y
    strict := h.strict
    native_core := h.native_core
    intersecting := h.intersecting
    inventory := hinv
    shape := hshape
    maximum := h.bounded
    premium := h.premium
    sources := fun i hi => (hsrc i).mpr hi
    bare_nonsource := fun hs => (hsrc 3).mp hs rfl }
  exact hcfg.complete

theorem complete_double_double_sources_of_cards
    {w : Valuation} {B : Finset Good} {priority : Equiv.Perm Agent}
    {X : Agent → Finset Good}
    (hn : Nonnegative w) (hm : ScalarLexMaximum w B priority X)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c)
    (hsrc : ∀ i, SeedSource w X i ↔ i = 0 ∨ i = 1)
    (h0 : (X 0).card = 3) (h1 : (X 1).card = 3)
    (h2 : (X 2).card = 1) (h3 : (X 3).card = 1) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  exact dominant_complete_22_from_widths w B priority X hm hn hpremium
    ((hsrc 0).mpr (Or.inl rfl)) ((hsrc 1).mpr (Or.inr rfl))
    (fun i hi => (hsrc i).mp hi) h0 h1 h2 h3

end Pro22TwoClans
