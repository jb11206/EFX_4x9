import Pro22TwoClans.ScalarSelector
import Pro22TwoClans.ScalarResidualClassification
import Pro22TwoClans.ScalarThreeOneComplete

/-!
# Complete scalar construction for the two-clan pattern

Physical occupancy classification covers every exact-four-used maximum.
The last 3+1 shape is extracted and discharged by the complete same-route
source-topology module.  The original row priority is transported through
normalization, and every terminal assigns all nine physical goods.

                                                
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem ScalarClanContext.complete_three_single
    {v : Valuation} {native : Agent → Good} {x y : Good}
    {B : Finset Good} {z : Agent → ℝ} {priority : Equiv.Perm Agent}
    {X : Agent → Finset Good}
    (h : ScalarClanContext v native x y B z priority X)
    (hsrc : ∀ i, SeedSource (coreShift v B z) X i ↔ i = 0 ∨ i = 1)
    (h0 : (X 0).card = 4) (h1 : (X 1).card = 2)
    (h2 : (X 2).card = 1) (h3 : (X 3).card = 1) :
    ∃ Y, Complete Y ∧ LiteralEFX (coreShift v B z) Y ∧ oneCore B Y := by
  obtain ⟨base,low,hinv,hshape,_⟩ := extract_three_single
    h.maximum.state h.maximum.load h0 h1 h2 h3
  let old : ScalarThreeOneContext (coreShift v B z) B base low
      (fun i => value (coreShift v B z) i (X i)) X := {
    nonnegative := h.shift_nonneg
    inventory := hinv
    shape := by
      rw [hshape]
      funext i
      fin_cases i <;> simp [threeOneOld,scalarLayoutBy,threeOneTails]
    maximum := h.bounded
    premium := h.premium
    source_zero := (hsrc 0).mpr (Or.inl rfl)
    source_one := (hsrc 1).mpr (Or.inr rfl)
    only_sources := fun i hi => (hsrc i).mp hi }
  exact old.complete_of_clans h

theorem ScalarClanContext.complete
    {v : Valuation} {native : Agent → Good} {x y : Good}
    {B : Finset Good} {z : Agent → ℝ} {priority : Equiv.Perm Agent}
    {X : Agent → Finset Good}
    (h : ScalarClanContext v native x y B z priority X) :
    ∃ Y, Complete Y ∧ LiteralEFX (coreShift v B z) Y ∧ oneCore B Y := by
  rcases h.complete_or_large_sources with hd | ⟨e,hsrc,h0,h1,h2,h3⟩
  · exact hd
  · let hr := h.reindex e
    have hsrc' (i : Agent) :
        SeedSource (coreShift (fun i g => v (e i) g) B (fun i => z (e i)))
          (fun i => X (e i)) i ↔ i = 0 ∨ i = 1 :=
      (scalar_source_reindex (coreShift v B z) X e i).trans (hsrc i)
    exact unpermute_complete_scalar e (hr.complete_three_single hsrc' h0 h1 h2 h3)

/-- The scalar construction used by the dominant-two-mark entrance.
There is no unproved occupancy or opposite-source theorem parameter. -/
theorem complete_scalar_clan_pattern
    (v : Valuation) (hn : Nonnegative v) (native : Agent → Good)
    (x y a b : Good) (hxy : x ≠ y) (hab : a ≠ b)
    (ha : a ∈ pureGoods x y) (hb : b ∈ pureGoods x y)
    (hchoice : ∀ i, native i = x ∨ native i = y)
    (hcardX : ((Finset.univ : Finset Agent).filter (fun i => native i = x)).card = 2)
    (hcardY : ((Finset.univ : Finset Agent).filter (fun i => native i = y)).card = 2)
    (hstrict : ∀ i g, g ≠ native i → v i g < v i (native i))
    (hinter : ∀ U ∈ paidSupport v native (pureGoods x y),
      ∀ V ∈ paidSupport v native (pureGoods x y), ∃ g, g ∈ U ∧ g ∈ V) :
    ∃ z : Agent → ℝ,
      (∀ i g, g ∈ (Finset.univ : Finset Good) \ {x,y,a,b} → v i g ≤ z i) ∧
      ∃ X, Complete X ∧ LiteralEFX (coreShift v {x,y,a,b} z) X ∧ oneCore {x,y,a,b} X := by
  obtain ⟨z,hz,priority,X,hc⟩ := exists_scalar_clan_selector v hn native x y a b
    hxy hab ha hb hchoice hcardX hcardY hstrict hinter
  exact ⟨z,hz,hc.complete⟩

end Pro22TwoClans
