import Pro22TwoClans.ScalarDominantIntegrationStock22
import Pro22TwoClans.ScalarOccupancy22Pro

/-!
# Connect the 2+2 width lane to the exact Pro scalar endpoint

The imported Pro module originates at immutable 219fe20175c98efa912edfa4c88dc1b66f69c67f.
During integration it must be supplied as that source plus separately
reviewed Lean-only repairs, not as an alternate existence proof.
This adapter is not checked until that import and this file both replay.
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

/-- Exact argument order of ScalarDominantTwoTwoRecut, without importing
the other scalar source cases. The physical stock is obtained from the
actual width witness, never supplied as a separate theorem parameter. -/
theorem dominant_complete_22_from_widths
    (w : Valuation) (B : Finset Good) (priority : Equiv.Perm Agent)
    (X : Agent → Finset Good) (hm : ScalarLexMaximum w B priority X)
    (hn : Nonnegative w)
    (hp : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c)
    (_hs0 : SeedSource w X 0) (_hs1 : SeedSource w X 1)
    (_hOnly : ∀ s, SeedSource w X s → s = 0 ∨ s = 1)
    (h0 : (X 0).card = 3) (h1 : (X 1).card = 3)
    (h2 : (X 2).card = 1) (h3 : (X 3).card = 1) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  obtain ⟨base,low,hinventory,hshape,_⟩ :=
    dominant_extract_physical_22_stock hm h0 h1 h2 h3
  exact ScalarOccupancy22Pro.complete_scalar_occupancy22
    w B priority base low X hn hp hinventory hshape hm

end Pro22TwoClans

#print axioms Pro22TwoClans.dominant_complete_22_from_widths
