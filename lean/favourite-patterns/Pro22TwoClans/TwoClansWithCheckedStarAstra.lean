import Pro22TwoClans.TwoClans
import Pro22TwoClans.DisjointStarSingletonPortsAstra

/-! Close the original 2+2 router's checked star parameter.
The complete dependency chain and this adapter replay on Lean 4.36.0.
Only the explicit `DominantScalarCase` argument remains here. -/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem complete_two_clans_with_checked_star_astra
    (scalar : DominantScalarCase)
    (v : Valuation) (p : Agent → Good)
    (hn : Nonnegative v)
    (hp : ∀ i, Canonical v i (p i))
    (hcard : imageCard p = 2)
    (hnotTriple : ¬ hasTripleFiber p) :
    HasCompleteEFX v :=
  complete_two_clans_conditional scalar star_residual_astra v p hn hp hcard hnotTriple

end Pro22TwoClans

#print axioms Pro22TwoClans.complete_two_clans_with_checked_star_astra
