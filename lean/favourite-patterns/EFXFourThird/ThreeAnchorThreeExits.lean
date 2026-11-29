import EFXFourThird.CommonNativeComplete

/-! Three-favorite dispatch with the unique common native exit discharged. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

structure ThreeAnchorRemainingExits : Prop where
  lower_cap : ∀ (v : Valuation) (x y z : Good),
    OrientedThreeAnchors v x y z →
    NativePurePairCap v 3 z (threeTails x y z) →
    HasCompleteEFX v
  higher_cap : ∀ (v : Valuation) (x y z : Good),
    OrientedThreeAnchors v x y z →
    NativePurePairCap v 2 y (threeTails x y z) →
    HasCompleteEFX v
  padded : ∀ (v : Valuation) (x y z : Good),
    OrientedThreeAnchors v x y z →
    (¬ NativePurePairCap v 2 y (threeTails x y z)) →
    (¬ NativePurePairCap v 3 z (threeTails x y z)) →
    ∀ r P, PaddedNative v (threeTails x y z) y z r P →
    HasCompleteEFX v

/-- The flavor 2+1+1 requires only these three as-yet-unported detached
subproofs. The unique common native large-surplus theorem is not assumed. -/
theorem three_favorite_card_from_three_detached_exits
    (missing : ThreeAnchorRemainingExits)
    (v : Valuation) (p : Agent → Good)
    (hn : Nonnegative v) (hf : ∀ i, Favorite v i (p i)) (hCard : imageCard p = 3) :
    HasCompleteEFX v := by
  refine three_favorite_card_route ⟨missing.lower_cap,missing.higher_cap,missing.padded,?_⟩
    v p hn hf hCard
  intro w x y z ctx hc _ d e h
  exact common_native_large_surplus_complete ctx hc d e h

end EFXFourThird
