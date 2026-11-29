import EFXFourThird.ThreeAnchorThreeExits
import EFXFourThird.PaddedNativeComplete

/-! The 2+1+1 dispatcher after the complete padded-native port. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

structure ThreeAnchorCapExits : Prop where
  lower_cap : ∀ (v : Valuation) (x y z : Good),
    OrientedThreeAnchors v x y z →
    NativePurePairCap v 3 z (threeTails x y z) →
    HasCompleteEFX v
  higher_cap : ∀ (v : Valuation) (x y z : Good),
    OrientedThreeAnchors v x y z →
    NativePurePairCap v 2 y (threeTails x y z) →
    HasCompleteEFX v

/-- The 2+1+1 pattern now requires only the two detached pure-cap exits.
The entire both-uncapped branch is discharged in the original route. -/
theorem three_favorite_card_from_two_detached_caps
    (missing : ThreeAnchorCapExits)
    (v : Valuation) (p : Agent → Good)
    (hn : Nonnegative v) (hf : ∀ i, Favorite v i (p i)) (hCard : imageCard p = 3) :
    HasCompleteEFX v := by
  refine three_favorite_card_from_three_detached_exits
    ⟨missing.lower_cap,missing.higher_cap,?_⟩ v p hn hf hCard
  intro w x y z ctx _ _ r P h
  exact padded_native_complete ctx P h

end EFXFourThird
