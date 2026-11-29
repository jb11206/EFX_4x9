import EFXFourThird.LowerCapDetachedComplete
import EFXFourThird.ThreeAnchorTwoExits
import Pro211HigherCap.Router

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem checked_lower_cap_witness : Pro211HigherCap.LowerCapEndpoint := by
  intro v x y z ctx cap
  exact lower_cap_detached_complete ctx cap

theorem three_favorite_card_complete
    (v : Valuation) (p : Agent → Good) (hn : Nonnegative v)
    (hf : ∀ i, Favorite v i (p i)) (hCard : imageCard p = 3) :
    HasCompleteEFX v :=
  three_favorite_card_from_two_detached_caps
    ⟨checked_lower_cap_witness,Pro211HigherCap.higher_cap_endpoint checked_lower_cap_witness⟩
    v p hn hf hCard

end EFXFourThird

#print axioms Pro211HigherCap.higher_cap_endpoint
#print axioms EFXFourThird.lower_cap_detached_complete
#print axioms EFXFourThird.weak_B_y_quartet_complete
#print axioms EFXFourThird.padded_native_complete
#print axioms EFXFourThird.three_favorite_card_from_two_detached_caps
#print axioms EFXFourThird.checked_lower_cap_witness
#print axioms EFXFourThird.three_favorite_card_complete
