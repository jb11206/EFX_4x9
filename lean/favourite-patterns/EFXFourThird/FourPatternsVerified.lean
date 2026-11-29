import EFXFourThird.ThreeAgainstOneVerified
import EFXFourThird.ThreeFavoriteVerified

/-! Four checked patterns, with only the exact same-route two-clan
theorem left as an explicit input at this stage. -/
namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem complete_from_two_clans_replay
    (two : TwoClansReplay) (v : Valuation) (hn : Nonnegative v) :
    HasCompleteEFX v :=
  complete_from_three_route_replays common_favourite_verified
    (fun w p hw hp hc => three_favorite_card_complete w p hw (fun i => (hp i).1) hc)
    two v hn

end EFXFourThird

#print axioms EFXFourThird.three_favorite_card_complete
#print axioms EFXFourThird.complete_from_two_clans_replay
