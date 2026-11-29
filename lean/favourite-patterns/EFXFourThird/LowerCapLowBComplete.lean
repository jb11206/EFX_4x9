import EFXFourThird.LowerCapYQuartetPureA
import EFXFourThird.LowerCapYQuartetDOnly
import EFXFourThird.LowerCapYQuartetMixedComplete

/-! Exact low-B half of three-anchors-detached-two-cap-complete.md.
This routes every scalar width and every original y-quartet refusal. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem lower_cap_y_quartet_complete
    {v : Valuation} {x y z q : Good} {P K : Finset Good}
    (ctx : OrientedThreeAnchors v x y z) (cut : LowerCapYQuartet v x y z q P K)
    (qL : q ∈ threeTails x y z) (qMax : ∀ g ∈ threeTails x y z, v 3 g ≤ v 3 q)
    (dCap : NativePurePairCap v 3 z (threeTails x y z))
    (pureD : ∀ H : Finset Good, H ⊆ (threeTails x y z).erase q →
      H.card = 3 → value v 3 H ≤ v 3 z + v 3 q) :
    HasCompleteEFX v := by
  by_cases aPay : ∀ g ∈ insert y K, value v 0 ((insert y K).erase g) ≤ v 0 x
  · by_cases dPay : ∀ g ∈ insert y K, value v 3 ((insert y K).erase g) ≤ v 3 z + v 3 q
    · exact lower_cap_y_quartet_guarded ctx cut qL dPay aPay
    push Not at dPay
    exact lower_cap_y_quartet_only_D_refuses ctx cut qL qMax dCap pureD aPay dPay
  push Not at aPay
  obtain ⟨g,hg,debt⟩ := aPay
  rcases Finset.mem_insert.mp hg with he | hk
  · subst g
    rw [Finset.erase_insert cut.k_ne_y] at debt
    exact lower_cap_y_quartet_pure_A_refusal ctx cut qL qMax dCap debt
  · have gn := (threeTails_avoids (Finset.mem_of_mem_erase (cut.kPure hk))).2.1.symm
    rw [Finset.erase_insert_of_ne gn] at debt
    exact lower_cap_y_quartet_mixed_A_refusal ctx cut qL qMax dCap pureD hk debt

theorem lower_cap_low_B_complete
    {v : Valuation} {x y z q : Good} (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z) (qMax : ∀ g ∈ threeTails x y z, v 3 g ≤ v 3 q)
    (dCap : NativePurePairCap v 3 z (threeTails x y z))
    (pureD : ∀ H : Finset Good, H ⊆ (threeTails x y z).erase q →
      H.card = 3 → value v 3 H ≤ v 3 z + v 3 q)
    (paid : ∃ T : Finset Good, T ⊆ (threeTails x y z).erase q ∧ T.card = 4 ∧
      v 1 y ≤ value v 1 T) : HasCompleteEFX v := by
  rcases lower_cap_low_B_actual_cut ctx qL qMax dCap pureD paid with h | h
  · exact h
  · obtain ⟨P,K,cut⟩ := h
    exact lower_cap_y_quartet_complete ctx cut qL qMax dCap pureD

end EFXFourThird
