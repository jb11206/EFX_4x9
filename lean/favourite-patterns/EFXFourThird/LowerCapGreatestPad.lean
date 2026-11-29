import EFXFourThird.ThreeAnchorRouter

/-! Exact lower-detached-two-cap entrance: the original greatest-D pad
pays every actual pure three-head on the five remaining physical labels. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem lower_cap_greatest_pad_pays_pure_three
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    (capD : NativePurePairCap v 3 z (threeTails x y z)) :
    ∃ q ∈ threeTails x y z,
      (∀ t ∈ threeTails x y z, v 3 t ≤ v 3 q) ∧
      ∀ T : Finset Good, T ⊆ (threeTails x y z).erase q → T.card = 3 →
        value v 3 T ≤ v 3 z + v 3 q := by
  let L := threeTails x y z
  have cardL := threeTails_card x y z ctx.xy ctx.xz ctx.yz
  have Lne : L.Nonempty := Finset.card_pos.mp (by
    change 0 < (threeTails x y z).card
    rw [cardL]; decide)
  obtain ⟨q,hq,hmax⟩ := Finset.exists_max_image L (v 3) Lne
  refine ⟨q,hq,hmax,?_⟩
  intro T sub size
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (by rw [size]; decide : 0 < T.card)
  have Tsub : T ⊆ L := sub.trans (Finset.erase_subset _ _)
  have hTc : (T.erase t).card = 2 := by rw [Finset.card_erase_of_mem ht,size]
  have inv := capD (T.erase t) ((Finset.erase_subset _ _).trans Tsub) hTc
  linarith [hmax t (Tsub ht),value_erase v 3 t T ht]

end EFXFourThird
