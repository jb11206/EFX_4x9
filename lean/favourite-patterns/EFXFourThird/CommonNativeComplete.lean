import EFXFourThird.CommonNativeLargeDominant

/-! Complete port of the pinned common-native large surplus subtheorem. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

/-- The entire unique common native, large D-surplus exit of 2+1+1.
This is one of its four detached exits, not the full favorite pattern. -/
theorem common_native_large_surplus_complete
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    (hc : ¬ NativePurePairCap v 2 y (threeTails x y z))
    (d e : Good) (hop : CommonNativeLarge v (threeTails x y z) y z d e) :
    HasCompleteEFX v := by
  classical
  let L := threeTails x y z
  let P : Finset Good := {d,e}
  let S := L \ P
  have hp : P ⊆ L := hop.d_top.pair_subset
  have hpC : P.card = 2 := hop.d_top.pair_size
  have hs : S.card = 4 := by
    rw [Finset.card_sdiff_of_subset hp, threeTails_card x y z ctx.xy ctx.xz ctx.yz, hpC]
  obtain ⟨a,ha,haMax⟩ := Finset.exists_max_image S (v 2) (Finset.card_pos.mp (by omega))
  by_cases hPad : value v 2 P ≤ v 2 y + v 2 a
  · exact common_native_small_c_complete ctx hc d e hop a ha haMax hPad
  have large (t : Good) (ht : t ∈ S) : v 2 y + v 2 t < value v 2 P := by
    linarith [haMax t ht]
  have hCaps := common_native_actual_budgets ctx hc d e hop
  rcases tail_split_BD_or_dominant ctx.nonnegative S hs with hSplit | hDom
  · obtain ⟨U,V,hsplit⟩ := hSplit
    exact common_native_large_c_balanced_finish ctx hp hpC hCaps
      (fun t ht => (large t ht).le) U V hsplit
  · obtain ⟨h,hB,hD,hBdom,hDdom⟩ := hDom
    exact common_native_large_c_dominant_finish ctx hp hpC hop.d_above.le hCaps large h hB hBdom

end EFXFourThird
