import EFXFourThird.WeakBMandatoryStrictDComplete

/-! Complete weak-B sector where all strict pure three payments
require the three native D-ranked physical labels. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem weak_B_both_native_mandatory_complete
    {v : Valuation} {x y z q m n : Good} (ctx : OrientedThreeAnchors v x y z)
    (front : LowerCapUnfinished v x y z q)
    (hm : m ∈ (threeTails x y z).erase q)
    (hn : n ∈ ((threeTails x y z).erase q).erase m)
    (mMax : ∀ a ∈ (threeTails x y z).erase q, v 3 a ≤ v 3 m)
    (nMax : ∀ a ∈ ((threeTails x y z).erase q).erase m, v 3 a ≤ v 3 n)
    (ml : LowerCapLegalPad v x y z m) (nl : LowerCapLegalPad v x y z n)
    (mOnly : ¬ BStrictTripleAway v x y z m) (nOnly : ¬ BStrictTripleAway v x y z n)
    (bG : v 1 y < value v 1 ({q,m,n} : Finset Good)) :
    HasCompleteEFX v := by
  have bm (H : Finset Good) (s : H ⊆ (threeTails x y z).erase m) (hc : H.card = 3) :
      value v 1 H ≤ v 1 y := no_B_strict_triple_away_caps_smaller ctx ml.native mOnly H s hc.le
  have bn (H : Finset Good) (s : H ⊆ (threeTails x y z).erase n) (hc : H.card = 3) :
      value v 1 H ≤ v 1 y := no_B_strict_triple_away_caps_smaller ctx nl.native nOnly H s hc.le
  rcases weak_local_legal_five_reduction ctx ml bm front.noHall with h | mlw
  · exact h
  rcases weak_local_legal_five_reduction ctx nl bn front.noHall with h | nlw
  · exact h
  have below := lower_cap_three_mandatory_below_z ctx front.qPure hm hn front.low mlw nlw
  let G : Finset Good := {q,m,n}
  let R := threeTails x y z \ G
  have gs : MandatoryGStocks x y z G R := mandatory_G_stocks ctx front.qPure hm hn
  by_cases hs : v 0 x ≤ value v 0 G ∨ v 1 x ≤ value v 1 G
  · exact lower_cap_mandatory_shared_paid_G ctx front.qPure hm hn below hs
  have aG : value v 0 G ≤ v 0 x := (lt_of_not_ge (not_or.mp hs).1).le
  obtain ⟨d,hd,dMax⟩ := Finset.exists_max_image R (v 3)
    (Finset.card_pos.mp (show 0 < R.card by rw [gs.rCard]; decide))
  by_cases ld : value v 3 G ≤ v 3 z + v 3 d
  · exact weak_mandatory_low_D_price_complete ctx gs hd dMax below aG bG.le ld
  have margin (r : Good) (hr : r ∈ R) : v 3 z + v 3 r < value v 3 G :=
    (add_le_add le_rfl (dMax r hr)).trans_lt (lt_of_not_ge ld)
  exact weak_mandatory_strict_D_price_complete ctx gs below
    (mandatory_top_three_D_dominates_low front.greatest mMax nMax) aG margin

end EFXFourThird
