import EFXFourThird.LowerCapYQuartetMixedFirst

/-! In the second original mixed-A crop, the greatest C pad protects
every physical pair in the remaining quartet. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem lower_cap_y_quartet_C_greatest_pad_pair_guard
    {v : Valuation} {x y z q d : Good} {P K : Finset Good}
    (ctx : OrientedThreeAnchors v x y z) (cut : LowerCapYQuartet v x y z q P K)
    (dMax : ∀ g ∈ K, v 2 g ≤ v 2 d)
    (high : value v 2 P < v 2 y + v 2 d)
    (T : Finset Good) (tSub : T ⊆ ((threeTails x y z).erase q).erase d)
    (tc : T.card = 2) : value v 2 T ≤ v 2 y + v 2 d := by
  by_cases pp : T ⊆ P
  · exact (value_subset_monotone ctx.nonnegative 2 pp).trans high.le
  obtain ⟨r,hr,nP⟩ := Finset.not_subset.mp pp
  have rM := Finset.mem_of_mem_erase (tSub hr)
  have rx : r ∈ P ∪ insert y K := by rw [cut.stock.union_eq]; exact Finset.mem_insert_of_mem rM
  have ry : r ≠ y :=
    (threeTails_avoids (Finset.mem_of_mem_erase rM)).2.1
  have rK := (Finset.mem_insert.mp ((Finset.mem_union.mp rx).resolve_left nP)).resolve_left ry
  have payer := whole_at_most_one_le_favorite ctx.nonnegative (ctx.favorites 2) (T.erase r)
    (by rw [Finset.card_erase_of_mem hr,tc])
  change value v 2 (T.erase r) ≤ v 2 y at payer
  linarith [dMax r rK,value_erase v 2 r T hr]

theorem lower_cap_y_quartet_C_omitted_is_below_greatest
    {v : Valuation} {x y z q d : Good} {P K : Finset Good}
    (cut : LowerCapYQuartet v x y z q P K)
    (hd : d ∈ K) (dMax : ∀ g ∈ K, v 2 g ≤ v 2 d)
    {l : Good} (lMin : ∀ g ∈ ((threeTails x y z).erase q).erase d, v 2 l ≤ v 2 g) :
    v 2 l ≤ v 2 d := by
  obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < (K.erase d).card by
    rw [Finset.card_erase_of_mem hd,cut.kCard]; decide)
  have rW : r ∈ ((threeTails x y z).erase q).erase d :=
    Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hr).1,cut.kPure (Finset.mem_of_mem_erase hr)⟩
  exact (lMin r rW).trans (dMax r (Finset.mem_of_mem_erase hr))

end EFXFourThird
