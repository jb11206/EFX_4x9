import EFXFourThird.MarketEntrance

/-! Literal paid-pad market guard of three-anchors-shared-pure-atom-complete.md. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem whole_at_most_one_le_favorite
    {v : Valuation} {i : Agent} {f : Good} (hn : Nonnegative v) (hf : Favorite v i f)
    (H : Finset Good) (hcard : H.card ≤ 1) :
    value v i H ≤ v i f := by
  have hg : H.card = 0 ∨ H.card = 1 := by omega
  rcases hg with hg | hg
  · have he := Finset.card_eq_zero.mp hg
    simpa [he,value] using hn i f
  · obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hg
    simpa [ha,value] using hf a

/-- Any actual pure head of width at most two, or of width three
containing a residual atom, is paid from the detached favorite and its pad.
A mandatory paid-market label is selected for the pad's budget whenever
the physical head contains it. -/
theorem market_pad_guards_heads
    {v : Valuation} (hn : Nonnegative v) (i : Agent) (f d m : Good)
    (hf : Favorite v i f) (L R : Finset Good) (hm : m ∈ R)
    (hcapped : ∀ C : Finset Good, C ⊆ L → C.card = 2 → m ∉ C →
      value v i C ≤ v i f)
    (H : Finset Good) (hHL : H ⊆ L) (hHcard : H.card ≤ 3)
    (hHthree : H.card = 3 → ∃ a ∈ H, a ∈ R)
    (hpad : ∀ a ∈ H, a ∈ R → v i a ≤ v i d) :
    value v i H ≤ v i f + v i d := by
  have pair_cap (C : Finset Good) (hsub : C ⊆ L) (hcard : C.card ≤ 2)
      (hC : m ∉ C) : value v i C ≤ v i f := by
    by_cases he : C.card = 2
    · exact hcapped C hsub he hC
    · apply whole_at_most_one_le_favorite hn hf
      omega
  have spend (a : Good) (ha : a ∈ H) (hr : a ∈ R) (hno : m ∉ H.erase a) :
      value v i H ≤ v i f + v i d := by
    have hc : (H.erase a).card ≤ 2 := by rw [Finset.card_erase_of_mem ha]; omega
    have hbudget := pair_cap (H.erase a) ((Finset.erase_subset _ _).trans hHL) hc hno
    have hout := value_erase v i a H ha
    linarith [hpad a ha hr]
  by_cases hmarked : m ∈ H
  · exact spend m hmarked hm (Finset.notMem_erase _ _)
  by_cases hthree : H.card = 3
  · obtain ⟨a,ha,hr⟩ := hHthree hthree
    exact spend a ha hr (fun h => hmarked (Finset.mem_of_mem_erase h))
  · have hhead := pair_cap H hHL (by omega) hmarked
    linarith [hn i d]

/-- The same guard with an actual market witness from the normalized
three-favorite no-seed case rather than a separately stipulated cap. -/
theorem three_anchors_market_pad_guard
    {v : Valuation} (hn : Nonnegative v) (x y z : Good)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hno : ¬ ∃ P g, PairSeed v (threeAnchors x y z) P g)
    {a i : Agent} (ha : a = 0 ∨ a = 1) (hi : i = 2 ∨ i = 3)
    (hf : Favorite v i (threeAnchors x y z i)) (d m : Good)
    (hmark : m ∈ threeTails x y z)
    (hmarket : v a x ≤ v a (threeAnchors x y z i) + v a m)
    (R H : Finset Good) (hm : m ∈ R)
    (hHL : H ⊆ threeTails x y z) (hHcard : H.card ≤ 3)
    (hHthree : H.card = 3 → ∃ t ∈ H, t ∈ R)
    (hpad : ∀ t ∈ H, t ∈ R → v i t ≤ v i d) :
    value v i H ≤ v i (threeAnchors x y z i) + v i d := by
  apply market_pad_guards_heads hn i (threeAnchors x y z i) d m hf
    (threeTails x y z) R hm _ H hHL hHcard hHthree hpad
  intro C hsub hc hC
  by_contra! hlt
  exact hC (three_anchors_paid_pair_contains_paid_pad hn x y z hxy hxz hyz hno
    ha hi hmark hmarket C hsub hc hlt.le)

end EFXFourThird
