import EFXFourThird.ThreeAnchorRouter

/-! Exact initial budgets of three-anchors-common-native-large-surplus-complete.md.
In particular there is deliberately no cap on the raw mixed y+z head. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

structure CommonNativeCaps (v : Valuation) (x y z : Good)
    (L P : Finset Good) : Prop where
  shared_pure : ∀ (i : Agent), i = 0 ∨ i = 1 → ∀ T : Finset Good,
    T ⊆ L → T.card = 2 → value v i T ≤ v i x
  shared_y_tail : ∀ (i : Agent), i = 0 ∨ i = 1 →
    ∀ s ∈ L \ P, v i y + v i s < v i x
  shared_z_tail : ∀ (i : Agent), i = 0 ∨ i = 1 →
    ∀ s ∈ L \ P, v i z + v i s < v i x
  c_ordinary_pair : ∀ T : Finset Good, T ⊆ L → T.card = 2 →
    T ≠ P → value v 2 T < v 2 y
  c_native_strict : v 2 y < value v 2 P
  d_pure_pair : ∀ T : Finset Good, T ⊆ L → T.card = 2 →
    value v 3 T ≤ value v 3 P
  d_y_tail : ∀ s ∈ L \ P, v 3 y + v 3 s < value v 3 P
  d_z_tail : ∀ s ∈ L \ P, v 3 z + v 3 s < value v 3 P

theorem common_native_actual_budgets
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    (hc : ¬ NativePurePairCap v 2 y (threeTails x y z))
    (d e : Good) (hr : CommonNativeLarge v (threeTails x y z) y z d e) :
    CommonNativeCaps v x y z (threeTails x y z) ({d,e} : Finset Good) := by
  let L := threeTails x y z
  let P : Finset Good := {d,e}
  have hpC : v 2 y < value v 2 P := by
    unfold NativePurePairCap at hc
    push Not at hc
    obtain ⟨T,hT,hcT,ht⟩ := hc
    have he := hr.c_unique T hT hcT ht.le
    rw [he] at ht
    exact ht
  have hpS : P ⊆ L := hr.d_top.pair_subset
  have hpSize : P.card = 2 := hr.d_top.pair_size
  constructor
  · intro i hi T hT hCard
    exact (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz
      ctx.no_seed i hi T hT hCard).le
  · intro i hi g hg
    obtain ⟨hgL,hgP⟩ := Finset.mem_sdiff.mp hg
    by_contra! h
    exact hgP (three_anchors_paid_pair_contains_paid_pad ctx.nonnegative x y z
      ctx.xy ctx.xz ctx.yz ctx.no_seed hi (Or.inl rfl) hgL h P hpS hpSize hr.c_paid)
  · intro i hi g hg
    obtain ⟨hgL,hgP⟩ := Finset.mem_sdiff.mp hg
    by_contra! h
    exact hgP (three_anchors_paid_pair_contains_paid_pad ctx.nonnegative x y z
      ctx.xy ctx.xz ctx.yz ctx.no_seed hi (Or.inr rfl) hgL h P hpS hpSize hr.d_above.le)
  · intro T hT hcT he
    by_contra! hov
    exact he (hr.c_unique T hT hcT hov)
  · exact hpC
  · intro T hT hcT
    exact hr.d_top.value_maximal hT hcT
  · intro t ht
    have hD : Favorite v 3 z := ctx.favorites 3
    linarith [hr.d_large t ht,hD y]
  · exact hr.d_large

/-- In the small C surplus envelope, C's greatest outside pad pays even
the raw native P head, and still buys each actual z + outside atom head. -/
theorem common_native_small_c_pad_budgets
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    {L P : Finset Good} (h : CommonNativeCaps v x y z L P)
    (a : Good) (_ha : a ∈ L \ P) (hmax : ∀ t ∈ L \ P, v 2 t ≤ v 2 a)
    (hpay : value v 2 P ≤ v 2 y + v 2 a) :
    (∀ T : Finset Good, T ⊆ L → T.card = 2 → value v 2 T ≤ v 2 y + v 2 a) ∧
    (∀ t ∈ L \ P, v 2 z + v 2 t ≤ v 2 y + v 2 a) := by
  constructor
  · intro T ht hTc
    by_cases he : T = P
    · rwa [he]
    · linarith [h.c_ordinary_pair T ht hTc he,ctx.nonnegative 2 a]
  · intro t ht
    have cf : Favorite v 2 y := ctx.favorites 2
    exact add_le_add (cf z) (hmax t ht)

end EFXFourThird
