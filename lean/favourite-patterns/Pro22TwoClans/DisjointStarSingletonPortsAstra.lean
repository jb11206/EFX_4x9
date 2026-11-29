import Pro22TwoClans.DisjointStarResidualBridgeAstra
import Pro22TwoClans.StarResidual11Pro
import Pro22TwoClans.StarResidual12Pro
import Pro22TwoClans.StarResidual13PlusPro

/-! Integrate the exact Pro 1+1 and 1+2 source ports into the original-price
disjoint-star row transport, also including the exact Pro 1+3-or-more port.
This source has not yet replayed; no complete kernel check is claimed. -/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

abbrev SingletonLargeNativeStarPort : Prop :=
  ∀ (v : Valuation) (x y r : Good), StrictContext v x y →
    DisjointNativeStar v x y r →
    (∀ j : Agent, j = 2 ∨ j = 3 →
      ¬ ∃ P, NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j P) →
    (∀ a b, ¬ DominantMarks v x y a b) →
    (((starLeaves v x y r 0).card = 1 ∧ 3 ≤ (starLeaves v x y r 1).card) ∨
     ((starLeaves v x y r 1).card = 1 ∧ 3 ≤ (starLeaves v x y r 0).card)) →
    HasCompleteEFX v

private theorem no_normalized_shared_hub_of_disjoint
    {v : Valuation} {x y r : Good} (h : DisjointNativeStar v x y r)
    (hY : ∀ j : Agent, j = 2 ∨ j = 3 →
      ¬ ∃ P, NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j P) :
    ¬ SharedHubPair v x y := by
  rintro ⟨i,a,b,ha,hb,hab,hP,hQ,hstar⟩
  let P : Finset Good := {a,b}
  have kill (h0 : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 P)
      (h1 : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 P) : False := by
    obtain ⟨s,hs,he⟩ := StarResidual12Pro.paid_pair_at_star_hub h.star h0
    rw [he] at h1
    exact Finset.disjoint_left.mp h.disjoint hs
      (mem_starLeaves.mpr ⟨(mem_starLeaves.mp hs).1,(mem_starLeaves.mp hs).2.1,h1⟩)
  fin_cases i
  · exact kill hP hQ
  · exact kill hQ hP
  · exact hY 2 (Or.inl rfl) ⟨P,hP⟩
  · exact hY 3 (Or.inr rfl) ⟨P,hP⟩

private theorem exact_native_11_astra
    {v : Valuation} {x y r : Good} (ctx : StrictContext v x y)
    (h : DisjointNativeStar v x y r)
    (hY : ∀ j : Agent, j = 2 ∨ j = 3 →
      ¬ ∃ P, NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j P)
    (hnd : ∀ a b, ¬ DominantMarks v x y a b)
    (h0 : (starLeaves v x y r 0).card = 1)
    (h1 : (starLeaves v x y r 1).card = 1) :
    HasCompleteEFX v := by
  obtain ⟨p,hp⟩ := Finset.card_eq_one.mp h0
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp h1
  have hpMem : p ∈ starLeaves v x y r 0 := by rw [hp]; simp
  have hqMem : q ∈ starLeaves v x y r 1 := by rw [hq]; simp
  obtain ⟨hpL,hpr,hpPaid⟩ := mem_starLeaves.mp hpMem
  obtain ⟨hqL,hqr,hqPaid⟩ := mem_starLeaves.mp hqMem
  have hpq : p ≠ q := fun he => Finset.disjoint_left.mp h.disjoint hpMem (he.symm ▸ hqMem)
  have hCfg : DistinctOverlap11 v x y r p q := by
    refine ⟨h.nonnegative,h.distinct,h.favorite,hpr.symm,hqr.symm,hpq,h.hub_pure,
      hpL,hqL,star11_paid_iff_of_leaf_eq h.star hp,star11_paid_iff_of_leaf_eq h.star hq,
      hY,star11_paid_strict ctx hpPaid,star11_paid_strict ctx hqPaid⟩
  exact star11_distinct_overlap_complete hCfg hnd

theorem singleton_native_star_from_only_large_astra
    (large : SingletonLargeNativeStarPort) : SmallDisjointNativeStarCase := by
  intro v x y r ctx h hY hnd hc
  have hboth : ¬ BothClansPaid v x y := by
    rintro ⟨_,⟨j,hj,P,hP⟩⟩
    exact hY j hj ⟨P,hP⟩
  have hshared := no_normalized_shared_hub_of_disjoint h hY
  have hplus0 := Finset.card_pos.mpr h.nonempty_zero
  have hplus1 := Finset.card_pos.mpr h.nonempty_one
  rcases hc with h0 | h1
  · by_cases h1 : (starLeaves v x y r 1).card = 1
    · exact exact_native_11_astra ctx h hY hnd h0 h1
    by_cases h2 : (starLeaves v x y r 1).card = 2
    · obtain ⟨p,q,s,hs⟩ := StarResidual12Pro.swapped_context_of_native_leaf_counts
        ctx hboth hshared ⟨r,h.star⟩ h0 h2
      exact unpermute_rows_complete_efx (Equiv.swap (0 : Agent) 1)
        (hs.complete_of_no_dominant (StarResidual12Pro.no_dominant_swap hnd))
    · exact large v x y r ctx h hY hnd (Or.inl ⟨h0,by omega⟩)
  · by_cases h0 : (starLeaves v x y r 0).card = 1
    · exact exact_native_11_astra ctx h hY hnd h0 h1
    by_cases h2 : (starLeaves v x y r 0).card = 2
    · obtain ⟨p,q,s,hs⟩ := StarResidual12Pro.context_of_native_leaf_counts
        ctx hboth hshared ⟨r,h.star⟩ h2 h1
      exact hs.complete_of_no_dominant hnd
    · exact large v x y r ctx h hY hnd (Or.inr ⟨h1,by omega⟩)

theorem star_residual_from_only_large_singleton_astra
    (large : SingletonLargeNativeStarPort) : StarResidualCase :=
  star_residual_from_only_singleton_markets_astra
    (singleton_native_star_from_only_large_astra large)

/-- The exact normalized singleton versus at-least-three port. The
only additional transport is a 0/1 swap, fixing both foreign rows and
every physical good. -/
theorem singleton_large_native_star_astra : SingletonLargeNativeStarPort := by
  intro v x y r ctx h _hY hnd hWidths
  rcases hWidths with ⟨hsingle,hmany⟩ | ⟨hsingle,hmany⟩
  · let w := swapNativeVal v
    let e := Equiv.swap (0 : Agent) 1
    have hwp : ∀ j, Favorite w j (twoClanAnchors x y j) :=
      (StarResidual12Pro.swap_strict_context ctx).favorite
    have hforeign : ∀ i : Agent, i = 2 ∨ i = 3 →
        ∀ P : Finset Good, P ⊆ pureGoods x y → P.card ≤ 2 → value w i P ≤ w i y := by
      intro i hi P hPL hPc
      have he : e i = i := by
        rcases hi with rfl | rfl <;> simp [e,Equiv.swap_apply_def]
      change value v (e i) P ≤ v (e i) y
      rw [he]
      exact h.foreign_pairs i hi P hPL hPc
    have hleaf (j : Agent) : starLeaves w x y r j = starLeaves v x y r (e j) :=
      StarResidual12Pro.swap_native_leaves v x y r j
    have h0 : e 0 = 1 := Equiv.swap_apply_left _ _
    have h1 : e 1 = 0 := Equiv.swap_apply_right _ _
    have hw : StarResidual13Plus.Context w x y r :=
      ⟨fun j g => h.nonnegative (e j) g,h.distinct,hwp,h.hub_pure,
        by simpa only [w,StarResidual12Pro.swap_native_support] using h.star,
        hforeign,by simpa only [hleaf,h0,h1] using h.disjoint.symm,
        by simpa only [hleaf,h0] using hmany,by simpa only [hleaf,h1] using hsingle,
        StarResidual12Pro.no_dominant_swap hnd⟩
    exact unpermute_rows_complete_efx e (StarResidual13Plus.complete hw)
  · exact StarResidual13Plus.complete
      ⟨h.nonnegative,h.distinct,h.favorite,h.hub_pure,h.star,h.foreign_pairs,
        h.disjoint,hmany,hsingle,hnd⟩

/-- Assembled literal residual endpoint: both native markets of size at
least two, or exact 1+1, 1+2, and 1+3-or-more native-market widths. -/
theorem star_residual_astra : StarResidualCase :=
  star_residual_from_only_large_singleton_astra singleton_large_native_star_astra

end Pro22TwoClans

#print axioms Pro22TwoClans.star_residual_astra
