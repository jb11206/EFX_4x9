import EFXFourThird.BothUncappedRouter

/-! Exhaustive three-favorite router from the pinned hand manuscript.
The four still-unported exit theorems are explicit arguments, not axioms. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

structure OrientedThreeAnchors (v : Valuation) (x y z : Good) : Prop where
  nonnegative : Nonnegative v
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  favorites : ∀ i, Favorite v i (threeAnchors x y z i)
  no_seed : ¬ ∃ P g, PairSeed v (threeAnchors x y z) P g
  anchor_order : v 1 z ≤ v 1 y
  pure_ceiling : ∀ t ∈ threeTails x y z, v 1 t ≤ v 1 y

def NativePurePairCap (v : Valuation) (i : Agent) (f : Good) (L : Finset Good) : Prop :=
  ∀ T : Finset Good, T ⊆ L → T.card = 2 → value v i T ≤ v i f

/-- Exact input types for the four detached subproofs still to assemble. -/
structure ThreeAnchorMissingExits : Prop where
  lower_cap : ∀ (v : Valuation) (x y z : Good),
    OrientedThreeAnchors v x y z →
    NativePurePairCap v 3 z (threeTails x y z) →
    HasCompleteEFX v
  higher_cap : ∀ (v : Valuation) (x y z : Good),
    OrientedThreeAnchors v x y z →
    NativePurePairCap v 2 y (threeTails x y z) →
    HasCompleteEFX v
  padded : ∀ (v : Valuation) (x y z : Good),
    OrientedThreeAnchors v x y z →
    (¬ NativePurePairCap v 2 y (threeTails x y z)) →
    (¬ NativePurePairCap v 3 z (threeTails x y z)) →
    ∀ r P, PaddedNative v (threeTails x y z) y z r P →
    HasCompleteEFX v
  common_surplus : ∀ (v : Valuation) (x y z : Good),
    OrientedThreeAnchors v x y z →
    (¬ NativePurePairCap v 2 y (threeTails x y z)) →
    (¬ NativePurePairCap v 3 z (threeTails x y z)) →
    ∀ d e, CommonNativeLarge v (threeTails x y z) y z d e →
    HasCompleteEFX v

theorem oriented_three_anchors_route
    (missing : ThreeAnchorMissingExits)
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z) :
    HasCompleteEFX v := by
  classical
  let L := threeTails x y z
  by_cases hd : NativePurePairCap v 3 z L
  · exact missing.lower_cap v x y z ctx hd
  by_cases hc : NativePurePairCap v 2 y L
  · exact missing.higher_cap v x y z ctx hc
  have hFail (i : Agent) (f : Good) (h : ¬ NativePurePairCap v i f L) :
      ∃ T : Finset Good, T ⊆ L ∧ T.card = 2 ∧ v i f < value v i T := by
    unfold NativePurePairCap at h
    push Not at h
    exact h
  obtain hPad | hSurplus := three_anchors_both_uncapped_pad_or_large v L
    (threeTails_card x y z ctx.xy ctx.xz ctx.yz) y z (ctx.favorites 3)
    (hFail 2 y hc) (hFail 3 z hd)
  · obtain ⟨r,P,hP⟩ := hPad
    exact missing.padded v x y z ctx hc hd r P hP
  · obtain ⟨d,e,hP⟩ := hSurplus
    exact missing.common_surplus v x y z ctx hc hd d e hP

theorem normalized_three_anchors_route
    (missing : ThreeAnchorMissingExits)
    {v : Valuation} (hn : Nonnegative v) (x y z : Good)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hFav : ∀ i, Favorite v i (threeAnchors x y z i)) :
    HasCompleteEFX v := by
  classical
  by_cases hSeed : ∃ P g, PairSeed v (threeAnchors x y z) P g
  · obtain ⟨_,_,hs⟩ := hSeed
    exact complete_four_paid_pairs hn hFav hs
  by_cases hPure : ∃ (i : Agent) (t : Good), (i = 0 ∨ i = 1) ∧
      t ∈ threeTails x y z ∧ v i y ≤ v i t ∧ v i z ≤ v i t
  · obtain ⟨i,t,hi,ht,hy,hz⟩ := hPure
    exact three_anchors_shared_pure_atom_complete hn x y z hxy hxz hyz hFav i hi t ht hy hz
  rcases le_total (v 1 z) (v 1 y) with hOrder | hOrder
  · apply oriented_three_anchors_route missing
    refine ⟨hn,hxy,hxz,hyz,hFav,hSeed,hOrder,?_⟩
    intro t ht
    by_contra! h
    exact hPure ⟨1,t,Or.inr rfl,ht,h.le,hOrder.trans h.le⟩
  · let e := Equiv.swap (2 : Agent) 3
    let w : Valuation := fun i g => v (e i) g
    have refl1 : e 1 = 1 := by decide
    have hFav' (i : Agent) : Favorite w i (threeAnchors x z y i) := by
      rw [caps_last_swap]
      exact hFav (e i)
    have hNo' : ¬ ∃ P g, PairSeed w (threeAnchors x z y) P g := by
      rintro ⟨P,g,h⟩
      exact hSeed ⟨_,g,pairSeed_unpermute_rows e (caps_last_swap x y z) h⟩
    apply unpermute_rows_complete_efx e
    change HasCompleteEFX w
    apply oriented_three_anchors_route missing
    refine ⟨fun i g => hn (e i) g,hxz,hxy,hyz.symm,hFav',hNo',?_,?_⟩
    · change v (e 1) y ≤ v (e 1) z
      rwa [refl1]
    · intro t ht
      change v (e 1) t ≤ v (e 1) z
      rw [refl1]
      rw [same_tails_swap] at ht
      by_contra! h
      exact hPure ⟨1,t,Or.inr rfl,ht,hOrder.trans h.le,h.le⟩

/-- Three favorites reduced to precisely the four still-open Lean exits.
The result is conditional until those exact hand manuscripts are ported. -/
theorem three_favorite_card_route
    (missing : ThreeAnchorMissingExits)
    (v : Valuation) (p : Agent → Good)
    (hn : Nonnegative v) (hf : ∀ i, Favorite v i (p i)) (hCard : imageCard p = 3) :
    HasCompleteEFX v := by
  obtain ⟨e,x,y,z,hxy,hxz,hyz,he⟩ := normalize_three_favorites p hCard
  let w : Valuation := fun i g => v (e i) g
  have hw (i : Agent) : Favorite w i (threeAnchors x y z i) := by
    change Favorite w i ((![x,x,y,z] : Agent → Good) i)
    rw [← congrFun he i]
    exact hf (e i)
  exact unpermute_rows_complete_efx e
    (normalized_three_anchors_route missing (fun i g => hn (e i) g) x y z hxy hxz hyz hw)

end EFXFourThird
