import EFXFourThird.ThreeAnchorRouter

/-!
# Higher detached-cap entrances

Source route: `three-anchors-higher-capped-ordinary-weak-d-complete.md`
at hand-proof commit `21ec19824fc1bc2f7b8c2d1597c4aaee30ecfc24`.
Definitions and checked entrances are imported from checkpoint
`e0352b41ca42c8fd1c59106c1cd0d36727fd04b2`.

This file changes only the names of the four rows when using the lower-cap
endpoint. It never renames or reselects a physical good, so the physical
`Fin 9` tie order and every literal deletion are preserved.

UNCHECKED SOURCE: the pinned Lean toolchain was unavailable in the writing
environment. The lower-cap endpoint is an explicit theorem parameter owned
by the separate lower-cap worker; it is not an axiom or a claim proved here.
-/

namespace Pro211HigherCap

open EFXFourThird EFXThirdMethod.Foundation

/-- Exact lower-cap interface used twice by the pinned higher-cap route.
Its proof is supplied by the separate lower-cap branch. -/
abbrev LowerCapEndpoint : Prop :=
  ∀ (v : Valuation) (x y z : Good),
    OrientedThreeAnchors v x y z →
    NativePurePairCap v 3 z (threeTails x y z) →
    HasCompleteEFX v

/-- Reduce the entire higher-cap interface to the part where D is uncapped
and A prices y at least as highly as z. The callback is an explicit proof
argument; no assumption about a unique favourite is used.

The row permutation in the last case is exactly
`(new A,new B,new C,new D) = (old B,old A,old D,old C)`, with
`(new x,new y,new z) = (old x,old z,old y)`. Thus the old C cap becomes the
new lower detached cap, and the new B order is checked at the old A row. -/
theorem higher_cap_reduce
    (lower : LowerCapEndpoint)
    (core : ∀ (v : Valuation) (x y z : Good),
      OrientedThreeAnchors v x y z →
      NativePurePairCap v 2 y (threeTails x y z) →
      (¬ NativePurePairCap v 3 z (threeTails x y z)) →
      v 0 z ≤ v 0 y → HasCompleteEFX v)
    {v : Valuation} {x y z : Good}
    (ctx : OrientedThreeAnchors v x y z)
    (capC : NativePurePairCap v 2 y (threeTails x y z)) :
    HasCompleteEFX v := by
  classical
  by_cases capD : NativePurePairCap v 3 z (threeTails x y z)
  · exact lower v x y z ctx capD
  by_cases aOrder : v 0 z ≤ v 0 y
  · exact core v x y z ctx capC capD aOrder
  have aReverse : v 0 y ≤ v 0 z := (lt_of_not_ge aOrder).le
  by_cases aPure : ∃ t ∈ threeTails x y z, v 0 z ≤ v 0 t
  · obtain ⟨t,ht,hz⟩ := aPure
    exact three_anchors_shared_pure_atom_complete ctx.nonnegative x y z
      ctx.xy ctx.xz ctx.yz ctx.favorites 0 (Or.inl rfl) t ht
      (aReverse.trans hz) hz
  let e : Equiv.Perm Agent :=
    (Equiv.swap (0 : Agent) 1).trans (Equiv.swap (2 : Agent) 3)
  let w : Valuation := fun i g => v (e i) g
  have row0 : e 0 = 1 := by decide
  have row1 : e 1 = 0 := by decide
  have row2 : e 2 = 3 := by decide
  have row3 : e 3 = 2 := by decide
  have caps (i : Agent) :
      threeAnchors x z y i = threeAnchors x y z (e i) := by
    fin_cases i
    · change threeAnchors x z y 0 = threeAnchors x y z (e 0)
      rw [row0]
      rfl
    · change threeAnchors x z y 1 = threeAnchors x y z (e 1)
      rw [row1]
      rfl
    · change threeAnchors x z y 2 = threeAnchors x y z (e 2)
      rw [row2]
      rfl
    · change threeAnchors x z y 3 = threeAnchors x y z (e 3)
      rw [row3]
      rfl
  have favorites' (i : Agent) : Favorite w i (threeAnchors x z y i) := by
    rw [caps]
    exact ctx.favorites (e i)
  have noSeed' : ¬ ∃ P g, PairSeed w (threeAnchors x z y) P g := by
    rintro ⟨P,g,hs⟩
    exact ctx.no_seed ⟨_,g,pairSeed_unpermute_rows e caps hs⟩
  have ctx' : OrientedThreeAnchors w x z y := by
    refine ⟨fun i g => ctx.nonnegative (e i) g,ctx.xz,ctx.xy,ctx.yz.symm,
      favorites',noSeed',?_,?_⟩
    · change v (e 1) y ≤ v (e 1) z
      rw [row1]
      exact aReverse
    · intro t ht
      change v (e 1) t ≤ v (e 1) z
      rw [row1]
      rw [same_tails_swap] at ht
      by_contra! costly
      exact aPure ⟨t,ht,costly.le⟩
  have cap' : NativePurePairCap w 3 y (threeTails x z y) := by
    intro T hT hTwo
    change value v (e 3) T ≤ v (e 3) y
    rw [row3]
    rw [same_tails_swap] at hT
    exact capC T hT hTwo
  exact unpermute_rows_complete_efx (v := v) e (lower w x z y ctx' cap')

/-- Remove the no-seed bookkeeping from a supplied higher-cap endpoint.
This is the manuscript's actual price signature, including equality in B's
ordering and C's pure-pair cap. The selected physical labels may tie with
other maxima at their rows. -/
theorem higher_cap_from_favorites
    (higher : ∀ (v : Valuation) (x y z : Good),
      OrientedThreeAnchors v x y z →
      NativePurePairCap v 2 y (threeTails x y z) →
      HasCompleteEFX v)
    {v : Valuation} (hn : Nonnegative v) (x y z : Good)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (favorites : ∀ i, Favorite v i (threeAnchors x y z i))
    (bOrder : v 1 z ≤ v 1 y)
    (bPure : ∀ t ∈ threeTails x y z, v 1 t ≤ v 1 y)
    (capC : NativePurePairCap v 2 y (threeTails x y z)) :
    HasCompleteEFX v := by
  classical
  by_cases seed : ∃ P g, PairSeed v (threeAnchors x y z) P g
  · obtain ⟨P,g,hs⟩ := seed
    exact complete_four_paid_pairs hn favorites hs
  · exact higher v x y z ⟨hn,hxy,hxz,hyz,favorites,seed,bOrder,bPure⟩ capC

end Pro211HigherCap
