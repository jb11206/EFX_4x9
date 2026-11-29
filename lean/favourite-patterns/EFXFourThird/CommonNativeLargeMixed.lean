import EFXFourThird.CommonNativeLargeBalanced

/-! Actual mixed-head spends M and N in the large-C common-native proof. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

structure NativeOuterTripleCaps (v : Valuation) (x : Good) (P T : Finset Good) : Prop where
  a_head : LiteralHeadCap v 0 T (v 0 x)
  b_head : LiteralHeadCap v 1 T (v 1 x)
  d_head : LiteralHeadCap v 3 T (value v 3 P)

/-- The common native budget buys a three-set with one actual anchor
and two outside atoms, but says nothing about a raw y+z head. -/
theorem native_outer_triple_caps
    {v : Valuation} {x y z : Good} {P : Finset Good}
    (ctx : CommonNativeCaps v x y z (threeTails x y z) P)
    (Q : Finset Good) (hQ : Q ⊆ threeTails x y z \ P) (hc : Q.card = 2)
    (f : Good) (hf : f = y ∨ f = z) :
    NativeOuterTripleCaps v x P (insert f Q) := by
  have hQL : Q ⊆ threeTails x y z := fun _ h => (Finset.mem_sdiff.mp (hQ h)).1
  have hfn : f ∉ Q := by
    intro hm
    have hh := threeTails_avoids (hQL hm)
    rcases hf with h | h
    · exact hh.2.1 h
    · exact hh.2.2 h
  have capX (i : Agent) (hi : i = 0 ∨ i = 1) :
      LiteralHeadCap v i (insert f Q) (v i x) := by
    apply literal_insert_pair_heads i Q f _ hc hfn (ctx.shared_pure i hi Q hQL hc)
    intro g hg
    rcases hf with h | h
    · rw [h]; exact (ctx.shared_y_tail i hi g (hQ hg)).le
    · rw [h]; exact (ctx.shared_z_tail i hi g (hQ hg)).le
  refine ⟨capX 0 (Or.inl rfl),capX 1 (Or.inr rfl),?_⟩
  apply literal_insert_pair_heads 3 Q f _ hc hfn (ctx.d_pure_pair Q hQL hc)
  intro g hg
  rcases hf with h | h
  · rw [h]; exact (ctx.d_y_tail g (hQ hg)).le
  · rw [h]; exact (ctx.d_z_tail g (hQ hg)).le

private theorem singleton_head_from_nonnegative
    {v : Valuation} (hn : Nonnegative v) (i : Agent) (x : Good) (W : Finset Good) :
    LiteralHeadCap v i ({x} : Finset Good) (value v i W) := by
  intro a ha
  have he : a = x := Finset.mem_singleton.mp ha
  subst a
  simpa [value] using value_nonnegative v hn i W

/-! M and N use the same physical triple heads and different receipt
budgets. Writing the inventories separately prevents any presumed custody. -/
theorem common_native_mixed_M
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    {P : Finset Good} (hPL : P ⊆ threeTails x y z) (hPc : P.card = 2)
    (W U : Finset Good)
    (stock : Complete (![({x} : Finset Good),W,U,P] : Agent → Finset Good))
    (wOuter : NativeOuterTripleCaps v x P W) (uOuter : NativeOuterTripleCaps v x P U)
    (hBf : v 1 y ≤ value v 1 W) (hCf : v 2 y ≤ value v 2 U)
    (bU : LiteralHeadCap v 1 U (value v 1 W))
    (cW : LiteralHeadCap v 2 W (value v 2 U)) : HasCompleteEFX v := by
  let X : Agent → Finset Good := ![{x},W,U,P]
  refine ⟨X,stock,?_⟩
  intro i j g hg
  fin_cases j
  · exact singleton_head_from_nonnegative ctx.nonnegative i x (X i) g hg
  · fin_cases i
    · simpa [X,value] using wOuter.a_head g hg
    · exact value_erase_le v ctx.nonnegative 1 W g hg
    · exact cW g hg
    · exact wOuter.d_head g hg
  · fin_cases i
    · simpa [X,value] using uOuter.a_head g hg
    · exact bU g hg
    · exact value_erase_le v ctx.nonnegative 2 U g hg
    · exact uOuter.d_head g hg
  · fin_cases i
    · have fA : Favorite v 0 x := ctx.favorites 0
      simpa [X,value] using small_bundle_head_le_favorite v ctx.nonnegative 0 x fA P hPc.le g hg
    · exact (pair_head_cap_from_atom_cap 1 P hPc (v 1 y)
        (fun a ha => ctx.pure_ceiling a (hPL ha)) g hg).trans hBf
    · exact (small_bundle_head_le_favorite v ctx.nonnegative 2 y
        (ctx.favorites 2) P hPc.le g hg).trans hCf
    · exact value_erase_le v ctx.nonnegative 3 P g hg

theorem common_native_mixed_N
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    {P : Finset Good} (hPc : P.card = 2)
    (W U : Finset Good)
    (stock : Complete (![U,({x} : Finset Good),W,P] : Agent → Finset Good))
    (wOuter : NativeOuterTripleCaps v x P W) (uOuter : NativeOuterTripleCaps v x P U)
    (hAf : v 0 x ≤ value v 0 U) (hCf : v 2 y ≤ value v 2 W)
    (cU : LiteralHeadCap v 2 U (value v 2 W)) : HasCompleteEFX v := by
  let X : Agent → Finset Good := ![U,{x},W,P]
  refine ⟨X,stock,?_⟩
  intro i j g hg
  fin_cases j
  · fin_cases i
    · exact value_erase_le v ctx.nonnegative 0 U g hg
    · simpa [X,value] using uOuter.b_head g hg
    · exact cU g hg
    · exact uOuter.d_head g hg
  · exact singleton_head_from_nonnegative ctx.nonnegative i x (X i) g hg
  · fin_cases i
    · exact (wOuter.a_head g hg).trans hAf
    · simpa [X,value] using wOuter.b_head g hg
    · exact value_erase_le v ctx.nonnegative 2 W g hg
    · exact wOuter.d_head g hg
  · fin_cases i
    · exact (small_bundle_head_le_favorite v ctx.nonnegative 0 x
        (ctx.favorites 0) P hPc.le g hg).trans hAf
    · simpa [X,value] using small_bundle_head_le_favorite v ctx.nonnegative 1 x
        (ctx.favorites 1) P hPc.le g hg
    · exact (small_bundle_head_le_favorite v ctx.nonnegative 2 y
        (ctx.favorites 2) P hPc.le g hg).trans hCf
    · exact value_erase_le v ctx.nonnegative 3 P g hg

end EFXFourThird
