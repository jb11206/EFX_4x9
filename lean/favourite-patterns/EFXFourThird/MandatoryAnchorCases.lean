import EFXFourThird.MandatoryBScalar

/-! Exact literal A/D guards for the anchored mandatory cut, and the
strong-B exits where B or C buys the actual lower detached anchor
together with two of the three physical low pads. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem mandatory_G_pays_anchored_head
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    {G R T : Finset Good} {f : Good}
    (gs : MandatoryGStocks x y z G R) (sR : T ⊆ R) (sc : T.card ≤ 2)
    (fmark : f = y ∨ f = z)
    (rBelow : ∀ (i : Agent) (W : Finset Good), W ⊆ R → value v i W ≤ v i z)
    (aNo : ∀ t ∈ R, v 0 f + v 0 t ≤ v 0 x)
    (dMargin : ∀ t ∈ R, v 3 z + v 3 t ≤ value v 3 G) :
    (∀ g ∈ insert f T, value v 0 ((insert f T).erase g) ≤ v 0 x) ∧
    (∀ g ∈ insert f T, value v 3 ((insert f T).erase g) ≤ value v 3 G) := by
  have nf : f ∉ T := by
    intro fm
    have hh := (threeTails_avoids (gs.rSub (sR fm))).2
    rcases fmark with he | he
    · exact hh.1 he
    · exact hh.2 he
  have af : Favorite v 0 x := ctx.favorites 0
  have df : Favorite v 3 z := ctx.favorites 3
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0 < R.card by rw [gs.rCard]; decide)
  have dg : v 3 z ≤ value v 3 G :=
    (le_add_of_nonneg_right (ctx.nonnegative 3 d)).trans (dMargin d hd)
  exact ⟨mandatory_literal_anchor_guards 0 f T (v 0 x) nf sc ctx.nonnegative
      (ctx.nonnegative 0 x) (af f) (fun t _ => af t)
      ((rBelow 0 T sR).trans (af z)) (fun t ht => aNo t (sR ht)),
    mandatory_literal_anchor_guards 3 f T (value v 3 G) nf sc ctx.nonnegative
      (value_nonnegative v ctx.nonnegative 3 G) ((df f).trans dg)
      (fun t _ => (df t).trans dg) ((rBelow 3 T sR).trans dg)
      (fun t ht => (add_le_add (df f) le_rfl).trans (dMargin t (sR ht)))⟩

theorem mandatory_B_fee_scalar_exit
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    {G R : Finset Good} (gs : MandatoryGStocks x y z G R)
    (gCaps : ∀ i (h : Good), h ∈ G → value v i (G.erase h) ≤ v i z)
    (rBelow : ∀ (i : Agent) (W : Finset Good), W ⊆ R → value v i W ≤ v i z)
    (aY : ∀ t ∈ R, v 0 y + v 0 t ≤ v 0 x)
    (aZ : ∀ t ∈ R, v 0 z + v 0 t ≤ v 0 x)
    (dMargin : ∀ t ∈ R, v 3 z + v 3 t ≤ value v 3 G)
    (fee : ∃ T : Finset Good, T ⊆ R ∧ T.card = 2 ∧ v 1 y ≤ v 1 z + value v 1 T) :
    HasCompleteEFX v := by
  obtain ⟨S,T,stock,sc,tc,bSc⟩ := mandatory_B_anchored_scalar_cut ctx gs (rBelow 1) fee
  have sy := mandatory_G_pays_anchored_head ctx gs stock.left_subset sc (Or.inl rfl) rBelow aY dMargin
  have sz := mandatory_G_pays_anchored_head ctx gs stock.right_subset tc (Or.inr rfl) rBelow aZ dMargin
  exact mandatory_C_chooser_B_scalar_finish ctx gs stock bSc sy.1 sz.1 sy.2 sz.2 gCaps

theorem mandatory_C_fee_at_strict_B_gap
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    {G R : Finset Good} (gs : MandatoryGStocks x y z G R)
    (gCaps : ∀ i (h : Good), h ∈ G → value v i (G.erase h) ≤ v i z)
    (rBelow : ∀ (i : Agent) (W : Finset Good), W ⊆ R → value v i W ≤ v i z)
    (aY : ∀ t ∈ R, v 0 y + v 0 t ≤ v 0 x)
    (aZ : ∀ t ∈ R, v 0 z + v 0 t ≤ v 0 x)
    (dMargin : ∀ t ∈ R, v 3 z + v 3 t ≤ value v 3 G)
    (gapB : ∀ T : Finset Good, T ⊆ R → T.card = 2 → v 1 z + value v 1 T < v 1 y)
    (fee : ∃ T : Finset Good, T ⊆ R ∧ T.card = 2 ∧ v 2 y ≤ v 2 z + value v 2 T) :
    HasCompleteEFX v := by
  obtain ⟨T,tR,tc,price⟩ := fee
  let S := R \ T
  let Y := insert y S
  let Z := insert z T
  have nrY : y ∉ R := fun h => (threeTails_avoids (gs.rSub h)).2.1 rfl
  have nrZ : z ∉ R := fun h => (threeTails_avoids (gs.rSub h)).2.2 rfl
  have nsY : y ∉ S := fun h => nrY (Finset.mem_sdiff.mp h).1
  have ntZ : z ∉ T := fun h => nrZ (tR h)
  have sc : S.card = 1 := by
    change (R \ T).card = 1
    rw [Finset.card_sdiff_of_subset tR,gs.rCard,tc]
  have tail : ScalarStock R S T := by
    refine ⟨?_,?_⟩
    · exact Finset.disjoint_left.mpr (fun _ hs ht => (Finset.mem_sdiff.mp hs).2 ht)
    · ext d
      simp only [S,Finset.mem_union,Finset.mem_sdiff]
      constructor
      · intro h
        rcases h with h | h
        · exact h.1
        · exact tR h
      · intro h
        by_cases hd : d ∈ T
        · exact Or.inr hd
        · exact Or.inl ⟨h,hd⟩
  have stock : ScalarStock (insert y (insert z R)) Y Z :=
    mandatory_anchored_cut_stock ctx.yz nrY nrZ tail
  have sy := mandatory_G_pays_anchored_head ctx gs tail.left_subset (show S.card ≤ 2 by omega) (Or.inl rfl) rBelow aY dMargin
  have sz := mandatory_G_pays_anchored_head ctx gs tR tc.le (Or.inr rfl) rBelow aZ dMargin
  have bf : v 1 y ≤ value v 1 Y :=
    atom_le_whole_of_member ctx.nonnegative 1 _ (Finset.mem_insert_self _ _)
  have cf : v 2 y ≤ value v 2 Z := by
    change v 2 y ≤ value v 2 (insert z T)
    rw [value_insert v 2 z _ ntZ]
    exact price
  have yc : Y.card = 2 := by change (insert y S).card = 2; rw [Finset.card_insert_of_notMem nsY,sc]
  have zB : value v 1 Z ≤ value v 1 Y := by
    change value v 1 (insert z T) ≤ value v 1 Y
    rw [value_insert v 1 z _ ntZ]
    exact (gapB T tR tc).le.trans bf
  exact mandatory_bare_x_cut_literal_finish ctx gs stock (fun W h => by
      rcases h with e | e
      · rw [e]; exact sy.1
      · rw [e]; exact sz.1) (fun W h => by
      rcases h with e | e
      · rw [e]; exact sy.2
      · rw [e]; exact sz.2) gCaps (ctx.anchor_order.trans bf)
      ((show v 2 z ≤ v 2 y from ctx.favorites 2 z).trans cf)
      (fun t ht => (value_erase_le v ctx.nonnegative 1 Z t ht).trans zB)
      (fun t ht => (small_bundle_head_le_favorite v ctx.nonnegative 2 y
        (ctx.favorites 2) Y yc.le t ht).trans cf)

end EFXFourThird
