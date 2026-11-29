import EFXFourThird.WeakBMandatoryLowDComplete

/-! The weak-native strong-D side uses the same actual two-row market.
In its moderate corner C's strict gap buys the literal mixed side,
so no global B pure-three cap is needed. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 3900000 in
theorem weak_mandatory_D_two_pad_guarded
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    {G R : Finset Good} (gs : MandatoryGStocks x y z G R)
    (rBelow : ∀ (i : Agent) (W : Finset Good), W ⊆ R → value v i W ≤ v i z)
    (aZ : ∀ t ∈ R, v 0 z + v 0 t ≤ v 0 x)
    (dMargin : ∀ t ∈ R, v 3 z + v 3 t < value v 3 G)
    (top : ∀ r ∈ R, ∀ g ∈ G, v 3 r ≤ v 3 g)
    (a3 : ∀ T : Finset Good, T ⊆ threeTails x y z → T.card = 3 → value v 0 T ≤ v 0 x)
    (c3 : ∀ T : Finset Good, T ⊆ threeTails x y z → T.card = 3 → value v 2 T ≤ v 2 y)
    (gapC : ∀ T : Finset Good, T ⊆ R → T.card = 2 → v 2 z + value v 2 T < v 2 y)
    (fee : ∃ T : Finset Good, T ⊆ R ∧ T.card = 2 ∧ value v 3 G < v 3 z + value v 3 T) :
    HasCompleteEFX v := by
  obtain ⟨T,tR,tc,price⟩ := fee
  let R₁ := R \ T
  have r1 : R₁.card = 1 := by change (R \ T).card = 1; rw [Finset.card_sdiff_of_subset tR,gs.rCard,tc]
  obtain ⟨t,rt⟩ := Finset.card_eq_one.mp r1
  have tR' : t ∈ R₁ := by simp [rt]
  have tR0 := (Finset.mem_sdiff.mp tR').1
  have nt := (Finset.mem_sdiff.mp tR').2
  have tails : ScalarStock R ({t} : Finset Good) T := by
    rw [← rt]
    refine ⟨Finset.disjoint_left.mpr (fun _ hU hT => (Finset.mem_sdiff.mp hU).2 hT),?_⟩
    ext d
    by_cases e : d ∈ T
    · simp [R₁,e,tR e]
    · simp [R₁,e]
  let U := insert t G
  let Z := insert z T
  have tNot : t ∉ G := fun hm => Finset.disjoint_left.mp gs.dis hm tR0
  have uc : U.card = 4 := by change (insert t G).card = 4; rw [Finset.card_insert_of_notMem tNot,gs.gCard]
  have us := Finset.insert_subset (gs.rSub tR0) gs.gSub
  have du : value v 3 G ≤ value v 3 U :=
    value_subset_monotone ctx.nonnegative 3 (Finset.subset_insert _ _)
  have zp : value v 3 G < value v 3 Z := by
    have nz : z ∉ T := fun h => (threeTails_avoids (gs.rSub (tR h))).2.2 rfl
    change value v 3 G < value v 3 (insert z T)
    rw [value_insert v 3 z _ nz]
    exact price
  have aU : ∀ g ∈ U, value v 0 (U.erase g) ≤ v 0 x := by
    intro g hg
    exact a3 _ ((Finset.erase_subset _ _).trans us) (by rw [Finset.card_erase_of_mem hg,uc])
  have cU : ∀ g ∈ U, value v 2 (U.erase g) ≤ v 2 y := by
    intro g hg
    exact c3 _ ((Finset.erase_subset _ _).trans us) (by rw [Finset.card_erase_of_mem hg,uc])
  have guard := mandatory_G_pays_anchored_head ctx gs tR tc.le (Or.inr rfl) rBelow aZ
    (fun r hr => (dMargin r hr).le)
  have ds : ScalarIsEFX v 3 U Z := by
    constructor
    · intro g hg
      have size : (U.erase g).card = 3 := by rw [Finset.card_erase_of_mem hg,uc]
      apply le_trans _ zp.le
      refine pure_equal_card_exchange_bound 3 G (U.erase g) (gs.gCard.trans size.symm) (v 3 t) ?_ ?_
      · intro a ha
        exact top t tR0 a (Finset.mem_sdiff.mp ha).1
      · intro a ha
        obtain ⟨u,n⟩ := Finset.mem_sdiff.mp ha
        rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase u) with e | e
        · rw [e]
        · exact (n e).elim
    · intro g hg
      exact (guard.2 g hg).trans du
  have bank := mandatory_D_two_pad_complete_stock ctx gs tR0 tails
  have cZ : ∀ g ∈ Z, value v 2 (Z.erase g) ≤ v 2 y := by
    have zNot : z ∉ T := fun h => (threeTails_avoids (gs.rSub (tR h))).2.2 rfl
    have capped : value v 2 Z ≤ v 2 y := by
      change value v 2 (insert z T) ≤ v 2 y
      rw [value_insert v 2 z _ zNot]
      exact (gapC T tR tc).le
    exact fun g hg => (value_erase_le v ctx.nonnegative 2 Z g hg).trans capped
  exact lower_cap_high_B_two_bare_D_cut ctx U Z bank ds aU guard.1 cU cZ

set_option maxHeartbeats 2800000 in
theorem weak_mandatory_strict_D_price_complete
    {v : Valuation} {x y z q m n : Good} (ctx : OrientedThreeAnchors v x y z)
    (gs : MandatoryGStocks x y z ({q,m,n} : Finset Good) (threeTails x y z \ {q,m,n}))
    (below : ∀ (i : Agent) (H : Finset Good), H ⊆ threeTails x y z →
      (q ∉ H ∨ m ∉ H ∨ n ∉ H) → value v i H < v i z)
    (top : ∀ r ∈ (threeTails x y z \ {q,m,n}), ∀ g ∈ ({q,m,n} : Finset Good), v 3 r ≤ v 3 g)
    (aG : value v 0 ({q,m,n} : Finset Good) ≤ v 0 x)
    (margin : ∀ r ∈ (threeTails x y z \ {q,m,n}), v 3 z + v 3 r < value v 3 ({q,m,n} : Finset Good)) :
    HasCompleteEFX v := by
  let G : Finset Good := {q,m,n}
  let R := threeTails x y z \ G
  have gCaps := mandatory_G_physical_head_caps gs.gSub below
  have rBelow (i : Agent) (T : Finset Good) (ts : T ⊆ R) : value v i T ≤ v i z :=
    (mandatory_R_whole_below_z below i T ts).le
  obtain ⟨r0,hr0⟩ := Finset.card_pos.mp (show 0 < R.card by rw [gs.rCard]; decide)
  have df : v 3 z ≤ value v 3 G :=
    (le_add_of_nonneg_right (ctx.nonnegative 3 r0)).trans (margin r0 hr0).le
  by_cases charge : ∃ r ∈ R, v 0 x < v 0 z + v 0 r ∨ v 1 x < v 1 z + v 1 r
  · obtain ⟨r,hr,v⟩ := charge
    exact mandatory_paid_G_charged_z ctx gs gCaps hr df v
  have aZ (r : Good) (hr : r ∈ R) : v 0 z + v 0 r ≤ v 0 x := by
    by_contra! h; exact charge ⟨r,hr,Or.inl h⟩
  have bZ (r : Good) (hr : r ∈ R) : v 1 z + v 1 r ≤ v 1 x := by
    by_contra! h; exact charge ⟨r,hr,Or.inr h⟩
  have margin0 (r : Good) (hr : r ∈ R) : v 3 z + v 3 r ≤ value v 3 G := (margin r hr).le
  rcases mandatory_omission_market ctx.nonnegative ctx.anchor_order (ctx.favorites 2 z) R ⟨r0,hr0⟩ with
    ⟨t,ht,cross⟩ | empty | ⟨r,hr,gaps⟩
  · exact mandatory_D_strong_market_cross ctx gs gCaps rBelow margin0 aZ ht cross
  swap
  · exact mandatory_D_strong_common_greatest_exit ctx gs gCaps rBelow margin0 hr gaps
  have gaps (i : Agent) (f : ∀ r ∈ R, ¬ MandatoryT v i y z R r)
      (T : Finset Good) (ts : T ⊆ R) (tc : T.card = 2) : v i z + value v i T < v i y := by
    obtain ⟨t,ht,eq⟩ := mandatory_omission_for_actual_pair gs.rCard tc ts
    have h : v i z + value v i (R.erase t) < v i y := lt_of_not_ge (f t ht)
    rwa [eq] at h
  have gapB := gaps 1 empty.1
  have gapC := gaps 2 empty.2
  by_cases cp : v 2 y ≤ value v 2 G
  · exact mandatory_C_paid_at_two_strict_gaps ctx gs gCaps rBelow aZ gapB gapC cp
  have cg : value v 2 G ≤ v 2 y := (lt_of_not_ge cp).le
  by_cases fee : ∃ T : Finset Good, T ⊆ R ∧ T.card = 2 ∧ value v 3 G < v 3 z + value v 3 T
  · have a3 := mandatory_all_three_caps_from_G gs.gCard below 0 (v 0 x) (ctx.favorites 0 z) aG
    have c3 := mandatory_all_three_caps_from_G gs.gCard below 2 (v 2 y) (ctx.favorites 2 z) cg
    exact weak_mandatory_D_two_pad_guarded ctx gs rBelow aZ margin top a3 c3 gapC fee
  have dS (T : Finset Good) (ts : T ⊆ R) (tc : T.card = 2) : v 3 z + value v 3 T ≤ value v 3 G := by
    by_contra! h; exact fee ⟨T,ts,tc,h⟩
  exact mandatory_D_strong_two_empty_gap_complete ctx gs gCaps rBelow df dS gapB gapC bZ

end EFXFourThird
