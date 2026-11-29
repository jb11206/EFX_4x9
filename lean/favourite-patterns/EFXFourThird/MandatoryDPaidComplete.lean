import EFXFourThird.MandatoryDMarketReverse

/-! Complete D-paid mandatory-G wing of the original strong-B branch.
The two-pad weak-margin trial and the strong-D omission market are
exhaustive on physical pairs of the actual three-label remainder. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem mandatory_omission_for_actual_pair
    {R T : Finset Good} (rc : R.card = 3) (tc : T.card = 2) (tR : T ⊆ R) :
    ∃ t ∈ R, R.erase t = T := by
  let O := R \ T
  have c : O.card = 1 := by change (R \ T).card = 1; rw [Finset.card_sdiff_of_subset tR,rc,tc]
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp c
  have htO : t ∈ O := by simp [ht]
  obtain ⟨tm,nT⟩ := Finset.mem_sdiff.mp htO
  refine ⟨t,tm,?_⟩
  symm
  refine Finset.eq_of_subset_of_card_le (fun g hg =>
    Finset.mem_erase.mpr ⟨fun e => nT (e ▸ hg),tR hg⟩) ?_
  rw [Finset.card_erase_of_mem tm,rc,tc]

theorem mandatory_D_strong_omission_complete
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    {G R : Finset Good} (gs : MandatoryGStocks x y z G R)
    (gCaps : ∀ i (h : Good), h ∈ G → value v i (G.erase h) ≤ v i z)
    (below : ∀ (i : Agent) (T : Finset Good), T ⊆ R → value v i T ≤ v i z)
    (dFloor : v 3 z ≤ value v 3 G)
    (dMargin : ∀ u ∈ R, v 3 z + v 3 u ≤ value v 3 G)
    (strong : ∀ T : Finset Good, T ⊆ R → T.card = 2 → v 3 z + value v 3 T ≤ value v 3 G)
    (aZ : ∀ u ∈ R, v 0 z + v 0 u ≤ v 0 x)
    (bZ : ∀ u ∈ R, v 1 z + v 1 u ≤ v 1 x) :
    HasCompleteEFX v := by
  have zr := Finset.card_pos.mp (show 0 < R.card by rw [gs.rCard]; decide)
  rcases mandatory_omission_market ctx.nonnegative ctx.anchor_order (ctx.favorites 2 z) R zr with
    ⟨t,ht,cross⟩ | empty | ⟨r,hr,gaps⟩
  · exact mandatory_D_strong_market_cross ctx gs gCaps below dMargin aZ ht cross
  · have strict (i : Agent) (e : ∀ t ∈ R, ¬ MandatoryT v i y z R t)
        (T : Finset Good) (hT : T ⊆ R) (tc : T.card = 2) : v i z + value v i T < v i y := by
      obtain ⟨t,ht,hEq⟩ := mandatory_omission_for_actual_pair gs.rCard tc hT
      have p : v i z + value v i (R.erase t) < v i y := lt_of_not_ge (e t ht)
      rwa [hEq] at p
    exact mandatory_D_strong_two_empty_gap_complete ctx gs gCaps below dFloor strong
      (strict 1 empty.1) (strict 2 empty.2) bZ
  · exact mandatory_D_strong_common_greatest_exit ctx gs gCaps below dMargin hr gaps

theorem mandatory_all_three_caps_from_G
    {v : Valuation} {x y z q m n : Good}
    (gCard : ({q,m,n} : Finset Good).card = 3)
    (below : ∀ (i : Agent) (H : Finset Good), H ⊆ threeTails x y z →
      (q ∉ H ∨ m ∉ H ∨ n ∉ H) → value v i H < v i z)
    (i : Agent) (tariff : ℝ) (zf : v i z ≤ tariff)
    (capG : value v i ({q,m,n} : Finset Good) ≤ tariff) :
    ∀ T : Finset Good, T ⊆ threeTails x y z → T.card = 3 → value v i T ≤ tariff := by
  intro T tL tc
  by_cases covers : ({q,m,n} : Finset Good) ⊆ T
  · have eq : ({q,m,n} : Finset Good) = T :=
      Finset.eq_of_subset_of_card_le covers (by rw [gCard,tc])
    rwa [← eq]
  obtain ⟨a,ha,hT⟩ := Finset.not_subset.mp covers
  simp only [Finset.mem_insert,Finset.mem_singleton] at ha
  apply le_trans _ zf
  apply (below i T tL ?_).le
  rcases ha with he | he | he
  · subst a; exact Or.inl hT
  · subst a; exact Or.inr (Or.inl hT)
  · subst a; exact Or.inr (Or.inr hT)

theorem mandatory_top_three_D_dominates_low
    {v : Valuation} {x y z q m n : Good}
    (qMax : ∀ a ∈ threeTails x y z, v 3 a ≤ v 3 q)
    (mMax : ∀ a ∈ (threeTails x y z).erase q, v 3 a ≤ v 3 m)
    (nMax : ∀ a ∈ ((threeTails x y z).erase q).erase m, v 3 a ≤ v 3 n) :
    ∀ a ∈ threeTails x y z \ {q,m,n}, ∀ g ∈ ({q,m,n} : Finset Good), v 3 a ≤ v 3 g := by
  intro a ha g hg
  obtain ⟨al,an⟩ := Finset.mem_sdiff.mp ha
  have aq : a ≠ q := fun he => an (Finset.mem_insert.mpr (Or.inl he))
  have am : a ≠ m := fun he => an (Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl he))))
  have aqm : a ∈ (threeTails x y z).erase q := Finset.mem_erase.mpr ⟨aq,al⟩
  simp only [Finset.mem_insert,Finset.mem_singleton] at hg
  rcases hg with e | e | e
  · subst g; exact qMax a al
  · subst g; exact mMax a aqm
  · subst g; exact nMax a (Finset.mem_erase.mpr ⟨am,aqm⟩)

set_option maxHeartbeats 2600000 in
theorem lower_cap_mandatory_D_paid_G
    {v : Valuation} {x y z q m n : Good} (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z)
    (qMax : ∀ a ∈ threeTails x y z, v 3 a ≤ v 3 q)
    (hm : m ∈ (threeTails x y z).erase q)
    (hn : n ∈ ((threeTails x y z).erase q).erase m)
    (mMax : ∀ a ∈ (threeTails x y z).erase q, v 3 a ≤ v 3 m)
    (nMax : ∀ a ∈ ((threeTails x y z).erase q).erase m, v 3 a ≤ v 3 n)
    (b3 : ∀ H : Finset Good, H ⊆ threeTails x y z → H.card = 3 → value v 1 H ≤ v 1 y)
    (noHall : ∀ a p, ¬ ShiftedHallPaid v x y z a p)
    (below : ∀ (i : Agent) (H : Finset Good), H ⊆ threeTails x y z →
      (q ∉ H ∨ m ∉ H ∨ n ∉ H) → value v i H < v i z)
    (aG : value v 0 ({q,m,n} : Finset Good) ≤ v 0 x)
    (cG : value v 2 ({q,m,n} : Finset Good) ≤ v 2 y)
    (paid : v 3 z < value v 3 ({q,m,n} : Finset Good)) :
    HasCompleteEFX v := by
  rcases lower_cap_mandatory_G_D_strict_margin_or_EFX ctx qL qMax hm hn mMax nMax b3 noHall
    (Or.inr paid) with h | margin
  · exact h
  let G := ({q,m,n} : Finset Good)
  let R := threeTails x y z \ G
  have gs : MandatoryGStocks x y z G R := mandatory_G_stocks ctx qL hm hn
  have gCaps := mandatory_G_physical_head_caps gs.gSub below
  have rp : ∀ (i : Agent) (W : Finset Good), W ⊆ R → value v i W ≤ v i z :=
    fun i W ws => (mandatory_R_whole_below_z below i W ws).le
  by_cases zv : ∃ r ∈ R, v 0 x < v 0 z + v 0 r ∨ v 1 x < v 1 z + v 1 r
  · obtain ⟨r,hr,x⟩ := zv
    exact mandatory_paid_G_charged_z ctx gs gCaps hr paid.le x
  have aZ (r : Good) (hr : r ∈ R) : v 0 z + v 0 r ≤ v 0 x := by
    by_contra! d
    exact zv ⟨r,hr,Or.inl d⟩
  have bZ (r : Good) (hr : r ∈ R) : v 1 z + v 1 r ≤ v 1 x := by
    by_contra! d
    exact zv ⟨r,hr,Or.inr d⟩
  by_cases fee : ∃ T : Finset Good, T ⊆ R ∧ T.card = 2 ∧ value v 3 G < v 3 z + value v 3 T
  · have a3 := mandatory_all_three_caps_from_G gs.gCard below 0 (v 0 x) (ctx.favorites 0 z) aG
    have c3 := mandatory_all_three_caps_from_G gs.gCard below 2 (v 2 y) (ctx.favorites 2 z) cG
    exact mandatory_D_two_pad_scalar_exit ctx gs rp aZ margin
      (mandatory_top_three_D_dominates_low qMax mMax nMax) a3 b3 c3 fee
  have strong (T : Finset Good) (tR : T ⊆ R) (tc : T.card = 2) : v 3 z + value v 3 T ≤ value v 3 G := by
    by_contra! p
    exact fee ⟨T,tR,tc,p⟩
  exact mandatory_D_strong_omission_complete ctx gs gCaps rp paid.le
    (fun r hr => (margin r hr).le) strong aZ bZ

end EFXFourThird
