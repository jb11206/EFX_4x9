import Pro22TwoClans.SoleInternalMarkets

/-!
Native B-triple markets and the exact low-margin router in the pinned
sole-internally-matched proof. UNCHECKED pending pinned replay.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

namespace SoleInternal

theorem native_anchor_floor {v : Valuation} (hn : Nonnegative v) (i : Agent)
    {S : Finset Good} {x : Good} (hx : x ∈ S) : v i x ≤ value v i S := by
  simpa [value] using value_subset_monotone hn i (Finset.singleton_subset_iff.mpr hx)

theorem high_margin_triple_market
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    {T : Finset Good} (hT : T ⊆ residual x y E) (hcT : T.card = 3)
    (hpayT : v 1 x ≤ value v 1 T)
    {r s : Good} (hr : r ∈ residual x y E) (hs : s ∈ residual x y E)
    (hrs : r ≠ s) (hrT : r ∉ T) (hsT : s ∉ T)
    (hA : ∀ a ∈ ({r,s} : Finset Good), v 0 x + v 0 a ≤ value v 0 E)
    (hB : ∀ a ∈ ({r,s} : Finset Good), v 1 x + v 1 a ≤ value v 1 T) :
    HasCompleteEFX v := by
  let N := insert x ({r,s} : Finset Good)
  have hstock := triple_anchor_stock h hT hcT hr hs hrs hrT hsT
  have hpairc : ({r,s} : Finset Good).card = 2 := by simp [Finset.card_insert_of_notMem,hrs]
  have hrx := (mem_pureGoods.mp (h.residual_pure hr)).1
  have hsx := (mem_pureGoods.mp (h.residual_pure hs)).1
  have hxpair : x ∉ ({r,s} : Finset Good) := by simp [hrx.symm,hsx.symm]
  have floorN (i : Agent) : v i x ≤ value v i N :=
    native_anchor_floor h.nonnegative i (Finset.mem_insert_self _ _)
  have h0ET : Buys v 0 E T := (residual_heads h hT hcT.le).1
  have h0EN : Buys v 0 E N :=
    anchor_two_heads_of_margin 0 x (h.favorite 0) hpairc hxpair _ hA
  have h0NE : Buys v 0 N E := buys_pair_from_native_floor h.nonnegative 0 x
    (h.favorite 0) h.paidE.2.1.le (floorN 0)
  have h1TN : Buys v 1 T N :=
    anchor_two_heads_of_margin 1 x (h.favorite 1) hpairc hxpair _ hB
  have h1NT : Buys v 1 N T := fun g hg =>
    ((residual_heads h hT hcT.le).2 1 (by decide) g hg).trans (floorN 1)
  have h1TE : Buys v 1 T E := buys_pair_from_native_floor h.nonnegative 1 x
    (h.favorite 1) h.paidE.2.1.le hpayT
  have h1NE : Buys v 1 N E := buys_pair_from_native_floor h.nonnegative 1 x
    (h.favorite 1) h.paidE.2.1.le (floorN 1)
  have hDE : HeadBound v 3 E (v 3 y) :=
    small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) E h.paidE.2.1.le
  have hDT : HeadBound v 3 T (v 3 y) := (residual_heads h hT hcT.le).2 3 (by decide)
  have hDN : HeadBound v 3 N (v 3 y) := by
    apply head_insert_pair_le 3 hpairc x hxpair _
    · have hp : ({r,s} : Finset Good) ⊆ residual x y E :=
        Finset.insert_subset_iff.mpr ⟨hr,Finset.singleton_subset_iff.mpr hs⟩
      exact (residual_pair_caps h hp hpairc.le).2 3 (by decide)
    · intro a ha
      rcases Finset.mem_insert.mp ha with he | he
      · subst a
        exact (shifted_pad_cap_Y h hT hcT hpayT hr hs hrs hrT hsT 3 (Or.inr rfl)).le
      · have he' : a = s := Finset.mem_singleton.mp he
        subst a
        exact (shifted_pad_cap_Y h hT hcT hpayT hs hr hrs.symm hsT hrT 3 (Or.inr rfl)).le
  exact raw_bank_market h.nonnegative E T N y hstock
    h0ET h0EN h0NE h1TN h1NT h1TE h1NE hDE hDT hDN

theorem cutter_pad_margin_triple_market
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    {T : Finset Good} (hT : T ⊆ residual x y E) (hcT : T.card = 3)
    (hpayT : v 1 x ≤ value v 1 T)
    {k l : Good} (hk : k ∈ residual x y E) (hl : l ∈ residual x y E)
    (hkl : k ≠ l) (hkT : k ∉ T) (hlT : l ∉ T)
    (horder : v 0 k ≤ v 0 l) (hmargin : value v 0 E ≤ v 0 x + v 0 l)
    (hB : HeadBound v 1 (insert k E) (value v 1 T)) : HasCompleteEFX v := by
  let P := insert k E
  let N : Finset Good := {x,l}
  have hstock := padded_E_stock h hT hcT hk hl hkl hkT hlT
  have hkE : k ∉ E := (Finset.mem_sdiff.mp hk).2
  have hkp : k ∈ pureGoods x y := h.residual_pure hk
  have hlx := (mem_pureGoods.mp (h.residual_pure hl)).1
  have hPc : P.card = 3 := by rw [Finset.card_insert_of_notMem hkE,h.paidE.2.1]
  have hPp : P ⊆ pureGoods x y := Finset.insert_subset_iff.mpr ⟨hkp,h.paidE.1⟩
  have hNval (i : Agent) : value v i N = v i x + v i l := by simp [N,value,hlx.symm]
  have floorN (i : Agent) : v i x ≤ value v i N :=
    native_anchor_floor h.nonnegative i (by simp [N])
  have hEP : value v 0 E ≤ value v 0 P :=
    value_subset_monotone h.nonnegative 0 (Finset.subset_insert _ _)
  have floorP : v 0 x ≤ value v 0 P := h.paidE.2.2.trans hEP
  have hEN : value v 0 E ≤ value v 0 N := by simpa only [hNval] using hmargin
  have h0NP : Buys v 0 N P := by
    apply head_insert_pair_le 0 h.paidE.2.1 k hkE _ hEN
    intro a ha
    rw [hNval]
    have hf := h.favorite 0 a
    change v 0 a ≤ v 0 x at hf
    linarith
  have h0NT : Buys v 0 N T := fun g hg => ((residual_heads h hT hcT.le).1 g hg).trans hEN
  have h0PT : Buys v 0 P T := fun g hg => ((residual_heads h hT hcT.le).1 g hg).trans hEP
  have h0PN : Buys v 0 P N := buys_pair_from_native_floor h.nonnegative 0 x
    (h.favorite 0) Finset.card_le_two floorP
  have h1TP : Buys v 1 T P := hB
  have h1TN : Buys v 1 T N := buys_pair_from_native_floor h.nonnegative 1 x
    (h.favorite 1) Finset.card_le_two hpayT
  have h1NT : Buys v 1 N T := fun g hg =>
    ((residual_heads h hT hcT.le).2 1 (by decide) g hg).trans (floorN 1)
  have hDP : HeadBound v 3 P (v 3 y) := no_three_head_debt_Y h hPp hPc
    (hT.trans h.residual_pure) hcT Finset.card_le_two (floorN 0) hpayT hstock 3 (Or.inr rfl)
  have hDT : HeadBound v 3 T (v 3 y) := (residual_heads h hT hcT.le).2 3 (by decide)
  have hDN : HeadBound v 3 N (v 3 y) := small_bundle_head_le_favorite v h.nonnegative
    3 y (h.favorite 3) N Finset.card_le_two
  apply three_packet_market h.nonnegative P T N y hstock
  · exact Or.inr ⟨h0NT,h0NP,h1TN,h1TP⟩
  · by_cases h1NP : Buys v 1 N P
    · exact Or.inl ⟨h0PN,h0PT,h1NP,h1NT⟩
    · have hgain := failed_head_strict_whole h.nonnegative h1NP
      have hPfloor : v 1 x ≤ value v 1 P := (floorN 1).trans hgain.le
      have h1PT : Buys v 1 P T := fun g hg =>
        ((residual_heads h hT hcT.le).2 1 (by decide) g hg).trans hPfloor
      have h1PN : Buys v 1 P N := buys_pair_from_native_floor h.nonnegative 1 x
        (h.favorite 1) Finset.card_le_two hPfloor
      exact Or.inr ⟨h0NP,h0NT,h1PN,h1PT⟩
  · exact Or.inl ⟨h0PT,h0PN,h1TP,h1TN⟩
  · exact hDP
  · exact hDT
  · exact hDN

theorem low_cutter_margin_high_triple_market
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    {T : Finset Good} (hT : T ⊆ residual x y E) (hcT : T.card = 3)
    (hpayT : v 1 x ≤ value v 1 T)
    {k l : Good} (hk : k ∈ residual x y E) (hl : l ∈ residual x y E)
    (hkl : k ≠ l) (hkT : k ∉ T) (hlT : l ∉ T)
    (horder : v 0 k ≤ v 0 l) (hmargin : value v 0 E ≤ v 0 x + v 0 l)
    (hB : v 1 x + v 1 k ≤ value v 1 T) : HasCompleteEFX v := by
  have hkE : k ∉ E := (Finset.mem_sdiff.mp hk).2
  apply cutter_pad_margin_triple_market h hT hcT hpayT hk hl hkl hkT hlT horder hmargin
  apply head_insert_pair_le 1 h.paidE.2.1 k hkE _
    ((raw_E_cap_other h 1 (by decide)).le.trans hpayT)
  intro a ha
  have hf := h.favorite 1 a
  change v 1 a ≤ v 1 x at hf
  linarith

/-- The complete high-native-B-triple market, independent of the shape
of any scalar cut and without a triple-cap hypothesis at row B. -/
theorem high_native_triple_complete
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    {T : Finset Good} (hT : T ⊆ residual x y E) (hcT : T.card = 3)
    (hpayT : v 1 x ≤ value v 1 T)
    {r s : Good} (hr : r ∈ residual x y E) (hs : s ∈ residual x y E)
    (hrs : r ≠ s) (hrT : r ∉ T) (hsT : s ∉ T)
    (hB : ∀ a ∈ ({r,s} : Finset Good), v 1 x + v 1 a ≤ value v 1 T) :
    HasCompleteEFX v := by
  by_cases hA : ∀ a ∈ ({r,s} : Finset Good), v 0 x + v 0 a ≤ value v 0 E
  · exact high_margin_triple_market h hT hcT hpayT hr hs hrs hrT hsT hA hB
  · by_cases hrsA : v 0 r ≤ v 0 s
    · have hm : value v 0 E ≤ v 0 x + v 0 s := by
        by_contra! hbad
        apply hA
        intro a ha
        rcases Finset.mem_insert.mp ha with he | he
        · subst a
          linarith
        · have he' : a = s := Finset.mem_singleton.mp he
          subst a
          exact hbad.le
      exact low_cutter_margin_high_triple_market h hT hcT hpayT hr hs hrs hrT hsT
        hrsA hm (hB r (by simp))
    · have hsrA : v 0 s ≤ v 0 r := (lt_of_not_ge hrsA).le
      have hm : value v 0 E ≤ v 0 x + v 0 r := by
        by_contra! hbad
        apply hA
        intro a ha
        rcases Finset.mem_insert.mp ha with he | he
        · subst a
          exact hbad.le
        · have he' : a = s := Finset.mem_singleton.mp he
          subst a
          linarith
      exact low_cutter_margin_high_triple_market h hT hcT hpayT hs hr hrs.symm hsT hrT
        hsrA hm (hB s (by simp))

structure NativeTriple (v : Valuation) (x y : Good) (E T : Finset Good)
    (r s : Good) : Prop where
  top : PairCaps.TopSet v 1 (residual x y E) 3 T
  first : r ∈ residual x y E \ T
  second : s ∈ residual x y E \ T
  distinct : r ≠ s
  order : v 1 r ≤ v 1 s
  paid : v 1 x ≤ value v 1 T

theorem choose_native_triple
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    (hex : ∃ U : Finset Good, U ⊆ residual x y E ∧ U.card = 3 ∧
      v 1 x ≤ value v 1 U) : ∃ T r s, NativeTriple v x y E T r s := by
  obtain ⟨U,hU,hUc,hUp⟩ := hex
  obtain ⟨T,hT⟩ := PairCaps.exists_top_set h.nonnegative 1 (residual x y E) 3
    (by rw [h.residual_card]; decide)
  have hPaid : v 1 x ≤ value v 1 T := hUp.trans (hT.maximum U hU hUc.le)
  have hrem : (residual x y E \ T).card = 2 := by
    rw [Finset.card_sdiff_of_subset hT.subset,h.residual_card,hT.card]
  obtain ⟨r,s,hrs,heq⟩ := Finset.card_eq_two.mp hrem
  have hr : r ∈ residual x y E \ T := by rw [heq]; simp
  have hs : s ∈ residual x y E \ T := by rw [heq]; simp
  by_cases horder : v 1 r ≤ v 1 s
  · exact ⟨T,r,s,hT,hr,hs,hrs,horder,hPaid⟩
  · exact ⟨T,s,r,hT,hs,hr,hrs.symm,(lt_of_not_ge horder).le,hPaid⟩

/-- In the exact B-top-three router, even a leftover F core is no dearer
at B than an original exterior inside the top triple.  Thus every E+pad
head is natively capped at B. -/
theorem NativeTriple.remaining_E_heads
    {v : Valuation} {x y : Good} {E F T : Finset Good} {r s : Good}
    (h : Context v x y E F) (d : NativeTriple v x y E T r s)
    {t : Good} (ht : t ∈ residual x y E \ T) : HeadBound v 1 (insert t E) (v 1 x) := by
  have hnot : ¬ T ⊆ F := by
    intro hTF
    have hh := Finset.card_le_card hTF
    rw [d.top.card,h.paidF.2.1] at hh
    omega
  obtain ⟨u,hu,huF⟩ : ∃ u ∈ T, u ∉ F := by
    by_contra! hh
    exact hnot hh
  have huO : u ∈ outside x y E F := Finset.mem_sdiff.mpr ⟨d.top.subset hu,huF⟩
  have htE : t ∉ E := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp ht).1).2
  have htu : v 1 t ≤ v 1 u := d.top.exchange hu
    (Finset.mem_sdiff.mp ht).1 (Finset.mem_sdiff.mp ht).2
  apply head_insert_pair_le 1 h.paidE.2.1 t htE _ (raw_E_cap_other h 1 (by decide)).le
  intro a ha
  have hua : u ≠ a := by
    intro he
    exact (Finset.mem_sdiff.mp (d.top.subset hu)).2 (he.symm ▸ ha)
  have hp : ({u,a} : Finset Good) ⊆ pureGoods x y :=
    Finset.insert_subset_iff.mpr ⟨h.outside_pure huO,Finset.singleton_subset_iff.mpr (h.paidE.1 ha)⟩
  have hc : ({u,a} : Finset Good).card = 2 := by simp [Finset.card_insert_of_notMem,hua]
  have hcap := exterior_pair_cap_other h 1 (by decide) hp hc
    (Finset.mem_insert_self u {a}) huO
  simp only [value,Finset.sum_pair hua] at hcap
  linarith

theorem residual_quartet_stock
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    {T : Finset Good} (hT : T ⊆ residual x y E) (hcT : T.card = 3)
    {r s : Good} (hr : r ∈ residual x y E) (hs : s ∈ residual x y E)
    (hrs : r ≠ s) (hrT : r ∉ T) (hsT : s ∉ T) :
    Complete (![E,insert r T,{x,s},{y}] : Agent → Finset Good) := by
  have hc := triple_anchor_stock h hT hcT hr hs hrs hrT hsT
  have hrx := (mem_pureGoods.mp (h.residual_pure hr)).1
  have hstep := complete_move_middle_atom hc
    (Finset.mem_insert_of_mem (Finset.mem_insert_self r {s}))
  have hrest : (insert x ({r,s} : Finset Good)).erase r = {x,s} := by
    ext g
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    aesop
  simpa only [hrest] using hstep

theorem low_quartet_market
    {v : Valuation} {x y : Good} {E F T : Finset Good} {r s : Good}
    (h : Context v x y E F) (d : NativeTriple v x y E T r s)
    (hB : value v 1 T ≤ v 1 x + v 1 s)
    (hA : HeadBound v 0 (insert r T) (value v 0 E)) : HasCompleteEFX v := by
  let Q := insert r T
  let N : Finset Good := {x,s}
  have hr := (Finset.mem_sdiff.mp d.first).1
  have hs := (Finset.mem_sdiff.mp d.second).1
  have hrT := (Finset.mem_sdiff.mp d.first).2
  have hsT := (Finset.mem_sdiff.mp d.second).2
  have hsx := (mem_pureGoods.mp (h.residual_pure hs)).1
  have hstock := residual_quartet_stock h d.top.subset d.top.card hr hs d.distinct hrT hsT
  have floorN (i : Agent) : v i x ≤ value v i N :=
    native_anchor_floor h.nonnegative i (by simp [N])
  have hNval : value v 1 N = v 1 x + v 1 s := by simp [N,value,hsx.symm]
  have floorQ : v 1 x ≤ value v 1 Q := d.paid.trans
    (value_subset_monotone h.nonnegative 1 (Finset.subset_insert _ _))
  have h1NQ : Buys v 1 N Q := by
    have hH := insert_heads_of_low_pad 1 hrT (fun a ha => d.top.exchange ha hr hrT)
    exact fun g hg => (hH g hg).trans (by simpa only [hNval] using hB)
  have hQsub : Q ⊆ residual x y E := Finset.insert_subset_iff.mpr ⟨hr,d.top.subset⟩
  have hQc : Q.card = 4 := by rw [Finset.card_insert_of_notMem hrT,d.top.card]
  apply raw_bank_market h.nonnegative E Q N y hstock hA
    (buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0) Finset.card_le_two h.paidE.2.2)
    (buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0) h.paidE.2.1.le (floorN 0))
    (buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) Finset.card_le_two floorQ)
    h1NQ
    (buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) h.paidE.2.1.le floorQ)
    (buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) h.paidE.2.1.le (floorN 1))
    (small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) E h.paidE.2.1.le)
    (residual_four_heads_Y h 3 (Or.inr rfl) hQsub hQc.le)
    (small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) N Finset.card_le_two)

/-- A cheapest atom of an at-least-three residual pool may be selected
physically outside F, even on ties, because every F atom dominates all
original exteriors at the cutter. -/
theorem best_head_omits_exterior
    {v : Valuation} {x y : Good} {E F Q : Finset Good} (h : Context v x y E F)
    (hQ : Q ⊆ residual x y E) (hQc : 3 ≤ Q.card) :
    ∃ a, a ∈ outside x y E F ∧ BestHead v 0 Q a := by
  have hn : (Q \ F).Nonempty := by
    by_contra hempty
    have hsub : Q ⊆ F := by
      intro g hg
      by_contra hgf
      exact hempty ⟨g,Finset.mem_sdiff.mpr ⟨hg,hgf⟩⟩
    have hh := Finset.card_le_card hsub
    rw [h.paidF.2.1] at hh
    omega
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image (Q \ F) (v 0) hn
  have haQ := (Finset.mem_sdiff.mp ha).1
  have haO : a ∈ outside x y E F := Finset.mem_sdiff.mpr
    ⟨hQ haQ,(Finset.mem_sdiff.mp ha).2⟩
  refine ⟨a,haO,haQ,?_⟩
  intro g hg
  by_cases hgF : g ∈ F
  · exact exterior_below_F h haO hgF
  · exact hmin g (Finset.mem_sdiff.mpr ⟨hg,hgF⟩)

end SoleInternal

end Pro22TwoClans
