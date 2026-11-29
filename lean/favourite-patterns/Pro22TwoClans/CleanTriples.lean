import Pro22TwoClans.CleanNormalization

/-! Actual clean-triple exits and residual caps. These are the physical
minimum-size-three normalizations from the pinned intersecting-support route.
                                      -/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem complement_pair_caps_of_intersecting
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hinter : ∀ E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
      ∀ F ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
        ∃ g, g ∈ E ∧ g ∈ F)
    {E : Finset Good} (hE : E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y)) :
    PureCap v (twoClanAnchors x y) (pureGoods x y \ E) 2 := by
  obtain ⟨j,hj⟩ := mem_paidSupport.mp hE
  have hM : (pureGoods x y \ E).card = 5 := by
    rw [Finset.card_sdiff_of_subset hj.1,pureGoods_card hxy,hj.2.1]
  apply PureCap.of_exact_card hn (by omega)
  intro i T hT hc
  by_contra! hbad
  have hTL : T ⊆ pureGoods x y := fun _ hg => (Finset.mem_sdiff.mp (hT hg)).1
  have hTs : T ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y) :=
    mem_paidSupport.mpr ⟨i,hTL,hc,hbad.le⟩
  obtain ⟨g,hgT,hgE⟩ := hinter T hTs E hE
  exact (Finset.mem_sdiff.mp (hT hgT)).2 hgE

theorem opposite_paid_clean_triple_complete
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (hinter : ∀ E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
      ∀ F ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
        ∃ g, g ∈ E ∧ g ∈ F)
    {i j : Agent} {T E : Finset Good}
    (hi : v i (twoClanAnchors x y i) ≤ value v i T)
    (hj : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j E)
    (hij : twoClanAnchors x y i ≠ twoClanAnchors x y j)
    (hT : T ⊆ pureGoods x y \ E) (hTc : T.card = 3) :
    HasCompleteEFX v := by
  have hEs : E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y) :=
    mem_paidSupport.mpr ⟨j,hj⟩
  have hcaps := complement_pair_caps_of_intersecting hn hxy hinter hEs
  have hTL : T ⊆ pureGoods x y := fun _ hg => (Finset.mem_sdiff.mp (hT hg)).1
  have hd : Disjoint T E := by
    apply Finset.disjoint_left.mpr
    intro g hg hgE
    exact (Finset.mem_sdiff.mp (hT hg)).2 hgE
  have hPure : T ∪ E ⊆ pureGoods x y := Finset.union_subset hTL hj.1
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := opposite_clan_roles hij
  apply complete_two_funded_banks hn hp hab hac had hbc hbd hcd T E
    (by rw [hTc,hj.2.1]) hd hi hj.2.2
    (native_not_in_pure (clanMate i) hPure)
    (native_not_in_pure (clanMate j) hPure)
    (by simpa only [clanMate_native] using hij)
  · intro k
    exact hcaps.head k T hT (by omega)
  · intro k
    exact small_bundle_head_le_favorite v hn k _ (hp k) E hj.2.1.le

/-- Replace at most one physical endpoint to move a bank from the
complement of a dearer pair to that of a cheaper intersecting pair.
Cardinality is unchanged and its whole receipt weakly increases. -/
theorem replace_clean_bank
    (v : Valuation) (i : Agent) (L E F T : Finset Good)
    (hEL : E ⊆ L) (hFL : F ⊆ L)
    (hEc : E.card = 2) (hFc : F.card = 2) (hne : E ≠ F)
    (hmeet : ∃ g, g ∈ E ∧ g ∈ F)
    (hprice : value v i F < value v i E) (hT : T ⊆ L \ E) :
    ∃ Q : Finset Good, Q ⊆ L \ F ∧ Q.card = T.card ∧ value v i T ≤ value v i Q := by
  obtain ⟨c,d,z,hcd,hcz,hdz,hEE,hFF⟩ :=
    intersecting_pair_atoms hEc hFc hne hmeet
  have hdprice : v i z < v i d := by
    rw [hEE,hFF] at hprice
    simp only [value,Finset.sum_pair hcd,Finset.sum_pair hcz] at hprice
    linarith
  have hcE : c ∈ E := by simp [hEE]
  have hdE : d ∈ E := by simp [hEE]
  have hcT : c ∉ T := fun hm => (Finset.mem_sdiff.mp (hT hm)).2 hcE
  have hdT : d ∉ T := fun hm => (Finset.mem_sdiff.mp (hT hm)).2 hdE
  by_cases hzT : z ∈ T
  · let Q := insert d (T.erase z)
    have hQ : Q ⊆ L \ F := by
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · refine Finset.mem_sdiff.mpr ⟨hEL hdE,?_⟩
        simp [hFF,hcd.symm,hdz]
      · have hgT := Finset.mem_of_mem_erase hg
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hT hgT)).1,?_⟩
        intro hgF
        rw [hFF,Finset.mem_insert,Finset.mem_singleton] at hgF
        rcases hgF with heq | heq
        · exact hcT (heq ▸ hgT)
        · exact (Finset.mem_erase.mp hg).1 heq
    refine ⟨Q,hQ,?_,?_⟩
    · rw [Finset.card_insert_of_notMem
        (fun hh => hdT (Finset.mem_of_mem_erase hh)),Finset.card_erase_of_mem hzT]
      have hpos := Finset.card_pos.mpr ⟨z,hzT⟩
      omega
    · have ht := value_erase v i z T hzT
      rw [value_insert v i d (T.erase z)
        (fun hh => hdT (Finset.mem_of_mem_erase hh))]
      linarith
  · refine ⟨T,?_,rfl,le_rfl⟩
    intro g hg
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hT hg)).1,?_⟩
    intro hgF
    rw [hFF,Finset.mem_insert,Finset.mem_singleton] at hgF
    rcases hgF with heq | heq
    · exact hcT (heq ▸ hg)
    · exact hzT (heq ▸ hg)

/-- A row that pays the clean triple's complementary edge can rotate
the triple to an actual opposite-clan paid edge. -/
theorem paid_row_clean_triple_complete
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (hinter : ∀ E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
      ∀ F ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
        ∃ g, g ∈ E ∧ g ∈ F)
    (hcommon : ¬ CommonPaidEdge v x y) (hboth : BothClansPaid v x y)
    {i : Agent} {T E : Finset Good}
    (hi : v i (twoClanAnchors x y i) ≤ value v i T)
    (hE : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i E)
    (hT : T ⊆ pureGoods x y \ E) (hTc : T.card = 3) :
    HasCompleteEFX v := by
  classical
  obtain ⟨j,F,hij,hF⟩ := both_clans_paid_opposite_supply hxy hboth i
  have hEs := mem_paidSupport.mpr (show ∃ k,
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) k E from ⟨i,hE⟩)
  have hFs := mem_paidSupport.mpr (show ∃ k,
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) k F from ⟨j,hF⟩)
  have hFnative : value v i F < v i (twoClanAnchors x y i) := by
    by_contra! hpaid
    exact hcommon (common_edge_of_opposite_funders hij ⟨hF.1,hF.2.1,hpaid⟩ hF)
  have hEF : E ≠ F := by
    intro heq
    exact hcommon (common_edge_of_opposite_funders hij (by simpa [heq] using hE) hF)
  obtain ⟨Q,hQ,hQc,hQprice⟩ := replace_clean_bank v i (pureGoods x y) E F T
    hE.1 hF.1 hE.2.1 hF.2.1 hEF (hinter E hEs F hFs)
    (hFnative.trans_le hE.2.2) hT
  exact opposite_paid_clean_triple_complete hn hxy hp hinter (hi.trans hQprice)
    hF hij hQ (hQc.trans hTc)

/-- Every remaining clean paid triple has a distinct same-clan pair
owner. Its cutter does not pay that pair, and every other row caps all
three-sets in that same clean pool. -/
theorem clean_paid_triple_residual_data
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (hinter : ∀ E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
      ∀ F ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
        ∃ g, g ∈ E ∧ g ∈ F)
    (hcommon : ¬ CommonPaidEdge v x y) (hboth : BothClansPaid v x y)
    (hno : ¬ HasCompleteEFX v)
    {i : Agent} {T E : Finset Good}
    (hi : v i (twoClanAnchors x y i) ≤ value v i T)
    (hEs : E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y))
    (hT : T ⊆ pureGoods x y \ E) (hTc : T.card = 3) :
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) (clanMate i) E ∧
      value v i E < v i (twoClanAnchors x y i) ∧
      ∀ k : Agent, k ≠ i → ∀ U : Finset Good,
        U ⊆ pureGoods x y \ E → U.card ≤ 3 →
          value v k U ≤ v k (twoClanAnchors x y k) := by
  classical
  obtain ⟨j,hj⟩ := mem_paidSupport.mp hEs
  have hiE : value v i E < v i (twoClanAnchors x y i) := by
    by_contra! hpaid
    exact hno (paid_row_clean_triple_complete hn hxy hp hinter hcommon hboth
      hi ⟨hj.1,hj.2.1,hpaid⟩ hT hTc)
  have hij : i ≠ j := by
    intro heq
    subst j
    exact (not_lt_of_ge hj.2.2) hiE
  have hs : twoClanAnchors x y i = twoClanAnchors x y j := by
    by_contra hdiff
    exact hno (opposite_paid_clean_triple_complete hn hxy hp hinter hi hj hdiff hT hTc)
  have hjmate : j = clanMate i := same_clan_mate hxy hij hs
  refine ⟨hjmate ▸ hj,hiE,?_⟩
  intro k hki U hU hUc
  by_cases hsmall : U.card ≤ 2
  · exact complement_pair_caps_of_intersecting hn hxy hinter hEs k U hU hsmall
  by_contra! hpaid
  have hUc3 : U.card = 3 := by omega
  by_cases hkj : k = j
  · subst k
    exact hno (paid_row_clean_triple_complete hn hxy hp hinter hcommon hboth
      hpaid.le hj hU hUc3)
  have hnative : twoClanAnchors x y k ≠ twoClanAnchors x y j := by
    intro heq
    have hkM : k = clanMate j := same_clan_mate hxy (Ne.symm hkj) heq.symm
    have hiM : i = clanMate j := same_clan_mate hxy hij.symm hs.symm
    exact hki (hkM.trans hiM.symm)
  exact hno (opposite_paid_clean_triple_complete hn hxy hp hinter hpaid.le hj hnative hU hUc3)

end Pro22TwoClans

