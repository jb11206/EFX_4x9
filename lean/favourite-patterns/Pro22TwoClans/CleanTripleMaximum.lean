import Pro22TwoClans.AdverseTripleReindex
import Pro22TwoClans.CleanTriples

/-!
The finite greatest-triple / greatest-complementary-pair normalization of
the pinned both-nonempty intersecting-support route. The resulting market
is the hand proof's foreign-funding, paid-pair-padding, native-margin and
thin-width scalar recut. All maxima are over actual physical subsets.
                                                
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

/-- In a surviving input, an actual pair disjoint from a funded clean
triple can be funded only at the cutter's distinct native mate. -/
theorem funded_pair_disjoint_triple_only_mate
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (hinter : ∀ E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
      ∀ F ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
        ∃ g, g ∈ E ∧ g ∈ F)
    (hcommon : ¬ CommonPaidEdge v x y) (hboth : BothClansPaid v x y)
    (hno : ¬ HasCompleteEFX v)
    {i j : Agent} {T E : Finset Good}
    (hT : T ⊆ pureGoods x y) (hTc : T.card = 3)
    (hpay : v i (twoClanAnchors x y i) ≤ value v i T)
    (hE : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j E)
    (hd : Disjoint T E) : j = clanMate i := by
  have hTE : T ⊆ pureGoods x y \ E := by
    intro g hg
    exact Finset.mem_sdiff.mpr ⟨hT hg,fun he => Finset.disjoint_left.mp hd hg he⟩
  have hij : i ≠ j := by
    intro he
    subst j
    exact hno (paid_row_clean_triple_complete hn hxy hp hinter hcommon hboth
      hpay hE hTE hTc)
  have hnative : twoClanAnchors x y i = twoClanAnchors x y j := by
    by_contra hdiff
    exact hno (opposite_paid_clean_triple_complete hn hxy hp hinter hpay hE hdiff hTE hTc)
  exact same_clan_mate hxy hij hnative

/-- Derive every head invoice of the adverse-triple market from two finite
maxima. There is no conditional repair or pre-sorted physical pair. -/
theorem adverse_clean_triple_of_maxima
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ j, Favorite v j (twoClanAnchors x y j))
    (hinter : ∀ E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
      ∀ F ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
        ∃ g, g ∈ E ∧ g ∈ F)
    (hcommon : ¬ CommonPaidEdge v x y) (hboth : BothClansPaid v x y)
    (hno : ¬ HasCompleteEFX v)
    (i : Agent) (T E : Finset Good)
    (hT : T ⊆ pureGoods x y) (hTc : T.card = 3)
    (hpay : v i (twoClanAnchors x y i) ≤ value v i T)
    (hEs : E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y))
    (hd : Disjoint T E)
    (hTmax : ∀ U : Finset Good, U ⊆ pureGoods x y → U.card = 3 →
      (∃ F ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), Disjoint U F) →
      value v i U ≤ value v i T)
    (hEmax : ∀ F ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
      Disjoint T F → value v (clanMate i) F ≤ value v (clanMate i) E) :
    HasCompleteEFX v := by
  classical
  obtain ⟨j,hEj⟩ := mem_paidSupport.mp hEs
  have hTE : T ⊆ pureGoods x y \ E := by
    intro g hg
    exact Finset.mem_sdiff.mpr ⟨hT hg,fun he => Finset.disjoint_left.mp hd hg he⟩
  obtain ⟨hEmate,hEi,hother⟩ := clean_paid_triple_residual_data hn hxy hp hinter
    hcommon hboth hno hpay hEs hTE hTc
  have hpaircaps := complement_pair_caps_of_intersecting hn hxy hinter hEs
  let R := pureGoods x y \ (T ∪ E)
  have hTEsub : T ∪ E ⊆ pureGoods x y := Finset.union_subset hT hEj.1
  have hRc : R.card = 2 := by
    rw [Finset.card_sdiff_of_subset hTEsub,pureGoods_card hxy,
      Finset.card_union_of_disjoint hd,hTc,hEj.2.1]
  obtain ⟨u,w,huw,hR⟩ := Finset.card_eq_two.mp hRc
  have hRsub : ({u,w} : Finset Good) ⊆ pureGoods x y \ (T ∪ E) := by
    rw [← hR]
  have hpure (s : Good) (hs : s ∈ ({u,w} : Finset Good)) : s ∈ pureGoods x y :=
    (Finset.mem_sdiff.mp (hRsub hs)).1
  have hfreeT (s : Good) (hs : s ∈ ({u,w} : Finset Good)) : s ∉ T :=
    fun ht => (Finset.mem_sdiff.mp (hRsub hs)).2 (Finset.mem_union_left _ ht)
  have hfreeE (s : Good) (hs : s ∈ ({u,w} : Finset Good)) : s ∉ E :=
    fun he => (Finset.mem_sdiff.mp (hRsub hs)).2 (Finset.mem_union_right _ he)
  have hwideSub (s : Good) (hs : s ∈ ({u,w} : Finset Good)) :
      insert s T ⊆ pureGoods x y \ E := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact Finset.mem_sdiff.mpr ⟨hpure g hs,hfreeE g hs⟩
    · exact hTE hg
  have hwideCard (s : Good) (hs : s ∈ ({u,w} : Finset Good)) :
      (insert s T).card = 4 := by
    rw [Finset.card_insert_of_notMem (hfreeT s hs),hTc]
  have hstock : ScalarStock (pureGoods x y) T (insert u (insert w E)) := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro g hgT hg
      rcases Finset.mem_insert.mp hg with he | hg
      · exact hfreeT g (by simp [he]) hgT
      rcases Finset.mem_insert.mp hg with he | hg
      · exact hfreeT g (by simp [he]) hgT
      exact Finset.disjoint_left.mp hd hgT hg
    · ext g
      constructor
      · intro hg
        rcases Finset.mem_union.mp hg with hg | hg
        · exact hT hg
        rcases Finset.mem_insert.mp hg with he | hg
        · exact hpure g (by simp [he])
        rcases Finset.mem_insert.mp hg with he | hg
        · exact hpure g (by simp [he])
        · exact hEj.1 hg
      · intro hg
        by_cases ht : g ∈ T
        · exact Finset.mem_union_left _ ht
        by_cases he : g ∈ E
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he))
        have hgR : g ∈ R := Finset.mem_sdiff.mpr
          ⟨hg,fun hh => (Finset.mem_union.mp hh).elim ht he⟩
        rw [hR,Finset.mem_insert,Finset.mem_singleton] at hgR
        rcases hgR with rfl | rfl <;> simp
  have hbudget (k : Agent) (F : Finset Good)
      (hFL : F ⊆ pureGoods x y) (hFc : F.card = 2) (hTF : Disjoint T F) :
      value v k F ≤
        if k = clanMate i then value v k E else v k (twoClanAnchors x y k) := by
    by_cases hkm : k = clanMate i
    · simp only [hkm,if_pos]
      by_cases hpaid : v (clanMate i) (twoClanAnchors x y (clanMate i)) ≤
          value v (clanMate i) F
      · exact hEmax F (mem_paidSupport.mpr ⟨clanMate i,hFL,hFc,hpaid⟩) hTF
      · exact (lt_of_not_ge hpaid).le.trans hEmate.2.2
    · rw [if_neg hkm]
      by_contra! hbad
      exact hkm (funded_pair_disjoint_triple_only_mate hn hxy hp hinter
        hcommon hboth hno hT hTc hpay ⟨hFL,hFc,hbad.le⟩ hTF)
  apply adverse_triple_market_at hn hxy hp i T E u w hTc hEj.2.1 huw
    (hfreeE u (by simp)) (hfreeE w (by simp)) hstock hpay hEmate.2.2
  · intro k
    exact hpaircaps.head k T hTE (by omega)
  · intro k hki s hs g hg
    exact hother k hki ((insert s T).erase g)
      ((Finset.erase_subset _ _).trans (hwideSub s hs))
      (by rw [Finset.card_erase_of_mem hg,hwideCard s hs])
  · intro s hs g hg
    have hhead : (insert s T).erase g ⊆ pureGoods x y \ E :=
      (Finset.erase_subset _ _).trans (hwideSub s hs)
    apply hTmax ((insert s T).erase g)
      (fun _ ht => (Finset.mem_sdiff.mp (hhead ht)).1)
      (by rw [Finset.card_erase_of_mem hg,hwideCard s hs])
    refine ⟨E,hEs,?_⟩
    exact Finset.disjoint_left.mpr
      (fun a ha he => (Finset.mem_sdiff.mp (hhead ha)).2 he)
  · intro s hs k
    apply head_insert_pair_le k hEj.2.1 s (hfreeE s hs) _
      (hbudget k E hEj.1 hEj.2.1 hd)
    intro t ht
    have hst : s ≠ t := fun he => hfreeE s hs (he.symm ▸ ht)
    have hFsub : ({s,t} : Finset Good) ⊆ pureGoods x y := by
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hpure _ hs
      · have hat : a = t := Finset.mem_singleton.mp ha
        exact hEj.1 (hat.symm ▸ ht)
    have hTF : Disjoint T ({s,t} : Finset Good) := by
      apply Finset.disjoint_left.mpr
      intro a haT ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hfreeT _ hs haT
      · have hat : a = t := Finset.mem_singleton.mp ha
        exact Finset.disjoint_left.mp hd haT (hat.symm ▸ ht)
    have hh := hbudget k {s,t} hFsub (by simp [hst]) hTF
    simpa only [value,Finset.sum_pair hst] using hh
  · intro k
    apply hpaircaps k {u,w}
    · intro s hs
      exact Finset.mem_sdiff.mpr ⟨hpure s hs,hfreeE s hs⟩
    · simp [huw]

/-- Every funded three-good clean complement completes in the
both-nonempty globally intersecting sector. The choices of greatest triple
and greatest disjoint pair discharge all adverse-market invoices. -/
theorem both_nonempty_clean_paid_triple_complete
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ j, Favorite v j (twoClanAnchors x y j))
    (hinter : ∀ E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
      ∀ F ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
        ∃ g, g ∈ E ∧ g ∈ F)
    (hcommon : ¬ CommonPaidEdge v x y) (hboth : BothClansPaid v x y)
    {i : Agent} {T₀ E₀ : Finset Good}
    (hE₀ : E₀ ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y))
    (hT₀ : T₀ ⊆ pureGoods x y \ E₀) (hc₀ : T₀.card = 3)
    (hp₀ : v i (twoClanAnchors x y i) ≤ value v i T₀) :
    HasCompleteEFX v := by
  classical
  by_contra hno
  let C : Finset (Finset Good) := Finset.univ.filter (fun U =>
    U ⊆ pureGoods x y ∧ U.card = 3 ∧
      ∃ F ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), Disjoint U F)
  have hmem₀ : T₀ ∈ C := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,fun _ hg => (Finset.mem_sdiff.mp (hT₀ hg)).1,hc₀,
      E₀,hE₀,?_⟩
    exact Finset.disjoint_left.mpr (fun g hg he => (Finset.mem_sdiff.mp (hT₀ hg)).2 he)
  obtain ⟨T,hTC,hTmax⟩ := Finset.exists_max_image C (value v i) ⟨T₀,hmem₀⟩
  obtain ⟨hT,hTc,F,hF,hTF⟩ := (Finset.mem_filter.mp hTC).2
  have hpay : v i (twoClanAnchors x y i) ≤ value v i T := hp₀.trans (hTmax T₀ hmem₀)
  let D := (paidSupport v (twoClanAnchors x y) (pureGoods x y)).filter
    (fun E => Disjoint T E)
  have hFD : F ∈ D := Finset.mem_filter.mpr ⟨hF,hTF⟩
  obtain ⟨E,hED,hEmax⟩ := Finset.exists_max_image D (value v (clanMate i)) ⟨F,hFD⟩
  obtain ⟨hEs,hd⟩ := Finset.mem_filter.mp hED
  apply hno (adverse_clean_triple_of_maxima hn hxy hp hinter hcommon hboth hno
    i T E hT hTc hpay hEs hd ?_ ?_)
  · intro U hUL hUc hcomp
    exact hTmax U (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hUL,hUc,hcomp⟩)
  · intro G hG hTG
    exact hEmax G (Finset.mem_filter.mpr ⟨hG,hTG⟩)

/-- Failure of completion forces all clean-three caps, not merely caps
for a particular star center or a chosen physical triangle. -/
theorem both_nonempty_support_three_caps
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ j, Favorite v j (twoClanAnchors x y j))
    (hinter : ∀ E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
      ∀ F ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
        ∃ g, g ∈ E ∧ g ∈ F)
    (hcommon : ¬ CommonPaidEdge v x y) (hboth : BothClansPaid v x y)
    (hno : ¬ HasCompleteEFX v) : SupportThreeCaps v x y := by
  intro E hE i T hT hc
  by_cases hsmall : T.card ≤ 2
  · exact complement_pair_caps_of_intersecting hn hxy hinter hE i T hT hsmall
  · by_contra! hbad
    exact hno (both_nonempty_clean_paid_triple_complete hn hxy hp hinter hcommon hboth
      hE hT (by omega) hbad.le)

/-- Complete both-nonempty intersecting support, apart from exactly the
dominant two-mark scalar construction already named in the global router.
This includes all clean three/four/five recuts and their actual owners. -/
theorem both_nonempty_intersecting_complete_or_dominant
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ j, Favorite v j (twoClanAnchors x y j))
    (hinter : ∀ E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
      ∀ F ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
        ∃ g, g ∈ E ∧ g ∈ F)
    (hcommon : ¬ CommonPaidEdge v x y) (hboth : BothClansPaid v x y) :
    HasCompleteEFX v ∨
      ∃ a b : Good, a ∈ pureGoods x y ∧ b ∈ pureGoods x y ∧ a ≠ b ∧
        ∀ i, value v i ((Finset.univ : Finset Good) \ {x,y,a,b}) <
          max (v i a) (v i b) := by
  classical
  by_cases hcomplete : HasCompleteEFX v
  · exact Or.inl hcomplete
  have hthree := both_nonempty_support_three_caps hn hxy hp hinter hcommon hboth hcomplete
  have hsupply := both_clans_paid_opposite_supply hxy hboth
  have hfour := clean_four_caps_of_clean_three hn hxy hp hinter hcommon hsupply hthree hcomplete
  obtain ⟨j,E,_,hE⟩ := hsupply 0
  exact paid_pair_clean_five_complete_or_dominant hn hxy hp E ⟨j,hE⟩
    (hfour E (mem_paidSupport.mpr ⟨j,hE⟩))

end Pro22TwoClans

