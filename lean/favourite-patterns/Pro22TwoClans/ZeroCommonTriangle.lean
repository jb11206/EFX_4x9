import Pro22TwoClans.CleanTriples
import Pro22TwoClans.WrongClanReindex

/-!
The entire minimum-size-three clean-pool normalization when the physical
paid support is contained in three marks and both clans are nonempty.
Combining with CleanNormalization closes the zero-common full triangle.
                                     
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

/-- A clean paid triple inside a physical three-mark paid hull completes.
All the wrong-clan market's invoices are derived from actual support
geometry; no scalar-recut or price-gate callback remains. -/
theorem three_mark_hull_paid_triple_complete
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (hinter : ∀ E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
      ∀ F ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
        ∃ g, g ∈ E ∧ g ∈ F)
    (hcommon : ¬ CommonPaidEdge v x y) (hboth : BothClansPaid v x y)
    (K : Finset Good) (hK : K ⊆ pureGoods x y) (hKc : K.card = 3)
    (hHull : ∀ E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), E ⊆ K)
    (i : Agent) (T E : Finset Good)
    (hEs : E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y))
    (hT : T ⊆ pureGoods x y \ E) (hTc : T.card = 3)
    (hpay : v i (twoClanAnchors x y i) ≤ value v i T) :
    HasCompleteEFX v := by
  classical
  by_contra hno
  obtain ⟨hMate,hOwn,hOther⟩ :=
    clean_paid_triple_residual_data hn hxy hp hinter hcommon hboth hno hpay hEs hT hTc
  have hEK : E ⊆ K := hHull E hEs
  let O := pureGoods x y \ K
  have hOc : O.card = 4 := by
    rw [Finset.card_sdiff_of_subset hK,pureGoods_card hxy,hKc]
  have hKrest : (K \ E).card = 1 := by
    rw [Finset.card_sdiff_of_subset hEK,hKc,hMate.2.1]
  obtain ⟨m,hm⟩ := Finset.card_eq_one.mp hKrest
  have hmKE : m ∈ K \ E := by rw [hm]; simp
  have hmK := (Finset.mem_sdiff.mp hmKE).1
  have hmE := (Finset.mem_sdiff.mp hmKE).2
  have hmO : m ∉ O := fun hh => (Finset.mem_sdiff.mp hh).2 hmK
  have hM : pureGoods x y \ E = insert m O := by
    ext g
    constructor
    · intro hg
      have hgL := (Finset.mem_sdiff.mp hg).1
      have hgE := (Finset.mem_sdiff.mp hg).2
      by_cases hgK : g ∈ K
      · have hgKE : g ∈ K \ E := Finset.mem_sdiff.mpr ⟨hgK,hgE⟩
        have heq : g = m := by simpa [hm] using hgKE
        exact Finset.mem_insert.mpr (Or.inl heq)
      · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hgL,hgK⟩)
    · intro hg
      rcases Finset.mem_insert.mp hg with rfl | hgO
      · exact Finset.mem_sdiff.mpr ⟨hK hmK,hmE⟩
      · exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hgO).1,
          fun hh => (Finset.mem_sdiff.mp hgO).2 (hEK hh)⟩
  have hs : ScalarStock (pureGoods x y) (insert m O) E := by
    rw [← hM]
    constructor
    · apply Finset.disjoint_left.mpr
      intro g hg hgE
      exact (Finset.mem_sdiff.mp hg).2 hgE
    · ext g
      constructor
      · intro hg
        rcases Finset.mem_union.mp hg with hg | hg
        · exact (Finset.mem_sdiff.mp hg).1
        · exact hMate.1 hg
      · intro hg
        by_cases hgE : g ∈ E
        · exact Finset.mem_union_right _ hgE
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hg,hgE⟩)
  have outside_subset (U F : Finset Good) (hU : U ⊆ O)
      (hF : F ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y)) :
      U ⊆ pureGoods x y \ F := by
    intro g hg
    have hgO := hU hg
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hgO).1,
      fun hh => (Finset.mem_sdiff.mp hgO).2 (hHull F hF hh)⟩
  have outside_exit (j : Agent) (U : Finset Good) (hU : U ⊆ O)
      (hUc : U.card = 3) (hUprice : v j (twoClanAnchors x y j) ≤ value v j U) :
      HasCompleteEFX v := by
    obtain ⟨k,F,hjk,hF⟩ := both_clans_paid_opposite_supply hxy hboth j
    have hFs : F ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y) :=
      mem_paidSupport.mpr ⟨k,hF⟩
    exact opposite_paid_clean_triple_complete hn hxy hp hinter hUprice hF hjk
      (outside_subset U F hU hFs) hUc
  have hO3 (j : Agent) (U : Finset Good) (hU : U ⊆ O) (hUc : U.card ≤ 3) :
      value v j U ≤ v j (twoClanAnchors x y j) := by
    by_cases hsmall : U.card ≤ 2
    · exact complement_pair_caps_of_intersecting hn hxy hinter hEs j U
        (outside_subset U E hU hEs) hsmall
    · by_contra! hbad
      exact hno (outside_exit j U hU (by omega) hbad.le)
  have hmT : m ∈ T := by
    by_contra hmnot
    have hTO : T ⊆ O := by
      intro g hg
      have hh : g ∈ insert m O := by rw [← hM]; exact hT hg
      rcases Finset.mem_insert.mp hh with heq | hgO
      · exact False.elim (hmnot (heq ▸ hg))
      · exact hgO
    exact hno (outside_exit i T hTO hTc hpay)
  have hFund : ∃ F : Finset Good, F ⊆ O ∧ F.card = 2 ∧
      v i (twoClanAnchors x y i) ≤ v i m + value v i F := by
    refine ⟨T.erase m,?_,?_,?_⟩
    · intro g hg
      have hh : g ∈ insert m O := by
        rw [← hM]
        exact hT (Finset.mem_of_mem_erase hg)
      rcases Finset.mem_insert.mp hh with heq | hgO
      · exact False.elim ((Finset.mem_erase.mp hg).1 heq)
      · exact hgO
    · rw [Finset.card_erase_of_mem hmT,hTc]
    · simpa only [value_erase v i m T hmT] using hpay
  have hPool : PureCap v (twoClanAnchors x y) (insert m O) 2 := by
    rw [← hM]
    exact complement_pair_caps_of_intersecting hn hxy hinter hEs
  have hOther3 : ∀ j : Agent, j ≠ i → ∀ U : Finset Good,
      U ⊆ insert m O → U.card ≤ 3 →
      value v j U ≤ v j (twoClanAnchors x y j) := by
    intro j hj U hU hc
    exact hOther j hj U (by simpa only [hM] using hU) hc
  have hRaw (j : Agent) (hj : j ≠ clanMate i) :
      value v j E ≤ v j (twoClanAnchors x y j) := by
    by_cases hji : j = i
    · subst j
      exact hOwn.le
    have hdiff : twoClanAnchors x y j ≠ twoClanAnchors x y (clanMate i) := by
      intro heq
      have heq' : twoClanAnchors x y i = twoClanAnchors x y j := by
        simpa only [clanMate_native] using heq.symm
      exact hj (same_clan_mate hxy (Ne.symm hji) heq')
    by_contra! hbad
    exact hcommon (common_edge_of_opposite_funders hdiff
      ⟨hMate.1,hMate.2.1,hbad.le⟩ hMate)
  have hPad : ∀ u ∈ O, ∀ j : Agent, HeadBound v j (insert u E)
      (if j = clanMate i then value v j E else v j (twoClanAnchors x y j)) := by
    intro u hu j
    have huK : u ∉ K := (Finset.mem_sdiff.mp hu).2
    have huL := (Finset.mem_sdiff.mp hu).1
    have huE : u ∉ E := fun hh => huK (hEK hh)
    have hbudget : v j (twoClanAnchors x y j) ≤
        (if j = clanMate i then value v j E else v j (twoClanAnchors x y j)) := by
      by_cases hj : j = clanMate i
      · subst j
        simpa using hMate.2.2
      · simp [hj]
    apply head_insert_pair_le j hMate.2.1 u huE
    · by_cases hj : j = clanMate i
      · simp [hj]
      · simpa [hj] using hRaw j hj
    · intro t ht
      have hut : u ≠ t := fun heq => huK (heq.symm ▸ hEK ht)
      have hpair : ({u,t} : Finset Good) ⊆ pureGoods x y := by
        intro g hg
        rcases Finset.mem_insert.mp hg with rfl | hg
        · exact huL
        · have heq : g = t := Finset.mem_singleton.mp hg
          simpa only [heq] using hMate.1 ht
      have hprice : v j u + v j t ≤ v j (twoClanAnchors x y j) := by
        by_contra! hbad
        have hPfund : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j {u,t} :=
          ⟨hpair,by simp [hut],by simpa [value,hut] using hbad.le⟩
        have hPS : ({u,t} : Finset Good) ∈
            paidSupport v (twoClanAnchors x y) (pureGoods x y) := mem_paidSupport.mpr ⟨j,hPfund⟩
        exact huK (hHull {u,t} hPS (by simp))
      exact hprice.trans hbudget
  exact hno (wrong_clan_paid_three_market_at hn hxy hp i O E hOc hmO hMate.2.1
    hs hMate.2.2 hPool hOther3 (hO3 i) hPad hFund)

/-- The complete both-nonempty, zero-common physical paid triangle.
Minimum-size three uses the actual demand swap; minimum-size four and
no-small-funded pools use the previously completed clean-pool route. -/
theorem complete_zero_common_triangle
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (hinter : ∀ E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
      ∀ F ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
        ∃ g, g ∈ E ∧ g ∈ F)
    (hcommon : ¬ CommonPaidEdge v x y) (hboth : BothClansPaid v x y)
    (a b c : Good) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hfamily : paidSupport v (twoClanAnchors x y) (pureGoods x y) =
      ({({a,b} : Finset Good),{b,c},{a,c}} : Finset (Finset Good))) :
    HasCompleteEFX v := by
  classical
  have hpab : ∃ i, NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i {a,b} :=
    mem_paidSupport.mp (by rw [hfamily]; simp)
  have hpac : ∃ i, NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i {a,c} :=
    mem_paidSupport.mp (by rw [hfamily]; simp)
  have hpbc : ∃ i, NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i {b,c} :=
    mem_paidSupport.mp (by rw [hfamily]; simp)
  have ha : a ∈ pureGoods x y := by
    obtain ⟨i,hi⟩ := hpab
    exact hi.1 (by simp)
  have hb : b ∈ pureGoods x y := by
    obtain ⟨i,hi⟩ := hpab
    exact hi.1 (by simp)
  have hc : c ∈ pureGoods x y := by
    obtain ⟨i,hi⟩ := hpac
    exact hi.1 (by simp)
  by_cases hcap : SupportThreeCaps v x y
  · exact paid_triangle_clean_three_caps_complete hn hxy hp hinter hcommon
      (both_clans_paid_opposite_supply hxy hboth) hcap a b c hab hac hbc ha hb hc hpab hpac hpbc
  · unfold SupportThreeCaps at hcap
    push_neg at hcap
    obtain ⟨E,hEs,i,T,hT,hTc,hbad⟩ := hcap
    have hT3 : T.card = 3 := by
      have hnot : ¬ T.card ≤ 2 := fun hh =>
        (not_lt_of_ge (complement_pair_caps_of_intersecting hn hxy hinter hEs i T hT hh)) hbad
      omega
    let K : Finset Good := {a,b,c}
    have hK : K ⊆ pureGoods x y := by
      intro g hg
      simp only [K,Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl
      · exact ha
      · exact hb
      · exact hc
    have hKc : K.card = 3 := by
      simp [K,Finset.card_insert_of_notMem,hab,hac,hbc]
    have hHull : ∀ F ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), F ⊆ K := by
      intro F hF
      rw [hfamily] at hF
      simp only [Finset.mem_insert,Finset.mem_singleton] at hF
      rcases hF with rfl | rfl | rfl <;> simp [K,Finset.subset_iff]
    exact three_mark_hull_paid_triple_complete hn hxy hp hinter hcommon hboth
      K hK hKc hHull i T E hEs hT hT3 hbad.le

end Pro22TwoClans

