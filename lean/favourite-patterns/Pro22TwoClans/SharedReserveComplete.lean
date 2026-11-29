import Pro22TwoClans.SharedReserve

/-! The complete shared-reserve top-three selector, including its
single nonrecursive mirror, all pure-four crops and the five-good
completion-or-dominance endgame. UNCHECKED. -/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

namespace SharedReserveContext

variable {v : Valuation} {x y : Good} {E : Finset Good}

theorem thin_escape (h : SharedReserveContext v x y E)
    (hno : ¬ HasCompleteEFX v) {T : Finset Good} {u w : Good}
    (s : FundedTripleStock v x y T E u w)
    (hT : TopPhysicalSubset v 0 (pureGoods x y \ E) 3 T)
    (hu : v 1 x + v 1 u < value v 1 E)
    (hw : v 1 x + v 1 w < value v 1 E)
    (hthin : value v 0 T ≤ v 0 x + v 0 u) : HasCompleteEFX v := by
  classical
  have hws := (spare_in_pool s).2
  by_cases hTE : value v 1 T ≤ value v 1 E
  · apply s.thin_complete hthin
      (hT.wide_heads (Finset.mem_sdiff.mp hws).1 (Finset.mem_sdiff.mp hws).2)
    · apply wide_heads_from_pair_cap 1 s.triple_card (Finset.mem_sdiff.mp hws).2
        (v 1 x) _ ?_ hTE hw.le
      intro P hP hc
      exact h.pair_caps 1 P (hP.trans hT.subset) hc
    · exact h.wide_foreign_heads hno s w (by simp)
  · obtain ⟨T',hT'⟩ := exists_top_physical_subset v 1 (pureGoods x y \ E) 3
      (by rw [h.pool_card]; decide)
    have hlarge : value v 1 E < value v 1 T' :=
      (lt_of_not_ge hTE).trans_le (hT'.greatest T hT.subset hT.card)
    have hpay : v 1 x ≤ value v 1 T' := (h.paid 1 (by simp)).2.2.trans hlarge.le
    have hnop : ¬ HasCompleteEFX (swapNativeVal v) := by
      intro hc
      exact hno (unpermute_rows_complete_efx (Equiv.swap (0 : Agent) 1) hc)
    have hpay' : swapNativeVal v 0 x ≤ value (swapNativeVal v) 0 T' := by
      simpa [swapNativeVal,value] using hpay
    obtain ⟨a,b,s'⟩ := exists_funded_triple_stock h.swap.nonnegative h.distinct
      h.swap.favorite hT'.subset hT'.card (h.swap.paid 1 (by simp)) hpay' h.swap.pair_caps
    have hraw' : value (swapNativeVal v) 0 E ≤ value (swapNativeVal v) 0 T' := by
      simpa [swapNativeVal,value] using hlarge.le
    have hmargin' : ∀ c ∈ ({a,b} : Finset Good),
        swapNativeVal v 0 x + swapNativeVal v 0 c ≤ value (swapNativeVal v) 0 T' := by
      intro c hc
      have hcM : c ∈ (pureGoods x y \ E) \ T' := by
        rw [pool_omission_pair s']
        exact hc
      obtain ⟨d,hd,hprice⟩ := hT'.omitted_le_old_omission hT.subset hT.card
        (Finset.mem_sdiff.mp hcM).1 (Finset.mem_sdiff.mp hcM).2
      rw [pool_omission_pair s] at hd
      have hdLow : v 1 x + v 1 d < value v 1 E := by
        rcases Finset.mem_insert.mp hd with rfl | hd
        · exact hu
        · have he : d = w := Finset.mem_singleton.mp hd
          simpa only [he] using hw
      have hh : v 1 x + v 1 c ≤ value v 1 T' := by linarith
      simpa [swapNativeVal,value] using hh
    apply unpermute_rows_complete_efx (Equiv.swap (0 : Agent) 1)
    exact s'.high_funding_complete hraw' hmargin' (h.swap.padded_foreign_heads s')

/-- The exact generalized short selector. Its priority is the hand
proof's choice of a row whose physical top-three exceeds its raw reserve,
if such a row exists. The mirror below is a proved terminal, not recursion. -/
theorem funded_top_complete (h : SharedReserveContext v x y E)
    (hno : ¬ HasCompleteEFX v) {T : Finset Good}
    (hT : TopPhysicalSubset v 0 (pureGoods x y \ E) 3 T)
    (hpay : v 0 x ≤ value v 0 T)
    (hpriority : value v 0 T < value v 0 E →
      ∀ U : Finset Good, U ⊆ pureGoods x y \ E → U.card = 3 → value v 1 U ≤ value v 1 E) :
    HasCompleteEFX v := by
  classical
  obtain ⟨u,w,s⟩ := exists_funded_triple_stock h.nonnegative h.distinct h.favorite
    hT.subset hT.card (h.paid 1 (by simp)) hpay h.pair_caps
  by_cases hu3 : v 3 y ≤ value v 3 ({u,x} : Finset Good)
  · exact s.foreign_funded hu3
  by_cases hw3 : v 3 y ≤ value v 3 ({w,x} : Finset Good)
  · exact s.swapPads.foreign_funded hw3
  by_cases hu1 : value v 1 E ≤ v 1 x + v 1 u
  · by_cases horder : v 1 w ≤ v 1 u
    · exact h.padding_escape hno s hT hpriority hu1 horder
    · exact h.padding_escape hno s.swapPads hT hpriority
        (hu1.trans (by linarith [(lt_of_not_ge horder).le])) (lt_of_not_ge horder).le
  by_cases hw1 : value v 1 E ≤ v 1 x + v 1 w
  · by_cases horder : v 1 u ≤ v 1 w
    · exact h.padding_escape hno s.swapPads hT hpriority hw1 horder
    · exact h.padding_escape hno s hT hpriority
        (hw1.trans (by linarith [(lt_of_not_ge horder).le])) (lt_of_not_ge horder).le
  have huLow := lt_of_not_ge hu1
  have hwLow := lt_of_not_ge hw1
  by_cases hu0 : v 0 x + v 0 u ≤ value v 0 T
  · by_cases hw0 : v 0 x + v 0 w ≤ value v 0 T
    · apply s.native_three_complete
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact hu0
        · have he : a = w := Finset.mem_singleton.mp ha
          simpa only [he] using hw0
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact huLow.le
        · have he : a = w := Finset.mem_singleton.mp ha
          simpa only [he] using hwLow.le
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · simpa [value,(mem_pureGoods.mp s.left_pure).1,add_comm] using (lt_of_not_ge hu3).le
        · have he : a = w := Finset.mem_singleton.mp ha
          subst a
          simpa [value,(mem_pureGoods.mp s.right_pure).1,add_comm] using (lt_of_not_ge hw3).le
    · exact h.thin_escape hno s.swapPads hT hwLow huLow (lt_of_not_ge hw0).le
  · exact h.thin_escape hno s hT huLow hwLow (lt_of_not_ge hu0).le

/-- Select the priority row from the two actual greatest three-sets.
This makes the hand proof's exceptional-sign convention explicit. -/
theorem funded_triple_zero_complete (h : SharedReserveContext v x y E)
    {U : Finset Good} (hU : U ⊆ pureGoods x y \ E) (hUc : U.card = 3)
    (hpay : v 0 x ≤ value v 0 U) : HasCompleteEFX v := by
  classical
  by_contra hno
  obtain ⟨T,hT⟩ := exists_top_physical_subset v 0 (pureGoods x y \ E) 3
    (by rw [h.pool_card]; decide)
  obtain ⟨S,hS⟩ := exists_top_physical_subset v 1 (pureGoods x y \ E) 3
    (by rw [h.pool_card]; decide)
  have hTpay := hpay.trans (hT.greatest U hU hUc)
  by_cases hSlarge : value v 1 E < value v 1 S
  · have hno' : ¬ HasCompleteEFX (swapNativeVal v) := by
      intro hc
      exact hno (unpermute_rows_complete_efx (Equiv.swap (0 : Agent) 1) hc)
    have hS' : TopPhysicalSubset (swapNativeVal v) 0 (pureGoods x y \ E) 3 S := by
      refine ⟨hS.subset,hS.card,?_⟩
      intro W hW hWc
      simpa [swapNativeVal,value] using hS.greatest W hW hWc
    have hSpay : swapNativeVal v 0 x ≤ value (swapNativeVal v) 0 S := by
      simpa [swapNativeVal,value] using (h.paid 1 (by simp)).2.2.trans hSlarge.le
    apply hno'
    apply h.swap.funded_top_complete hno' hS' hSpay
    intro hbad
    have hb : value v 1 S < value v 1 E := by
      simpa [swapNativeVal,value] using hbad
    exact False.elim ((not_lt_of_ge hSlarge.le) hb)
  · apply hno (h.funded_top_complete hno hT hTpay ?_)
    intro _ W hW hWc
    exact (hS.greatest W hW hWc).trans (le_of_not_gt hSlarge)

/-- All rows cap every physical clean triple, unless completion already
exists. The opposite rows use the direct disjoint-bank exit; both native
rows use the complete priority selector above. -/
theorem all_three_caps (h : SharedReserveContext v x y E)
    (hno : ¬ HasCompleteEFX v) :
    PureCap v (twoClanAnchors x y) (pureGoods x y \ E) 3 := by
  intro i T hT hc
  by_cases hsmall : T.card ≤ 2
  · exact h.pair_caps i T hT hsmall
  have hTc : T.card = 3 := by omega
  fin_cases i
  · by_contra! hbad
    exact hno (h.funded_triple_zero_complete hT hTc hbad.le)
  · by_contra! hbad
    have hpaid : swapNativeVal v 0 x ≤ value (swapNativeVal v) 0 T := by
      simpa [swapNativeVal,value] using hbad.le
    exact hno (unpermute_rows_complete_efx (Equiv.swap (0 : Agent) 1)
      (h.swap.funded_triple_zero_complete hT hTc hpaid))
  · exact h.foreign_three_caps hno 2 (by simp) T hT hc
  · exact h.foreign_three_caps hno 3 (by simp) T hT hc

theorem all_four_caps (h : SharedReserveContext v x y E)
    (hno : ¬ HasCompleteEFX v) : CleanFourCap v x y E := by
  have hthree := h.all_three_caps hno
  intro i T hT hc
  by_cases hsmall : T.card ≤ 3
  · exact hthree i T hT hsmall
  have hTc : T.card = 4 := by omega
  by_contra! hbad
  have hE := h.paid 0 (by simp)
  have hTL : T ⊆ pureGoods x y := fun _ hg => (Finset.mem_sdiff.mp (hT hg)).1
  have hd : Disjoint T E := Finset.disjoint_left.mpr
    (fun g hg he => (Finset.mem_sdiff.mp (hT hg)).2 he)
  have hheads (k : Agent) : HeadBound v k T (v k (twoClanAnchors x y k)) :=
    hthree.head k T hT (by omega)
  by_cases hi : i = 0 ∨ i = 1
  · have hmate : clanMate i = 0 ∨ clanMate i = 1 := by
      rcases hi with rfl | rfl <;> simp [clanMate]
    exact hno (same_clan_paid_four_pair_at h.nonnegative h.distinct h.favorite i T E
      hTL hE.1 hTc hE.2.1 hd hbad.le (h.paid (clanMate i) hmate).2.2 hheads)
  · have hinative : twoClanAnchors x y i = y := by
      fin_cases i <;> simp_all [twoClanAnchors]
    have hij : twoClanAnchors x y i ≠ twoClanAnchors x y 0 := by
      rw [hinative]
      change y ≠ x
      exact h.distinct.symm
    obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := opposite_clan_roles hij
    have hPure := Finset.union_subset hTL hE.1
    apply hno (complete_two_funded_banks h.nonnegative h.favorite
      hab hac had hbc hbd hcd T E (by rw [hTc,hE.2.1]; decide) hd hbad.le hE.2.2
      (native_not_in_pure (clanMate i) hPure)
      (native_not_in_pure (clanMate 0) hPure)
      (by simpa only [clanMate_native] using hij) hheads ?_)
    intro k
    exact small_bundle_head_le_favorite v h.nonnegative k _ (h.favorite k) E hE.2.1.le

theorem complete_or_dominant (h : SharedReserveContext v x y E) :
    HasCompleteEFX v ∨
      ∃ a b : Good, a ∈ pureGoods x y ∧ b ∈ pureGoods x y ∧ a ≠ b ∧
        ∀ i, value v i ((Finset.univ : Finset Good) \ {x,y,a,b}) <
          max (v i a) (v i b) := by
  classical
  by_cases hc : HasCompleteEFX v
  · exact Or.inl hc
  · exact paid_pair_clean_five_complete_or_dominant h.nonnegative h.distinct h.favorite E
      ⟨0,h.paid 0 (by simp)⟩ (h.all_four_caps hc)

end SharedReserveContext
end Pro22TwoClans

