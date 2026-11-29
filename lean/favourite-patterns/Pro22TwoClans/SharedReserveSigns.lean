import Pro22TwoClans.SharedReserveCoreMarkets

/-! Shared-reserve selectors needing no global padding hypothesis.
The only-large-raw-bank sign is resolved by high funding or actual thin
width, and native clean-three caps imply all clean-four caps. UNCHECKED. -/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

namespace SharedReserveCore

variable {v : Valuation} {x y : Good} {E : Finset Good}

theorem large_top_with_capped_mate (h : SharedReserveCore v x y E)
    (hno : ¬ HasCompleteEFX v) {T : Finset Good}
    (hT : TopPhysicalSubset v 0 (pureGoods x y \ E) 3 T)
    (hraw : value v 0 E ≤ value v 0 T)
    (hmate : ∀ U : Finset Good, U ⊆ pureGoods x y \ E → U.card = 3 →
      value v 1 U ≤ value v 1 E) : HasCompleteEFX v := by
  classical
  have hpay : v 0 x ≤ value v 0 T := (h.paid 0 (by simp)).2.2.trans hraw
  obtain ⟨u,w,s⟩ := exists_funded_triple_stock h.nonnegative h.distinct h.favorite
    hT.subset hT.card (h.paid 1 (by simp)) hpay h.pair_caps
  have width1 (a : Good) (ha : a ∈ ({u,w} : Finset Good)) :
      HeadBound v 1 (insert a T) (value v 1 E) := by
    have haM : a ∈ (pureGoods x y \ E) \ T := by rw [pool_omission_pair s]; exact ha
    intro g hg
    apply hmate ((insert a T).erase g)
    · intro b hb
      rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hb) with rfl | hb
      · exact (Finset.mem_sdiff.mp haM).1
      · exact hT.subset hb
    · rw [Finset.card_erase_of_mem hg,
        Finset.card_insert_of_notMem (Finset.mem_sdiff.mp haM).2,hT.card]
  by_cases hu : v 0 x + v 0 u ≤ value v 0 T
  · by_cases hw : v 0 x + v 0 w ≤ value v 0 T
    · apply s.high_funding_complete hraw ?_ (h.padded_foreign_heads s)
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hu
      · exact (Finset.mem_singleton.mp ha).symm ▸ hw
    · exact s.swapPads.thin_complete (lt_of_not_ge hw).le
        (hT.wide_heads (Finset.mem_sdiff.mp (spare_in_pool s).1).1
          (Finset.mem_sdiff.mp (spare_in_pool s).1).2)
        (width1 u (by simp)) (h.wide_foreign_heads hno s u (by simp))
  · exact s.thin_complete (lt_of_not_ge hu).le
      (hT.wide_heads (Finset.mem_sdiff.mp (spare_in_pool s).2).1
        (Finset.mem_sdiff.mp (spare_in_pool s).2).2)
      (width1 w (by simp)) (h.wide_foreign_heads hno s w (by simp))

theorem all_four_caps_of_three (h : SharedReserveCore v x y E)
    (hno : ¬ HasCompleteEFX v)
    (hthree : PureCap v (twoClanAnchors x y) (pureGoods x y \ E) 3) :
    CleanFourCap v x y E := by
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
  · have hinative : twoClanAnchors x y i = y := by fin_cases i <;> simp_all [twoClanAnchors]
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

theorem complete_or_dominant_of_three (h : SharedReserveCore v x y E)
    (hthree : ¬ HasCompleteEFX v →
      PureCap v (twoClanAnchors x y) (pureGoods x y \ E) 3) :
    HasCompleteEFX v ∨
      ∃ a b : Good, a ∈ pureGoods x y ∧ b ∈ pureGoods x y ∧ a ≠ b ∧
        ∀ i, value v i ((Finset.univ : Finset Good) \ {x,y,a,b}) <
          max (v i a) (v i b) := by
  classical
  by_cases hc : HasCompleteEFX v
  · exact Or.inl hc
  · exact paid_pair_clean_five_complete_or_dominant h.nonnegative h.distinct h.favorite E
      ⟨0,h.paid 0 (by simp)⟩ (h.all_four_caps_of_three hc (hthree hc))

end SharedReserveCore
end Pro22TwoClans

