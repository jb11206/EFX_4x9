import Pro22TwoClans.Triangle21NativeCaps

/-! Completion of the exact same-clan 2+1 physical triangle.
Both native clean-three markets, all clean-four replacements and all
three complementary bags are discharged. UNCHECKED. -/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

namespace SameClanTriangle21

variable {v : Valuation} {x y r p q : Good}

theorem funded_one_clean_triple_of_order (h : SameClanTriangle21 v x y r p q)
    (hqp : v 1 q ≤ v 1 p) {E T : Finset Good}
    (hE : E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y))
    (hT : T ⊆ pureGoods x y \ E) (hTc : T.card = 3)
    (hpay : v 1 x ≤ value v 1 T) : HasCompleteEFX v := by
  classical
  by_contra hno
  obtain ⟨m,hm,hM⟩ := h.pool_mark hE
  have hpO : p ∉ tails x y r p q := by simp [tails]
  have hpm : v 1 m ≤ v 1 p := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl
    · exact h.p_dominates_r_one.le
    · exact le_rfl
    · exact hqp
  obtain ⟨U,hU,hUc,_,hTU⟩ := promote_bank_to_mark 1 hpO (by simpa only [hM] using hT)
    hTc (by decide) hpm (fun a ha => (h.p_dominates_tail_one ha).le)
  have hU' : U ⊆ pureGoods x y \ ({r,q} : Finset Good) := by rw [h.p_pool]; exact hU
  have hMc : (pureGoods x y \ ({r,q} : Finset Good)).card = 5 := by
    rw [Finset.card_sdiff_of_subset h.rq_paid.1,pureGoods_card h.distinct,h.rq_paid.2.1]
  obtain ⟨S,hS⟩ := exists_top_physical_subset v 1
    (pureGoods x y \ ({r,q} : Finset Good)) 3 (by omega)
  exact hno (h.funded_p_top_one_complete hno hS
    (hpay.trans (hTU.trans (hS.greatest U hU' hUc))))

theorem funded_one_clean_triple_complete (h : SameClanTriangle21 v x y r p q)
    {E T : Finset Good}
    (hE : E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y))
    (hT : T ⊆ pureGoods x y \ E) (hTc : T.card = 3)
    (hpay : v 1 x ≤ value v 1 T) : HasCompleteEFX v := by
  by_cases hqp : v 1 q ≤ v 1 p
  · exact h.funded_one_clean_triple_of_order hqp hE hT hTc hpay
  · exact h.swapLeaves.funded_one_clean_triple_of_order (lt_of_not_ge hqp).le hE hT hTc hpay

theorem all_three_caps (h : SameClanTriangle21 v x y r p q)
    (hno : ¬ HasCompleteEFX v) : SupportThreeCaps v x y := by
  intro E hE i T hT hc
  by_cases hsmall : T.card ≤ 2
  · exact h.clean_pair_caps hE i T hT hsmall
  fin_cases i
  · exact h.native_zero_three_caps hno hE T hT hc
  · by_contra! hbad
    exact hno (h.funded_one_clean_triple_complete hE hT (by omega) hbad.le)
  · exact h.native_three_cap_foreign hno hE 2 (by simp) T hT hc
  · exact h.native_three_cap_foreign hno hE 3 (by simp) T hT hc

theorem native_funder (h : SameClanTriangle21 v x y r p q)
    {i : Agent} {E : Finset Good}
    (hE : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i E) :
    i = 0 ∨ i = 1 := by
  fin_cases i
  · simp
  · simp
  · exact False.elim (h.paid_foreign 2 (by simp) ⟨E,hE⟩)
  · exact False.elim (h.paid_foreign 3 (by simp) ⟨E,hE⟩)

/-- Each native row has an actual mate-paid edge strictly below its own
native price. This is an original-price comparison between disjoint
row supports, not a symbolic pair re-interpretation. -/
theorem cheaper_mate_edge (h : SameClanTriangle21 v x y r p q)
    (i : Agent) (hi : i = 0 ∨ i = 1) :
    ∃ F : Finset Good,
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) (clanMate i) F ∧
      value v i F < v i (twoClanAnchors x y i) := by
  rcases hi with rfl | rfl
  · exact ⟨{p,q},h.pq_paid,h.pq_below_zero⟩
  · exact ⟨{r,p},h.rp_paid,h.rp_below_one⟩

theorem funded_clean_four_complete (h : SameClanTriangle21 v x y r p q)
    (hthree : SupportThreeCaps v x y)
    {i : Agent} {T E : Finset Good}
    (hEs : E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y))
    (hT : T ⊆ pureGoods x y \ E) (hTc : T.card = 4)
    (hpay : v i (twoClanAnchors x y i) ≤ value v i T) : HasCompleteEFX v := by
  classical
  obtain ⟨j,hE⟩ := mem_paidSupport.mp hEs
  have hTL : T ⊆ pureGoods x y := fun _ hg => (Finset.mem_sdiff.mp (hT hg)).1
  have hd : Disjoint T E := Finset.disjoint_left.mpr
    (fun g hg he => (Finset.mem_sdiff.mp (hT hg)).2 he)
  have hheads (k : Agent) : HeadBound v k T (v k (twoClanAnchors x y k)) := by
    intro g hg
    exact hthree E hEs k (T.erase g) ((Finset.erase_subset _ _).trans hT)
      (by rw [Finset.card_erase_of_mem hg,hTc])
  by_cases hdiff : twoClanAnchors x y i ≠ twoClanAnchors x y j
  · obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := opposite_clan_roles hdiff
    have hPure := Finset.union_subset hTL hE.1
    apply complete_two_funded_banks h.nonnegative h.favorite hab hac had hbc hbd hcd
      T E (by rw [hTc,hE.2.1]; decide) hd hpay hE.2.2
      (native_not_in_pure (clanMate i) hPure)
      (native_not_in_pure (clanMate j) hPure)
      (by simpa only [clanMate_native] using hdiff) hheads
    intro k
    exact small_bundle_head_le_favorite v h.nonnegative k _ (h.favorite k) E hE.2.1.le
  have hsame := not_not.mp hdiff
  by_cases hij : i = j
  · subst j
    obtain ⟨F,hF,hFcheap⟩ := h.cheaper_mate_edge i (h.native_funder hE)
    have hFs := mem_paidSupport.mpr (show ∃ k,
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) k F from ⟨clanMate i,hF⟩)
    have hEF : E ≠ F := by
      intro he
      have hh : v i (twoClanAnchors x y i) ≤ value v i F := by simpa only [he] using hE.2.2
      exact (not_lt_of_ge hh) hFcheap
    obtain ⟨Q,hQ,hQc,hQprice⟩ := replace_clean_bank v i (pureGoods x y) E F T
      hE.1 hF.1 hE.2.1 hF.2.1 hEF (h.intersect E hEs F hFs)
      (hFcheap.trans_le hE.2.2) hT
    have hQL : Q ⊆ pureGoods x y := fun _ hg => (Finset.mem_sdiff.mp (hQ hg)).1
    have hQF : Disjoint Q F := Finset.disjoint_left.mpr
      (fun g hg hf => (Finset.mem_sdiff.mp (hQ hg)).2 hf)
    apply same_clan_paid_four_pair_at h.nonnegative h.distinct h.favorite i Q F
      hQL hF.1 (hQc.trans hTc) hF.2.1 hQF (hpay.trans hQprice) hF.2.2
    intro k g hg
    exact hthree F hFs k (Q.erase g) ((Finset.erase_subset _ _).trans hQ)
      (by rw [Finset.card_erase_of_mem hg,hQc,hTc])
  · have hj : j = clanMate i := same_clan_mate h.distinct hij hsame
    apply same_clan_paid_four_pair_at h.nonnegative h.distinct h.favorite i T E
      hTL hE.1 hTc hE.2.1 hd hpay
    · simpa only [hj] using hE.2.2
    · exact hheads

theorem all_four_caps (h : SameClanTriangle21 v x y r p q)
    (hno : ¬ HasCompleteEFX v) :
    ∀ E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), CleanFourCap v x y E := by
  have hthree := h.all_three_caps hno
  intro E hE i T hT hc
  by_cases hsmall : T.card ≤ 3
  · exact hthree E hE i T hT hsmall
  · by_contra! hbad
    exact hno (h.funded_clean_four_complete hthree hE hT (by omega) hbad.le)

/-- Entire same-clan 2+1 physical triangle, at original nonnegative
prices and exact weak paid incidence. All physical deletions are retained. -/
theorem complete (h : SameClanTriangle21 v x y r p q) : HasCompleteEFX v := by
  classical
  by_contra hno
  have hfour := h.all_four_caps hno
  exact hno (paid_triangle_clean_caps_complete h.nonnegative h.distinct h.favorite
    r p q h.rp_ne h.rq_ne h.pq_ne h.r_pure h.p_pure h.q_pure
    ⟨0,h.rp_paid⟩ ⟨0,h.rq_paid⟩ ⟨1,h.pq_paid⟩
    (hfour {r,p} (mem_paidSupport.mpr ⟨0,h.rp_paid⟩))
    (hfour {r,q} (mem_paidSupport.mpr ⟨0,h.rq_paid⟩))
    (hfour {p,q} (mem_paidSupport.mpr ⟨1,h.pq_paid⟩)))

end SameClanTriangle21
end Pro22TwoClans

