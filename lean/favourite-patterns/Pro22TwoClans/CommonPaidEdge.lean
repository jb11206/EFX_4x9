import Pro22TwoClans.TwoFundedBanks

/-!
The entire common-paid-edge reduction of the pinned two-clan router.
The three- and four-good crops and the five-good bank are completed literally;
only the resulting dominant-mark scalar sector remains a separate dependency.
UNCHECKED source pending pinned Lean 4.36.0 replay.
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

def clanMate : Agent → Agent := ![1,0,3,2]

theorem clanMate_native (x y : Good) (i : Agent) :
    twoClanAnchors x y (clanMate i) = twoClanAnchors x y i := by
  fin_cases i <;> rfl

theorem opposite_clan_roles {x y : Good} {i j : Agent}
    (h : twoClanAnchors x y i ≠ twoClanAnchors x y j) :
    i ≠ j ∧ i ≠ clanMate i ∧ i ≠ clanMate j ∧
      j ≠ clanMate i ∧ j ≠ clanMate j ∧ clanMate i ≠ clanMate j := by
  fin_cases i <;> fin_cases j <;> simp_all [twoClanAnchors,clanMate]

theorem native_not_in_pure {x y : Good} (i : Agent) {T : Finset Good}
    (hT : T ⊆ pureGoods x y) : twoClanAnchors x y i ∉ T := by
  intro hm
  have hp := mem_pureGoods.mp (hT hm)
  fin_cases i <;> simp [twoClanAnchors] at hp

/-- A physical pair with an actual funding witness in each clan. -/
def CommonPaidEdge (v : Valuation) (x y : Good) : Prop :=
  ∃ E : Finset Good,
    (∃ i : Agent, (i = 0 ∨ i = 1) ∧
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i E) ∧
    (∃ j : Agent, (j = 2 ∨ j = 3) ∧
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j E)

/-- Every common paid edge can be assigned to an actual opposite-clan
funder, regardless of which row receives the complementary bank. -/
private theorem common_edge_opposite_funder
    {v : Valuation} {x y : Good} (hxy : x ≠ y)
    {E : Finset Good}
    (hX : ∃ i : Agent, (i = 0 ∨ i = 1) ∧
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i E)
    (hY : ∃ j : Agent, (j = 2 ∨ j = 3) ∧
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j E)
    (i : Agent) :
    ∃ j : Agent, twoClanAnchors x y i ≠ twoClanAnchors x y j ∧
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j E := by
  obtain ⟨a,ha,hA⟩ := hX
  obtain ⟨b,hb,hB⟩ := hY
  have hpa : twoClanAnchors x y a = x := by
    rcases ha with rfl | rfl <;> rfl
  have hpb : twoClanAnchors x y b = y := by
    rcases hb with rfl | rfl <;> rfl
  fin_cases i
  · exact ⟨b,by simpa [hpb,twoClanAnchors] using hxy,hB⟩
  · exact ⟨b,by simpa [hpb,twoClanAnchors] using hxy,hB⟩
  · exact ⟨a,by simpa [hpa,twoClanAnchors] using hxy.symm,hA⟩
  · exact ⟨a,by simpa [hpa,twoClanAnchors] using hxy.symm,hA⟩

/-- A common paid edge reduces to literal completion or strict dominance
of its two physical atoms over the five complementary pure goods.
All three-, four-, and five-good completion tests are actual physical
allocations, including complete assignment and every zero-price deletion. -/
theorem common_paid_edge_complete_or_dominant
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (hinter : ∀ A ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
      ∀ B ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
        ∃ t, t ∈ A ∧ t ∈ B)
    (hcommon : CommonPaidEdge v x y) :
    HasCompleteEFX v ∨
      ∃ a b : Good, a ∈ pureGoods x y ∧ b ∈ pureGoods x y ∧ a ≠ b ∧
        ∀ i, value v i ((Finset.univ : Finset Good) \ {x,y,a,b}) <
          max (v i a) (v i b) := by
  classical
  obtain ⟨E,hX,hY⟩ := hcommon
  obtain ⟨e,heClan,hePaid⟩ := hX
  have hX' : ∃ i : Agent, (i = 0 ∨ i = 1) ∧
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i E :=
    ⟨e,heClan,hePaid⟩
  have hE : E.card = 2 := hePaid.2.1
  have hEL : E ⊆ pureGoods x y := hePaid.1
  have hEsupport : E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y) :=
    mem_paidSupport.mpr ⟨e,hePaid⟩
  let M := pureGoods x y \ E
  have hML : M ⊆ pureGoods x y := fun _ h => (Finset.mem_sdiff.mp h).1
  have hMcard : M.card = 5 := by
    rw [Finset.card_sdiff_of_subset hEL,pureGoods_card hxy,hE]
  have dME : Disjoint M E := by
    apply Finset.disjoint_left.mpr
    intro g hg hgE
    exact (Finset.mem_sdiff.mp hg).2 hgE
  have hMsmall {T : Finset Good} (hT : T ⊆ M) : Disjoint T E := dME.mono_left hT
  have cap2 (i : Agent) (T : Finset Good) (hT : T ⊆ M) (hc : T.card = 2) :
      value v i T < v i (twoClanAnchors x y i) := by
    by_contra! hpay
    have hTs : T ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y) :=
      mem_paidSupport.mpr ⟨i,hT.trans hML,hc,hpay⟩
    obtain ⟨g,hgT,hgE⟩ := hinter T hTs E hEsupport
    exact Finset.disjoint_left.mp (hMsmall hT) hgT hgE
  have Eheads (i : Agent) : ∀ g ∈ E,
      value v i (E.erase g) ≤ v i (twoClanAnchors x y i) :=
    small_bundle_head_le_favorite v hn i _ (hp i) E (by omega)
  have crop (i : Agent) (T : Finset Good) (hT : T ⊆ M)
      (hsize : 3 ≤ T.card) (hpay : v i (twoClanAnchors x y i) ≤ value v i T)
      (hhead : ∀ k g, g ∈ T →
        value v k (T.erase g) ≤ v k (twoClanAnchors x y k)) : HasCompleteEFX v := by
    obtain ⟨j,hnative,hj⟩ := common_edge_opposite_funder hxy hX' hY i
    obtain ⟨hij,hic,hid,hjc,hjd,hcd⟩ := opposite_clan_roles hnative
    have hPure : T ∪ E ⊆ pureGoods x y := Finset.union_subset (hT.trans hML) hEL
    exact complete_two_funded_banks hn hp hij hic hid hjc hjd hcd
      T E (by omega) (hMsmall hT) hpay hj.2.2
      (native_not_in_pure (clanMate i) hPure)
      (native_not_in_pure (clanMate j) hPure)
      (by simpa only [clanMate_native] using hnative)
      hhead Eheads
  by_cases hthree : ∃ (i : Agent) (T : Finset Good),
      T ⊆ M ∧ T.card = 3 ∧ v i (twoClanAnchors x y i) ≤ value v i T
  · obtain ⟨i,T,hT,hTc,hpay⟩ := hthree
    left
    apply crop i T hT (by omega) hpay
    intro k g hg
    exact (cap2 k (T.erase g) ((Finset.erase_subset _ _).trans hT)
      (by rw [Finset.card_erase_of_mem hg,hTc])).le
  have cap3 (i : Agent) (T : Finset Good) (hT : T ⊆ M) (hc : T.card = 3) :
      value v i T < v i (twoClanAnchors x y i) := by
    by_contra! hpay
    exact hthree ⟨i,T,hT,hc,hpay⟩
  by_cases hfour : ∃ (i : Agent) (T : Finset Good),
      T ⊆ M ∧ T.card = 4 ∧ v i (twoClanAnchors x y i) ≤ value v i T
  · obtain ⟨i,T,hT,hTc,hpay⟩ := hfour
    left
    apply crop i T hT (by omega) hpay
    intro k g hg
    exact (cap3 k (T.erase g) ((Finset.erase_subset _ _).trans hT)
      (by rw [Finset.card_erase_of_mem hg,hTc])).le
  have cap4 (i : Agent) (T : Finset Good) (hT : T ⊆ M) (hc : T.card = 4) :
      value v i T < v i (twoClanAnchors x y i) := by
    by_contra! hpay
    exact hfour ⟨i,T,hT,hc,hpay⟩
  by_cases hwhole : ∃ i : Agent, ∀ g ∈ E, v i g ≤ value v i M
  · obtain ⟨i,hi⟩ := hwhole
    obtain ⟨j,hnative,hj⟩ := common_edge_opposite_funder hxy hX' hY i
    obtain ⟨hij,hic,hid,hjc,hjd,hcd⟩ := opposite_clan_roles hnative
    have hPure : M ∪ E ⊆ pureGoods x y := Finset.union_subset hML hEL
    left
    apply complete_two_bare_banks hn hp hij hic hid hjc hjd hcd
      M E (by omega) dME hj.2.2
      (native_not_in_pure (clanMate i) hPure)
      (native_not_in_pure (clanMate j) hPure)
      (by simpa only [clanMate_native] using hnative)
    · intro k g hg
      exact (cap4 k (M.erase g) (Finset.erase_subset _ _)
        (by rw [Finset.card_erase_of_mem hg,hMcard])).le
    · exact Eheads
    · intro g hg
      have hc : (E.erase g).card = 1 := by
        rw [Finset.card_erase_of_mem hg,hE]
      obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hc
      have hbMem : b ∈ E.erase g := by rw [hb]; simp
      have hbE : b ∈ E := Finset.mem_of_mem_erase hbMem
      rw [hb]
      simpa [value] using hi b hbE
  right
  obtain ⟨a,b,hab,hEq⟩ := Finset.card_eq_two.mp hE
  have haE : a ∈ E := by simp [hEq]
  have hbE : b ∈ E := by simp [hEq]
  have hMliteral : M = (Finset.univ : Finset Good) \ {x,y,a,b} := by
    ext g
    simp [M,pureGoods,hEq,and_assoc]
  refine ⟨a,b,hEL haE,hEL hbE,hab,?_⟩
  intro i
  rw [← hMliteral]
  by_contra! hmax
  apply hwhole
  refine ⟨i,?_⟩
  intro g hg
  rw [hEq,Finset.mem_insert,Finset.mem_singleton] at hg
  rcases hg with he | he
  · rw [he]
    exact (le_max_left _ _).trans hmax
  · rw [he]
    exact (le_max_right _ _).trans hmax

end Pro22TwoClans

