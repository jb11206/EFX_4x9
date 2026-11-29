import Pro4AllShared.SecondTwoTwo
import Pro4AllShared.Entrances

/-!
# Local entrances for the 2+2 second-favourite router

UNCHECKED SOURCE. Pinned hand route, original nonnegative real prices,
fixed physical labels, and every literal deletion.
-/

namespace Pro4AllShared

open EFXFourThird EFXThirdMethod.Foundation

/-- A weakly funded pure packet can coexist with padded surviving native
second favourites and a bare common favourite. Surplus pure goods stay free. -/
theorem two_two_partial_packet_data
    {v : Valuation} {e h g : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hhg : h ≠ g)
    (hs : ∀ i, SecondFavorite v e i ((![h, h, g, g] : Agent → Good) i))
    {s : Agent} {W : Finset Good} {x y : Good}
    (hW : W ⊆ twoTwoPure e h g)
    (hx : x ∈ twoTwoPure e h g \ W)
    (hy : y ∈ twoTwoPure e h g \ W) (hxy : x ≠ y)
    (hpaid : localFloor v e s ≤ value v s W) :
    ∃ (X : Agent → Finset Good) (r : Agent),
      s ≠ r ∧ X r = {e} ∧ X s = W ∧
      (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
      (∀ i, i ≠ r → i ≠ s → (X i).card = 2) ∧
      (∀ i, localFloor v e i ≤ value v i (X i)) := by
  classical
  let a := twoTwoHOwner s
  let b := twoTwoGOwner s
  let c := twoTwoEOwner s
  obtain ⟨hsa, hsb, hsc, hab, hac, hbc, hcover⟩ := twoTwo_roles s
  let X := twoTwoPacketAllocation s W {x} {y} e h g
  have hXS : X s = W := by simp [X, twoTwoPacketAllocation]
  have hXA : X a = {h, x} := by
    simp [X, a, twoTwoPacketAllocation, hsa.symm]
  have hXB : X b = {g, y} := by
    simp [X, b, twoTwoPacketAllocation, hsb.symm, hab.symm]
  have hXC : X c = {e} := by
    simp [X, c, twoTwoPacketAllocation, hsc.symm, hac.symm, hbc.symm]
  have hXA' : X (twoTwoHOwner s) = {h,x} := hXA
  have hXB' : X (twoTwoGOwner s) = {g,y} := hXB
  have hXC' : X (twoTwoEOwner s) = {e} := hXC
  have hha : SecondFavorite v e a h := twoTwo_h_owner_native hs s
  have hgb : SecondFavorite v e b g := twoTwo_g_owner_native hs s
  have heh : e ≠ h := hha.1.symm
  have heg : e ≠ g := hgb.1.symm
  have hXL := (mem_twoTwoPure e h g x).mp (Finset.mem_sdiff.mp hx).1
  have hYL := (mem_twoTwoPure e h g y).mp (Finset.mem_sdiff.mp hy).1
  have hxW : x ∉ W := (Finset.mem_sdiff.mp hx).2
  have hyW : y ∉ W := (Finset.mem_sdiff.mp hy).2
  have heW : e ∉ W := by
    intro hz
    exact ((mem_twoTwoPure e h g e).mp (hW hz)).1 rfl
  have hhW : h ∉ W := by
    intro hz
    exact ((mem_twoTwoPure e h g h).mp (hW hz)).2.1 rfl
  have hgW : g ∉ W := by
    intro hz
    exact ((mem_twoTwoPure e h g g).mp (hW hz)).2.2 rfl
  have hWHA : Disjoint W ({h, x} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro z hzW hzP
    rcases Finset.mem_insert.mp hzP with hzh | hzx
    · exact hhW (hzh ▸ hzW)
    · exact hxW ((Finset.mem_singleton.mp hzx) ▸ hzW)
  have hWGB : Disjoint W ({g, y} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro z hzW hzP
    rcases Finset.mem_insert.mp hzP with hzg | hzy
    · exact hgW (hzg ▸ hzW)
    · exact hyW ((Finset.mem_singleton.mp hzy) ▸ hzW)
  have hHAGB : Disjoint ({h, x} : Finset Good) ({g, y} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro z hzH hzG
    simp only [Finset.mem_insert, Finset.mem_singleton] at hzH hzG
    rcases hzH with hzH | hzH <;> rcases hzG with hzG | hzG
    · exact hhg (hzH.symm.trans hzG)
    · exact hYL.2.1 (hzG.symm.trans hzH)
    · exact hXL.2.2 (hzH.symm.trans hzG)
    · exact hxy (hzH.symm.trans hzG)
  have hWE : Disjoint W ({e} : Finset Good) := by simpa using heW
  have hHAE : Disjoint ({h, x} : Finset Good) ({e} : Finset Good) := by
    simp [heh, hXL.1.symm]
  have hGBE : Disjoint ({g, y} : Finset Good) ({e} : Finset Good) := by
    simp [heg, hYL.1.symm]
  have hdis : ∀ i j : Agent, i ≠ j → Disjoint (X i) (X j) := by
    intro i j hij
    rcases hcover i with hi | hi | hi | hi <;> subst i <;>
      rcases hcover j with hj | hj | hj | hj <;> subst j <;>
      simp_all only [hXS, hXA, hXB, hXC, hXA', hXB', hXC', ne_eq, not_true_eq_false,
        hWHA, hWHA.symm, hWGB, hWGB.symm, hHAGB, hHAGB.symm,
        hWE, hWE.symm, hHAE, hHAE.symm, hGBE, hGBE.symm]
  have hsizes : ∀ i : Agent, i ≠ c → i ≠ s → (X i).card = 2 := by
    intro i hic his
    rcases hcover i with rfl | rfl | rfl | rfl
    · exact False.elim (his rfl)
    · change (X a).card = 2
      simp [hXA, hXL.2.1.symm]
    · change (X b).card = 2
      simp [hXB, hYL.2.2.symm]
    · exact False.elim (hic rfl)
  have hfloor : ∀ i : Agent, localFloor v e i ≤ value v i (X i) := by
    intro i
    rcases hcover i with rfl | rfl | rfl | rfl
    · simpa [hXS] using hpaid
    · change localFloor v e a ≤ value v a (X a)
      rw [hXA, second_price hha]
      have hx0 := hn a x
      simpa [value, hXL.2.1.symm] using (le_add_of_nonneg_right hx0 : v a h ≤ v a h + v a x)
    · change localFloor v e b ≤ value v b (X b)
      rw [hXB, second_price hgb]
      have hy0 := hn b y
      simpa [value, hYL.2.2.symm] using (le_add_of_nonneg_right hy0 : v b g ≤ v b g + v b y)
    · change localFloor v e c ≤ value v c (X c)
      simpa [hXC, value] using localFloor_le_favorite he c
  exact ⟨X, c, hsc, hXC, hXS, hdis, hsizes, hfloor⟩


/-- At most four pure labels have been spent, so two distinct physical pure
pads remain. No prices or generic choice of phantom pads enter this lemma. -/
theorem two_two_spare_pair
    {v : Valuation} {e h g : Good} {W : Finset Good}
    (hs : ∀ i, SecondFavorite v e i ((![h, h, g, g] : Agent → Good) i))
    (hhg : h ≠ g) (hW : W ⊆ twoTwoPure e h g) (hcard : W.card ≤ 4) :
    ∃ x y : Good, x ∈ twoTwoPure e h g \ W ∧
      y ∈ twoTwoPure e h g \ W ∧ x ≠ y := by
  have hhe : h ≠ e := by simpa using (hs 0).1
  have hge : g ≠ e := by simpa using (hs 2).1
  let R := twoTwoPure e h g \ W
  have hRcard : 2 ≤ R.card := by
    dsimp [R]
    rw [Finset.card_sdiff_of_subset hW, twoTwoPure_card hhe.symm hge.symm hhg]
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < R.card by omega)
  have hErase : 0 < (R.erase x).card := by
    rw [Finset.card_erase_of_mem hx]
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hErase
  exact ⟨x, y, hx, Finset.mem_of_mem_erase hy, (Finset.mem_erase.mp hy).1.symm⟩

/-- Any weakly funded pure pair provides the exact local-seven entrance. -/
theorem two_two_pair_entry
    {v : Valuation} {e h g : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hhg : h ≠ g)
    (hs : ∀ i, SecondFavorite v e i ((![h, h, g, g] : Agent → Good) i))
    {s : Agent} {W : Finset Good}
    (hW : W ⊆ twoTwoPure e h g) (hWcard : W.card = 2)
    (hpaid : localFloor v e s ≤ value v s W) :
    LocalEntry v e (localFloor v e) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := two_two_spare_pair hs hhg hW (by omega)
  obtain ⟨X, r, hsr, hbare, hXS, hdis, hsizes, hfloor⟩ :=
    two_two_partial_packet_data hn he hhg hs hW hx hy hxy hpaid
  apply local_seven_of_disjoint_pairs hn (isLocalFloor_localFloor v e)
    hdis hbare ?_ hfloor
  intro i hir
  by_cases his : i = s
  · subst i
    simpa [hXS] using hWcard
  · exact hsizes i hir his

/-- A weakly funded pure triple gives local-eight when every other row's
actual pure pair heads are capped. The sponsor's self-tests use
nonnegativity, so no stronger self-head floor cap is assumed. -/
theorem two_two_triple_entry
    {v : Valuation} {e h g : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hhg : h ≠ g)
    (hs : ∀ i, SecondFavorite v e i ((![h, h, g, g] : Agent → Good) i))
    {s : Agent} {W : Finset Good}
    (hW : W ⊆ twoTwoPure e h g) (hWcard : W.card = 3)
    (hpaid : localFloor v e s ≤ value v s W)
    (hpair : ∀ (i : Agent), i ≠ s → ∀ U : Finset Good,
      U ⊆ twoTwoPure e h g → U.card = 2 →
      value v i U ≤ localFloor v e i) :
    LocalEntry v e (localFloor v e) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := two_two_spare_pair hs hhg hW (by omega)
  obtain ⟨X, r, hsr, hbare, hXS, hdis, hsizes, hfloor⟩ :=
    two_two_partial_packet_data hn he hhg hs hW hx hy hxy hpaid
  apply local_eight_of_disjoint_head_bills hn (isLocalFloor_localFloor v e)
    hdis hbare hsr ?_ hfloor ?_
  · intro i hir
    by_cases his : i = s
    · subst i
      simpa [hXS] using hWcard
    · simp [his, hsizes i hir his]
  · intro i his a ha
    rw [hXS] at ha ⊢
    apply hpair i his (W.erase a)
    · exact fun z hz => hW (Finset.mem_of_mem_erase hz)
    · rw [Finset.card_erase_of_mem ha, hWcard]

/-- The no-local-entry fallback for 2+2 second labels. Negating the two
physical entrance constructions supplies exactly the pure triple cap used
by the pinned quartet/five/whole-residue completion. -/
theorem two_two_second_no_entry_complete
    {v : Valuation} {e h g : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hhg : h ≠ g)
    (hs : ∀ i, SecondFavorite v e i ((![h, h, g, g] : Agent → Good) i))
    (hNo : ¬ LocalEntry v e (localFloor v e)) :
    HasCompleteEFX v := by
  have hpair : ∀ (i : Agent) (U : Finset Good),
      U ⊆ twoTwoPure e h g → U.card = 2 →
      value v i U < localFloor v e i := by
    intro i U hU hc
    apply lt_of_not_ge
    intro hp
    exact hNo (two_two_pair_entry hn he hhg hs hU hc hp)
  apply two_two_second_triple_cap_complete hn he hhg hs
  intro i W hW hc
  apply le_of_lt
  apply lt_of_not_ge
  intro hp
  exact hNo (two_two_triple_entry hn he hhg hs hW hc hp
    (fun j _ U hU hUc => (hpair j U hU hUc).le))

/-- The entire normalized 2+2 second-favourite case is conditional only on
the exact local insertion completion, not on the threshold master. -/
theorem two_two_second_complete
    (completeLocal : LocalCompletion)
    {v : Valuation} {e h g : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hhg : h ≠ g)
    (hs : ∀ i, SecondFavorite v e i ((![h, h, g, g] : Agent → Good) i)) :
    HasCompleteEFX v := by
  by_cases hentry : LocalEntry v e (localFloor v e)
  · exact completeLocal hn he (isLocalFloor_localFloor v e) hentry
  · exact two_two_second_no_entry_complete hn he hhg hs hentry

end Pro4AllShared
