import Pro4AllShared.Basic

/-!
# The 2+2 second-favourite pure-triple-cap branch

Pinned hand source:
common-favorite-two-plus-two-second-triple-cap.md at
21ec19824fc1bc2f7b8c2d1597c4aaee30ecfc24.

UNCHECKED SOURCE: exact Lean 4.36.0 / Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 were unavailable here.
No existence theorem is assumed in this file. The proof assigns all nine
physical goods in each of the quartet, five-set, and whole-residue branches.
-/

namespace Pro4AllShared

open EFXFourThird EFXThirdMethod.Foundation

def twoTwoPure (e h g : Good) : Finset Good :=
  Finset.univ \ {e, h, g}

@[simp] theorem mem_twoTwoPure (e h g x : Good) :
    x ∈ twoTwoPure e h g ↔ x ≠ e ∧ x ≠ h ∧ x ≠ g := by
  simp [twoTwoPure]

theorem twoTwoPure_card {e h g : Good}
    (heh : e ≠ h) (heg : e ≠ g) (hhg : h ≠ g) :
    (twoTwoPure e h g).card = 6 := by
  unfold twoTwoPure
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp [heh, heg, hhg]

def twoTwoHOwner (s : Agent) : Agent := (![1, 0, 0, 0] : Agent → Agent) s
def twoTwoGOwner (s : Agent) : Agent := (![2, 2, 3, 2] : Agent → Agent) s
def twoTwoEOwner (s : Agent) : Agent := (![3, 3, 1, 1] : Agent → Agent) s

/-- Deleting any one packet recipient leaves a distinct native owner of each
second label and one further row for the common favourite. -/
theorem twoTwo_roles (s : Agent) :
    s ≠ twoTwoHOwner s ∧ s ≠ twoTwoGOwner s ∧ s ≠ twoTwoEOwner s ∧
    twoTwoHOwner s ≠ twoTwoGOwner s ∧
    twoTwoHOwner s ≠ twoTwoEOwner s ∧
    twoTwoGOwner s ≠ twoTwoEOwner s ∧
    (∀ i : Agent, i = s ∨ i = twoTwoHOwner s ∨
      i = twoTwoGOwner s ∨ i = twoTwoEOwner s) := by
  fin_cases s <;> decide

theorem twoTwo_h_owner_native
    {v : Valuation} {e h g : Good}
    (hs : ∀ i, SecondFavorite v e i ((![h, h, g, g] : Agent → Good) i))
    (s : Agent) : SecondFavorite v e (twoTwoHOwner s) h := by
  fin_cases s
  · simpa [twoTwoHOwner] using hs 1
  · simpa [twoTwoHOwner] using hs 0
  · simpa [twoTwoHOwner] using hs 0
  · simpa [twoTwoHOwner] using hs 0

theorem twoTwo_g_owner_native
    {v : Valuation} {e h g : Good}
    (hs : ∀ i, SecondFavorite v e i ((![h, h, g, g] : Agent → Good) i))
    (s : Agent) : SecondFavorite v e (twoTwoGOwner s) g := by
  fin_cases s
  · simpa [twoTwoGOwner] using hs 2
  · simpa [twoTwoGOwner] using hs 2
  · simpa [twoTwoGOwner] using hs 3
  · simpa [twoTwoGOwner] using hs 2

def twoTwoPacketAllocation (s : Agent) (W A B : Finset Good)
    (e h g : Good) : Agent → Finset Good :=
  fun i => if i = s then W else if i = twoTwoHOwner s then insert h A
    else if i = twoTwoGOwner s then insert g B else {e}

/-- A literal packet layout with up to one pure pad on each surviving native
second label. If the pure packet is not itself funded, both reserves must be
bare, so its recipient only faces zero rival heads. -/
theorem two_two_packet_complete
    {v : Valuation} {e h g : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hhg : h ≠ g)
    (hs : ∀ i, SecondFavorite v e i ((![h, h, g, g] : Agent → Good) i))
    {s : Agent} {W A B : Finset Good}
    (hW : W ⊆ twoTwoPure e h g)
    (hpads : A ∪ B = twoTwoPure e h g \ W)
    (hAB : Disjoint A B) (hAsize : A.card ≤ 1) (hBsize : B.card ≤ 1)
    (hpay : localFloor v e s ≤ value v s W ∨ A = ∅ ∧ B = ∅)
    (hWheads : ∀ i, HeadBound v i W (localFloor v e i)) :
    HasCompleteEFX v := by
  classical
  let a := twoTwoHOwner s
  let b := twoTwoGOwner s
  let c := twoTwoEOwner s
  obtain ⟨hsa, hsb, hsc, hab, hac, hbc, hcover⟩ := twoTwo_roles s
  let X := twoTwoPacketAllocation s W A B e h g
  have hXS : X s = W := by simp [X, twoTwoPacketAllocation]
  have hXA : X a = insert h A := by
    simp [X, a, twoTwoPacketAllocation, hsa.symm]
  have hXB : X b = insert g B := by
    simp [X, b, twoTwoPacketAllocation, hsb.symm, hab.symm]
  have hXC : X c = {e} := by
    simp [X, c, twoTwoPacketAllocation, hsc.symm, hac.symm, hbc.symm]
  have hXA' : X (twoTwoHOwner s) = insert h A := hXA
  have hXB' : X (twoTwoGOwner s) = insert g B := hXB
  have hXC' : X (twoTwoEOwner s) = {e} := hXC
  have hha : SecondFavorite v e a h := twoTwo_h_owner_native hs s
  have hgb : SecondFavorite v e b g := twoTwo_g_owner_native hs s
  have heh : e ≠ h := hha.1.symm
  have heg : e ≠ g := hgb.1.symm
  have hA : A ⊆ twoTwoPure e h g := by
    intro x hx
    have hxU : x ∈ A ∪ B := Finset.mem_union.mpr (Or.inl hx)
    rw [hpads] at hxU
    exact (Finset.mem_sdiff.mp hxU).1
  have hB : B ⊆ twoTwoPure e h g := by
    intro x hx
    have hxU : x ∈ A ∪ B := Finset.mem_union.mpr (Or.inr hx)
    rw [hpads] at hxU
    exact (Finset.mem_sdiff.mp hxU).1
  have hWlabels (x : Good) (hx : x ∈ W) : x ≠ e ∧ x ≠ h ∧ x ≠ g :=
    (mem_twoTwoPure e h g x).mp (hW hx)
  have hAlabels (x : Good) (hx : x ∈ A) : x ≠ e ∧ x ≠ h ∧ x ≠ g :=
    (mem_twoTwoPure e h g x).mp (hA hx)
  have hBlabels (x : Good) (hx : x ∈ B) : x ≠ e ∧ x ≠ h ∧ x ≠ g :=
    (mem_twoTwoPure e h g x).mp (hB hx)
  have heW : e ∉ W := fun hx => (hWlabels e hx).1 rfl
  have hhW : h ∉ W := fun hx => (hWlabels h hx).2.1 rfl
  have hgW : g ∉ W := fun hx => (hWlabels g hx).2.2 rfl
  have heA : e ∉ A := fun hx => (hAlabels e hx).1 rfl
  have hhA : h ∉ A := fun hx => (hAlabels h hx).2.1 rfl
  have hgA : g ∉ A := fun hx => (hAlabels g hx).2.2 rfl
  have heB : e ∉ B := fun hx => (hBlabels e hx).1 rfl
  have hhB : h ∉ B := fun hx => (hBlabels h hx).2.1 rfl
  have hgB : g ∉ B := fun hx => (hBlabels g hx).2.2 rfl
  have hWA : Disjoint W A := by
    apply Finset.disjoint_left.mpr
    intro x hxW hxA
    have hxU : x ∈ A ∪ B := Finset.mem_union.mpr (Or.inl hxA)
    rw [hpads] at hxU
    exact (Finset.mem_sdiff.mp hxU).2 hxW
  have hWB : Disjoint W B := by
    apply Finset.disjoint_left.mpr
    intro x hxW hxB
    have hxU : x ∈ A ∪ B := Finset.mem_union.mpr (Or.inr hxB)
    rw [hpads] at hxU
    exact (Finset.mem_sdiff.mp hxU).2 hxW
  have hWHA : Disjoint W (insert h A) := by
    apply Finset.disjoint_left.mpr
    intro x hx hxI
    rcases Finset.mem_insert.mp hxI with hxh | hxA
    · exact hhW (hxh ▸ hx)
    · exact Finset.disjoint_left.mp hWA hx hxA
  have hWGB : Disjoint W (insert g B) := by
    apply Finset.disjoint_left.mpr
    intro x hx hxI
    rcases Finset.mem_insert.mp hxI with hxg | hxB
    · exact hgW (hxg ▸ hx)
    · exact Finset.disjoint_left.mp hWB hx hxB
  have hHAGB : Disjoint (insert h A) (insert g B) := by
    apply Finset.disjoint_left.mpr
    intro x hxA hxB
    rcases Finset.mem_insert.mp hxA with hxh | hxA
    · rcases Finset.mem_insert.mp hxB with hxg | hxB
      · exact hhg (hxh.symm.trans hxg)
      · exact hhB (hxh ▸ hxB)
    · rcases Finset.mem_insert.mp hxB with hxg | hxB
      · exact hgA (hxg ▸ hxA)
      · exact Finset.disjoint_left.mp hAB hxA hxB
  have hWE : Disjoint W ({e} : Finset Good) := by simpa using heW
  have hHAE : Disjoint (insert h A) ({e} : Finset Good) := by simp [heh, heA]
  have hGBE : Disjoint (insert g B) ({e} : Finset Good) := by simp [heg, heB]
  have hdis : ∀ i j : Agent, i ≠ j → Disjoint (X i) (X j) := by
    intro i j hij
    rcases hcover i with hi | hi | hi | hi <;> subst i <;>
      rcases hcover j with hj | hj | hj | hj <;> subst j <;>
      simp_all only [hXS, hXA, hXB, hXC, hXA', hXB', hXC', ne_eq, not_true_eq_false,
        hWHA, hWHA.symm, hWGB, hWGB.symm, hHAGB, hHAGB.symm,
        hWE, hWE.symm, hHAE, hHAE.symm, hGBE, hGBE.symm]
  have howner : ∀ x : Good, ∃ i : Agent, x ∈ X i := by
    intro x
    by_cases hxe : x = e
    · exact ⟨c, by simp [hXC, hxe]⟩
    by_cases hxh : x = h
    · exact ⟨a, by simp [hXA, hxh]⟩
    by_cases hxg : x = g
    · exact ⟨b, by simp [hXB, hxg]⟩
    by_cases hxW : x ∈ W
    · exact ⟨s, by simpa [hXS] using hxW⟩
    have hxP : x ∈ twoTwoPure e h g \ W := by
      simp [hxe, hxh, hxg, hxW]
    rw [← hpads] at hxP
    rcases Finset.mem_union.mp hxP with hxA | hxB
    · exact ⟨a, by simp [hXA, hxA]⟩
    · exact ⟨b, by simp [hXB, hxB]⟩
  have hcomplete : Complete X := complete_of_disjoint_cover hdis howner
  have hAfloor : localFloor v e a ≤ value v a (X a) := by
    rw [hXA, value_insert v a h A hhA, second_price hha]
    linarith [value_nonnegative v hn a A]
  have hBfloor : localFloor v e b ≤ value v b (X b) := by
    rw [hXB, value_insert v b g B hgB, second_price hgb]
    linarith [value_nonnegative v hn b B]
  have hCfloor : localFloor v e c ≤ value v c (X c) := by
    simpa [hXC, value] using localFloor_le_favorite he c
  have hotherfloor : ∀ i : Agent, i ≠ s → localFloor v e i ≤ value v i (X i) := by
    intro i his
    rcases hcover i with rfl | rfl | rfl | rfl
    · exact False.elim (his rfl)
    · exact hAfloor
    · exact hBfloor
    · exact hCfloor
  have hHAsize : (insert h A).card ≤ 2 := by
    rw [Finset.card_insert_of_notMem hhA]
    omega
  have hGBsize : (insert g B).card ≤ 2 := by
    rw [Finset.card_insert_of_notMem hgB]
    omega
  have heHA : e ∉ insert h A := by simp [heh, heA]
  have heGB : e ∉ insert g B := by simp [heg, heB]
  have hallheads : ∀ i j : Agent, HeadBound v i (X j) (localFloor v e i) := by
    intro i j
    rcases hcover j with rfl | rfl | rfl | rfl
    · simpa [hXS] using hWheads i
    · rw [hXA]
      exact pure_pair_head_le hn i (insert h A) heHA hHAsize
    · rw [hXB]
      exact pure_pair_head_le hn i (insert g B) heGB hGBsize
    · rw [hXC]
      intro x hx
      have hxe : x = e := Finset.mem_singleton.mp hx
      subst x
      simpa using localFloor_nonnegative hn e i
  refine ⟨X, hcomplete, ?_⟩
  intro i j x hx
  by_cases his : i = s
  · subst i
    rcases hpay with hpaid | ⟨hAempty, hBempty⟩
    · exact (hallheads s j x hx).trans (by simpa [hXS] using hpaid)
    · rcases hcover j with hj | hj | hj | hj <;> subst j
      · rw [hXS] at hx ⊢
        exact value_erase_le v hn s W x hx
      · have hxh : x = h := by simpa [hXA', hAempty] using hx
        subst x
        simpa [hXA', hAempty] using value_nonnegative v hn s (X s)
      · have hxg : x = g := by simpa [hXB', hBempty] using hx
        subst x
        simpa [hXB', hBempty] using value_nonnegative v hn s (X s)
      · have hxe : x = e := by simpa [hXC'] using hx
        subst x
        simpa [hXC'] using value_nonnegative v hn s (X s)
  · exact (hallheads i j x hx).trans (hotherfloor i his)

/-- The complete pinned 2+2-second-favourite pure-triple-cap theorem.
The packet sponsor is chosen first, and the native reserve owners survive
removing any possible sponsor because both second-label classes have size two. -/
theorem two_two_second_triple_cap_complete
    {v : Valuation} {e h g : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hhg : h ≠ g)
    (hs : ∀ i, SecondFavorite v e i ((![h, h, g, g] : Agent → Good) i))
    (htrip : ∀ (i : Agent) (W : Finset Good),
      W ⊆ twoTwoPure e h g → W.card = 3 →
      value v i W ≤ localFloor v e i) :
    HasCompleteEFX v := by
  classical
  let L := twoTwoPure e h g
  have hhe : h ≠ e := by simpa using (hs 0).1
  have hge : g ≠ e := by simpa using (hs 2).1
  have hLcard : L.card = 6 := twoTwoPure_card hhe.symm hge.symm hhg
  by_cases hfour : ∃ (s : Agent) (W : Finset Good),
      W ⊆ L ∧ W.card = 4 ∧ localFloor v e s ≤ value v s W
  · obtain ⟨s, W, hW, hWcard, hpaid⟩ := hfour
    let R := L \ W
    have hRcard : R.card = 2 := by
      dsimp [R]
      rw [Finset.card_sdiff_of_subset hW, hLcard, hWcard]
    obtain ⟨a, b, hab, hR⟩ := Finset.card_eq_two.mp hRcard
    apply two_two_packet_complete hn he hhg hs (s := s) (W := W)
      (A := {a}) (B := {b}) hW
    · simpa [R] using hR.symm
    · simp [hab]
    · simp
    · simp
    · exact Or.inl hpaid
    · intro i x hx
      apply htrip i (W.erase x)
      · exact fun z hz => hW (Finset.mem_of_mem_erase hz)
      · rw [Finset.card_erase_of_mem hx, hWcard]
  have hfourCap : ∀ (i : Agent) (W : Finset Good), W ⊆ L → W.card = 4 →
      value v i W < localFloor v e i := by
    intro i W hW hcard
    apply lt_of_not_ge
    intro hpaid
    exact hfour ⟨i, W, hW, hcard, hpaid⟩
  by_cases hfive : ∃ (s : Agent) (W : Finset Good),
      W ⊆ L ∧ W.card = 5 ∧ localFloor v e s ≤ value v s W
  · obtain ⟨s, W, hW, hWcard, hpaid⟩ := hfive
    let R := L \ W
    have hRcard : R.card = 1 := by
      dsimp [R]
      rw [Finset.card_sdiff_of_subset hW, hLcard, hWcard]
    obtain ⟨a, hR⟩ := Finset.card_eq_one.mp hRcard
    apply two_two_packet_complete hn he hhg hs (s := s) (W := W)
      (A := {a}) (B := ∅) hW
    · simpa [R] using hR.symm
    · simp
    · simp
    · simp
    · exact Or.inl hpaid
    · intro i x hx
      apply (hfourCap i (W.erase x) ?_ ?_).le
      · exact fun z hz => hW (Finset.mem_of_mem_erase hz)
      · rw [Finset.card_erase_of_mem hx, hWcard]
  have hfiveCap : ∀ (i : Agent) (W : Finset Good), W ⊆ L → W.card = 5 →
      value v i W < localFloor v e i := by
    intro i W hW hcard
    apply lt_of_not_ge
    intro hpaid
    exact hfive ⟨i, W, hW, hcard, hpaid⟩
  apply two_two_packet_complete hn he hhg hs (s := 0) (W := L)
    (A := ∅) (B := ∅) (by intro x hx; exact hx)
  · simp [L]
  · simp
  · simp
  · simp
  · exact Or.inr ⟨rfl, rfl⟩
  · intro i x hx
    apply (hfiveCap i (L.erase x) ?_ ?_).le
    · exact fun z hz => Finset.mem_of_mem_erase hz
    · rw [Finset.card_erase_of_mem hx, hLcard]

end Pro4AllShared
