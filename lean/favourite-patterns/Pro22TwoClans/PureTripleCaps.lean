import Pro22TwoClans.PureRecuts
import Pro22TwoClans.ScalarSeven
import EFXFourThird.RoleNormal

/-!
Complete all-four pure-three-cap subcase of the pinned 2+2 route.
Source: two-clans-pure-three-cap-complete.md at
21ec19824fc1bc2f7b8c2d1597c4aaee30ecfc24.

This proves scalar widths 2/5 and 3/4 at any row, and both strict-singleton
endgames, using actual physical subsets and deletions. Row permutations
never permute goods or alter the fixed physical favorite tie order.
UNCHECKED pending Lean 4.36.0 / Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

private theorem pureGoods_comm (x y : Good) :
    pureGoods y x = pureGoods x y := by
  ext g
  simp [pureGoods, or_comm]

private theorem cutter_role_permutation (x y : Good) (hxy : x ≠ y) (i : Agent) :
    ∃ (e : Equiv.Perm Agent) (a b : Good), a ≠ b ∧
      pureGoods a b = pureGoods x y ∧ e 1 = i ∧
      ∀ k, twoClanAnchors x y (e k) = twoClanAnchors a b k := by
  classical
  fin_cases i
  · refine ⟨Equiv.swap 0 1, x, y, hxy, rfl, by first | rfl | simp [Equiv.swap_apply_def], ?_⟩
    intro k
    fin_cases k <;> first | rfl | simp [twoClanAnchors,Equiv.swap_apply_def]
  · refine ⟨Equiv.refl Agent, x, y, hxy, rfl, rfl, ?_⟩
    intro k
    rfl
  · refine ⟨(Equiv.swap 0 3).trans (Equiv.swap 1 2),
      y, x, hxy.symm, pureGoods_comm x y, by first | rfl | simp [Equiv.swap_apply_def], ?_⟩
    intro k
    fin_cases k <;> first | rfl | simp [twoClanAnchors,Equiv.swap_apply_def]
  · refine ⟨(Equiv.swap 0 2).trans (Equiv.swap 1 3),
      y, x, hxy.symm, pureGoods_comm x y, by first | rfl | simp [Equiv.swap_apply_def], ?_⟩
    intro k
    fin_cases k <;> first | rfl | simp [twoClanAnchors,Equiv.swap_apply_def]

/-- The already proved literal scalar recuts can be used at any physical
row; only row roles and the names of the two clans are exchanged. -/
theorem pure_three_caps_scalar_any_row
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hcap : PureCap v (twoClanAnchors x y) (pureGoods x y) 3)
    (i : Agent) {P W : Finset Good}
    (hc : ScalarCut v i (pureGoods x y) P W)
    (hwidth : (P.card = 2 ∧ W.card = 5) ∨ (P.card = 3 ∧ W.card = 4)) :
    HasCompleteEFX v := by
  obtain ⟨e,a,b,hab,hL,hei,hanchor⟩ := cutter_role_permutation x y hxy i
  let w : Valuation := fun k g => v (e k) g
  have hwn : Nonnegative w := fun k g => hn (e k) g
  have hwcap : PureCap w (twoClanAnchors a b) (pureGoods a b) 3 := by
    intro k T hT hcard
    have hT' : T ⊆ pureGoods x y := by simpa only [hL] using hT
    have hh := hcap (e k) T hT' hcard
    simpa only [value, w, hanchor k] using hh
  have hwcut : ScalarCut w 1 (pureGoods a b) P W := by
    simpa only [ScalarCut, ScalarEFX, value, w, hei, hL] using hc
  apply unpermute_rows_complete_efx e
  change HasCompleteEFX w
  rcases hwidth with ⟨hP,hW⟩ | ⟨hP,hW⟩
  · exact pure_three_caps_scalar_two_five hwn hab hwcap hwcut hP hW
  · exact pure_three_caps_scalar_three_four hwn hab hwcap hwcut hP hW

/-- Strict dominance of every physical five-head of a six-good remainder
also bounds every subset of that remainder of size at most five. The
omitted physical label is chosen outside the actual subset. -/
theorem dominant_singleton_subset
    {v : Valuation} (hn : Nonnegative v) (i : Agent)
    (L : Finset Good) (hL : L.card = 7) (h : Good) (hh : h ∈ L)
    (hd : ∀ t ∈ L.erase h, value v i ((L.erase h).erase t) < v i h)
    (T : Finset Good) (hT : T ⊆ L.erase h) (hcard : T.card ≤ 5) :
    value v i T < v i h := by
  classical
  have hr : (L.erase h).card = 6 := by
    rw [Finset.card_erase_of_mem hh, hL]
  have unused : ∃ t ∈ L.erase h, t ∉ T := by
    by_contra! hf
    have hsub : L.erase h ⊆ T := fun t ht => hf t ht
    have hsize := Finset.card_le_card hsub
    rw [hr] at hsize
    omega
  obtain ⟨t,ht,htT⟩ := unused
  have hsub : T ⊆ (L.erase h).erase t := by
    intro g hg
    refine Finset.mem_erase.mpr ⟨?_, hT hg⟩
    intro he
    exact htT (he ▸ hg)
  exact (value_subset_monotone hn i hsub).trans_lt (hd t ht)

/-- Distinct strict singleton dominants at the two active opposite-clan
rows can be kept in their own pure packets of widths three and four.
The two bare native guards pay every pure head by the three-cap premise. -/
theorem pure_three_caps_two_dominants
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hcap : PureCap v (twoClanAnchors x y) (pureGoods x y) 3)
    (u w : Good) (hu : u ∈ pureGoods x y) (hw : w ∈ pureGoods x y)
    (huw : u ≠ w)
    (hdu : ∀ t ∈ (pureGoods x y).erase u,
      value v 1 (((pureGoods x y).erase u).erase t) < v 1 u)
    (hdw : ∀ t ∈ (pureGoods x y).erase w,
      value v 2 (((pureGoods x y).erase w).erase t) < v 2 w) :
    HasCompleteEFX v := by
  classical
  let L := pureGoods x y
  let R := L \ {u,w}
  have hpairL : ({u,w} : Finset Good) ⊆ L :=
    Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hw⟩
  have hpairCard : ({u,w} : Finset Good).card = 2 := by
    simp [Finset.card_insert_of_notMem, huw]
  have hR : R.card = 5 := by
    change (pureGoods x y \ {u,w}).card = 5
    rw [Finset.card_sdiff_of_subset hpairL, pureGoods_card hxy, hpairCard]
  obtain ⟨T,hTR,hTcard⟩ := Finset.exists_subset_card_eq
    (show 2 ≤ R.card by rw [hR]; decide)
  have hTL : T ⊆ L := fun _ ht => (Finset.mem_sdiff.mp (hTR ht)).1
  have huT : u ∉ T := by
    intro ht
    exact (Finset.mem_sdiff.mp (hTR ht)).2 (by simp)
  have hwT : w ∉ T := by
    intro ht
    exact (Finset.mem_sdiff.mp (hTR ht)).2 (by simp)
  let P := insert u T
  let Q := L \ P
  have hPL : P ⊆ L := Finset.insert_subset_iff.mpr ⟨hu, hTL⟩
  have hPc : P.card = 3 := by
    change (insert u T).card = 3
    rw [Finset.card_insert_of_notMem huT, hTcard]
  have hQc : Q.card = 4 := by
    change (pureGoods x y \ P).card = 4
    rw [Finset.card_sdiff_of_subset hPL, pureGoods_card hxy, hPc]
  have huP : u ∈ P := Finset.mem_insert_self u T
  have hwP : w ∉ P := by
    intro ht
    rcases Finset.mem_insert.mp ht with he | he
    · exact huw he.symm
    · exact hwT he
  have hwQ : w ∈ Q := Finset.mem_sdiff.mpr ⟨hw, hwP⟩
  have hs : ScalarStock (pureGoods x y) P Q := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro g hg hg'
      exact (Finset.mem_sdiff.mp hg').2 hg
    · ext g
      constructor
      · intro hg
        rcases Finset.mem_union.mp hg with h | h
        · exact hPL h
        · exact (Finset.mem_sdiff.mp h).1
      · intro hg
        by_cases hp : g ∈ P
        · exact Finset.mem_union_left Q hp
        · exact Finset.mem_union_right P (Finset.mem_sdiff.mpr ⟨hg,hp⟩)
  have hQavoid : Q ⊆ (pureGoods x y).erase u := by
    intro g hg
    refine Finset.mem_erase.mpr ⟨?_, hs.right_subset hg⟩
    intro he
    exact Finset.disjoint_left.mp hs.disjoint huP (he ▸ hg)
  have hPavoid : P ⊆ (pureGoods x y).erase w := by
    intro g hg
    refine Finset.mem_erase.mpr ⟨?_, hs.left_subset hg⟩
    intro he
    exact hwP (he ▸ hg)
  have hufloor : v 1 u ≤ value v 1 P :=
    Finset.single_le_sum (fun a _ => hn 1 a) huP
  have hwfloor : v 2 w ≤ value v 2 Q :=
    Finset.single_le_sum (fun a _ => hn 2 a) hwQ
  have h1Q : ∀ g ∈ Q, value v 1 (Q.erase g) ≤ value v 1 P := by
    intro g hg
    have hd := dominant_singleton_subset hn 1 (pureGoods x y)
      (pureGoods_card hxy) u hu hdu (Q.erase g)
      ((Finset.erase_subset _ _).trans hQavoid)
      (by rw [Finset.card_erase_of_mem hg,hQc]; decide)
    exact hd.le.trans hufloor
  have h2P : ∀ g ∈ P, value v 2 (P.erase g) ≤ value v 2 Q := by
    intro g hg
    have hd := dominant_singleton_subset hn 2 (pureGoods x y)
      (pureGoods_card hxy) w hw hdw (P.erase g)
      ((Finset.erase_subset _ _).trans hPavoid)
      (by rw [Finset.card_erase_of_mem hg,hPc]; decide)
    exact hd.le.trans hwfloor
  exact complete_pure_cut hn hxy hs
    (hcap.head 0 P hs.left_subset (by omega))
    (hcap.head 0 Q hs.right_subset (by omega))
    h1Q h2P
    (hcap.head 3 P hs.left_subset (by omega))
    (hcap.head 3 Q hs.right_subset (by omega))

private theorem opposite_active_role_permutation
    (x y : Good) (i j : Agent)
    (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3) :
    ∃ e : Equiv.Perm Agent, e 1 = i ∧ e 2 = j ∧
      ∀ k, twoClanAnchors x y (e k) = twoClanAnchors x y k := by
  classical
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · refine ⟨Equiv.swap 0 1, by first | rfl | simp [Equiv.swap_apply_def], by first | rfl | simp [Equiv.swap_apply_def], ?_⟩
    intro k
    fin_cases k <;> first | rfl | simp [twoClanAnchors,Equiv.swap_apply_def]
  · refine ⟨(Equiv.swap 0 1).trans (Equiv.swap 2 3), by first | rfl | simp [Equiv.swap_apply_def], by first | rfl | simp [Equiv.swap_apply_def], ?_⟩
    intro k
    fin_cases k <;> first | rfl | simp [twoClanAnchors,Equiv.swap_apply_def]
  · refine ⟨Equiv.refl Agent, rfl, rfl, ?_⟩
    intro k
    rfl
  · refine ⟨Equiv.swap 2 3, by first | rfl | simp [Equiv.swap_apply_def], by first | rfl | simp [Equiv.swap_apply_def], ?_⟩
    intro k
    fin_cases k <;> first | rfl | simp [twoClanAnchors,Equiv.swap_apply_def]

/-- The distinct-dominant endgame at any opposite-clan pair of rows. -/
theorem pure_three_caps_opposite_dominants
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hcap : PureCap v (twoClanAnchors x y) (pureGoods x y) 3)
    (i j : Agent) (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3)
    (u w : Good) (hu : u ∈ pureGoods x y) (hw : w ∈ pureGoods x y)
    (huw : u ≠ w)
    (hdu : ∀ t ∈ (pureGoods x y).erase u,
      value v i (((pureGoods x y).erase u).erase t) < v i u)
    (hdw : ∀ t ∈ (pureGoods x y).erase w,
      value v j (((pureGoods x y).erase w).erase t) < v j w) :
    HasCompleteEFX v := by
  obtain ⟨e,hei,hej,hanchor⟩ := opposite_active_role_permutation x y i j hi hj
  let z : Valuation := fun k g => v (e k) g
  have hzn : Nonnegative z := fun k g => hn (e k) g
  have hzcap : PureCap z (twoClanAnchors x y) (pureGoods x y) 3 := by
    intro k T hT hcard
    have hh := hcap (e k) T hT hcard
    simpa only [value, z, hanchor k] using hh
  have hzdu : ∀ t ∈ (pureGoods x y).erase u,
      value z 1 (((pureGoods x y).erase u).erase t) < z 1 u := by
    intro t ht
    simpa only [value, z, hei] using hdu t ht
  have hzdw : ∀ t ∈ (pureGoods x y).erase w,
      value z 2 (((pureGoods x y).erase w).erase t) < z 2 w := by
    intro t ht
    simpa only [value, z, hej] using hdw t ht
  exact unpermute_rows_complete_efx e
    (pure_three_caps_two_dominants hzn hxy hzcap u w hu hw huw hzdu hzdw)

/-- If all four rows have the same strict pure singleton dominant, give
that good bare to row 1, its six-good complement to row 2, and the two
native favorites bare to rows 0 and 3. -/
theorem complete_common_pure_dominant
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (h : Good) (hh : h ∈ pureGoods x y)
    (hd : ∀ i t, t ∈ (pureGoods x y).erase h →
      value v i (((pureGoods x y).erase h).erase t) < v i h) :
    HasCompleteEFX v := by
  let R := (pureGoods x y).erase h
  have hs : ScalarStock (pureGoods x y) {h} R := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro g hg hg'
      have he : g = h := Finset.mem_singleton.mp hg
      exact (Finset.mem_erase.mp hg').1 he
    · ext g
      change g ∈ ({h} : Finset Good) ∪ (pureGoods x y).erase h ↔
        g ∈ pureGoods x y
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
      constructor
      · intro hg
        rcases hg with he | hg
        · exact he.symm ▸ hh
        · exact hg.2
      · intro hg
        by_cases he : g = h
        · exact Or.inl he
        · exact Or.inr ⟨he,hg⟩
  have singleton_head (i : Agent) (g : Good) (hg : g ∈ ({h} : Finset Good)) :
      value v i (({h} : Finset Good).erase g) = 0 := by
    have he : g = h := Finset.mem_singleton.mp hg
    subst g
    simp
  apply complete_pure_cut hn hxy hs
  · intro g hg
    rw [singleton_head 0 g hg]
    exact hn 0 x
  · intro g hg
    exact (hd 0 g hg).le.trans (hp 0 h)
  · intro g hg
    simpa [value] using (hd 1 g hg).le
  · intro g hg
    rw [singleton_head 2 g hg]
    exact value_nonnegative v hn 2 R
  · intro g hg
    rw [singleton_head 3 g hg]
    exact hn 3 y
  · intro g hg
    exact (hd 3 g hg).le.trans (hp 3 h)

/-- Entire all-four pure-three-cap branch of the pinned physical 2+2
proof, including every scalar width, ties, and physical zero deletions.
This theorem has no unfinished-route parameter. -/
theorem complete_of_pure_three_caps
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (hcap : PureCap v (twoClanAnchors x y) (pureGoods x y) 3) :
    HasCompleteEFX v := by
  classical
  by_cases hscalar : ∃ (i : Agent) (P W : Finset Good),
      ScalarCut v i (pureGoods x y) P W ∧
      ((P.card = 2 ∧ W.card = 5) ∨ (P.card = 3 ∧ W.card = 4))
  · obtain ⟨i,P,W,hcut,hwidth⟩ := hscalar
    exact pure_three_caps_scalar_any_row hn hxy hcap i hcut hwidth
  have hdoms : ∀ i : Agent, ∃ h ∈ pureGoods x y,
      ∀ t ∈ (pureGoods x y).erase h,
        value v i (((pureGoods x y).erase h).erase t) < v i h := by
    intro i
    rcases scalar_seven_or_strict_singleton v hn i (pureGoods x y)
      (pureGoods_card hxy) with hs | hd
    · obtain ⟨P,W,hcut,hwidth⟩ := hs
      exact False.elim (hscalar ⟨i,P,W,hcut,hwidth⟩)
    · exact hd
  choose h hmem hdom using hdoms
  by_cases hdifferent : ∃ i j : Agent,
      (i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3) ∧ h i ≠ h j
  · obtain ⟨i,j,hi,hj,hne⟩ := hdifferent
    exact pure_three_caps_opposite_dominants hn hxy hcap i j hi hj
      (h i) (h j) (hmem i) (hmem j) hne (hdom i) (hdom j)
  have sameAcross (i j : Agent) (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3) :
      h i = h j := by
    by_contra hh
    exact hdifferent ⟨i,j,hi,hj,hh⟩
  have hevery (i : Agent) : h i = h 0 := by
    fin_cases i
    · rfl
    · exact (sameAcross 1 2 (Or.inr rfl) (Or.inl rfl)).trans
        (sameAcross 0 2 (Or.inl rfl) (Or.inl rfl)).symm
    · exact (sameAcross 0 2 (Or.inl rfl) (Or.inl rfl)).symm
    · exact (sameAcross 0 3 (Or.inl rfl) (Or.inr rfl)).symm
  apply complete_common_pure_dominant hn hxy hp (h 0) (hmem 0)
  intro i t ht
  have ht' : t ∈ (pureGoods x y).erase (h i) := by
    simpa only [hevery i] using ht
  simpa only [hevery i] using hdom i t ht'

end Pro22TwoClans

