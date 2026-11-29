import Pro22TwoClans.CommonPaidEdge

/-!
Five-good pure complements of paid physical pairs.
The final failed-atom tests either complete literally or produce the exact
two-mark dominance used by the pinned scalar route. The funding pair need
not have a payer in both clans.
                                            
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

def CleanFourCap (v : Valuation) (x y : Good) (E : Finset Good) : Prop :=
  ∀ i (T : Finset Good), T ⊆ pureGoods x y \ E → T.card ≤ 4 →
    value v i T ≤ v i (twoClanAnchors x y i)

theorem pair_heads_from_atom_caps
    {v : Valuation} (i : Agent) {E : Finset Good} (hE : E.card = 2)
    (r : ℝ) (ha : ∀ g ∈ E, v i g ≤ r) :
    HeadBound v i E r := by
  intro g hg
  have hc : (E.erase g).card = 1 := by rw [Finset.card_erase_of_mem hg,hE]
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hc
  have hbE : b ∈ E := Finset.mem_of_mem_erase (by rw [hb]; simp)
  rw [hb]
  simpa [value] using ha b hbE

/-- A five-good complement and its physical pair, with the two active
owners in opposite clans. All actual spectator heads are bought from native
and both active cross-budgets are proved explicitly. -/
theorem clean_five_pair_guarded
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (E : Finset Good) (hEL : E ⊆ pureGoods x y) (hE : E.card = 2)
    (hcap : CleanFourCap v x y E) (i j : Agent)
    (hij : twoClanAnchors x y i ≠ twoClanAnchors x y j)
    (hi : ∀ g ∈ E, v i g ≤ value v i (pureGoods x y \ E))
    (hj : HeadBound v j (pureGoods x y \ E) (value v j E)) :
    HasCompleteEFX v := by
  let M := pureGoods x y \ E
  have hM : M.card = 5 := by
    rw [Finset.card_sdiff_of_subset hEL,pureGoods_card hxy,hE]
  have hML : M ⊆ pureGoods x y := Finset.sdiff_subset
  have hd : Disjoint M E := by
    apply Finset.disjoint_left.mpr
    intro g hg hgE
    exact (Finset.mem_sdiff.mp hg).2 hgE
  have hPure : M ∪ E ⊆ pureGoods x y := Finset.union_subset hML hEL
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := opposite_clan_roles hij
  apply complete_two_bare_banks_guarded hn hab hac had hbc hbd hcd
    M E (by omega) hd
    (native_not_in_pure (clanMate i) hPure)
    (native_not_in_pure (clanMate j) hPure)
    (by simpa only [clanMate_native] using hij)
  · intro k g hg
    exact hcap k (M.erase g) (Finset.erase_subset _ _)
      (by rw [Finset.card_erase_of_mem hg,hM])
  · intro k
    exact small_bundle_head_le_favorite v hn k _ (hp k) E (by omega)
  · exact pair_heads_from_atom_caps i hE _ hi
  · exact hj

/-- The terminal five-good normalization for an arbitrary actual paid
pair. If no owner accepts its exposed atoms from the complement, the pair's
greater physical atom strictly dominates all five complement goods at every
row. An opposite observer failing that test can itself take the pair whole. -/
theorem paid_pair_clean_five_complete_or_dominant
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (E : Finset Good)
    (hpaid : ∃ j, NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j E)
    (hcap : CleanFourCap v x y E) :
    HasCompleteEFX v ∨
      ∃ a b : Good, a ∈ pureGoods x y ∧ b ∈ pureGoods x y ∧ a ≠ b ∧
        ∀ i, value v i ((Finset.univ : Finset Good) \ {x,y,a,b}) <
          max (v i a) (v i b) := by
  classical
  obtain ⟨j,hj⟩ := hpaid
  let M := pureGoods x y \ E
  let accepts (i : Agent) := ∀ g ∈ E, v i g ≤ value v i M
  have hM : M.card = 5 := by
    rw [Finset.card_sdiff_of_subset hj.1,pureGoods_card hxy,hj.2.1]
  have hMcap (i : Agent) : HeadBound v i M (v i (twoClanAnchors x y i)) := by
    intro g hg
    exact hcap i (M.erase g) (Finset.erase_subset _ _)
      (by rw [Finset.card_erase_of_mem hg,hM])
  by_cases hopp : ∃ i, twoClanAnchors x y i ≠ twoClanAnchors x y j ∧ accepts i
  · obtain ⟨i,hij,hi⟩ := hopp
    exact Or.inl (clean_five_pair_guarded hn hxy hp E hj.1 hj.2.1 hcap i j hij hi
      (fun g hg => (hMcap j g hg).trans hj.2.2))
  by_cases hsome : ∃ i, accepts i
  · obtain ⟨i,hi⟩ := hsome
    have hinative : twoClanAnchors x y i = twoClanAnchors x y j := by
      by_contra hne
      exact hopp ⟨i,hne,hi⟩
    have other : ∃ k, twoClanAnchors x y k ≠ twoClanAnchors x y j := by
      fin_cases j
      · exact ⟨2,hxy.symm⟩
      · exact ⟨2,hxy.symm⟩
      · exact ⟨0,hxy⟩
      · exact ⟨0,hxy⟩
    obtain ⟨k,hkj⟩ := other
    have hki : twoClanAnchors x y i ≠ twoClanAnchors x y k := by
      rw [hinative]
      exact hkj.symm
    have hknot : ¬ accepts k := fun ha => hopp ⟨k,hkj,ha⟩
    have hkwhole : value v k M < value v k E := by
      by_contra! hle
      apply hknot
      intro g hg
      exact (Finset.single_le_sum (fun a _ => hn k a) hg).trans hle
    exact Or.inl (clean_five_pair_guarded hn hxy hp E hj.1 hj.2.1 hcap i k hki hi
      (fun g hg => (value_erase_le v hn k M g hg).trans hkwhole.le))
  right
  obtain ⟨a,b,hab,hEq⟩ := Finset.card_eq_two.mp hj.2.1
  have ha : a ∈ E := by simp [hEq]
  have hb : b ∈ E := by simp [hEq]
  have hMliteral : M = (Finset.univ : Finset Good) \ {x,y,a,b} := by
    ext g
    simp [M,pureGoods,hEq,and_assoc]
  refine ⟨a,b,hj.1 ha,hj.1 hb,hab,?_⟩
  intro i
  rw [← hMliteral]
  by_contra! hle
  apply hsome
  refine ⟨i,?_⟩
  intro g hg
  rw [hEq,Finset.mem_insert,Finset.mem_singleton] at hg
  rcases hg with rfl | rfl
  · exact (le_max_left _ _).trans hle
  · exact (le_max_right _ _).trans hle

/-- With all three clean five-good pool caps established, a physical paid
triangle completes. The three possible two-mark dominance residues cannot
coexist: the greatest triangle atom belongs to the complementary pool of
the other two marks. This closes the no-small-funded-pool regime without a
rank-alignment assumption. -/
theorem paid_triangle_clean_caps_complete
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (a b c : Good) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ pureGoods x y) (hb : b ∈ pureGoods x y) (hc : c ∈ pureGoods x y)
    (hpab : ∃ i, NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i {a,b})
    (hpac : ∃ i, NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i {a,c})
    (hpbc : ∃ i, NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i {b,c})
    (hcapab : CleanFourCap v x y {a,b})
    (hcapac : CleanFourCap v x y {a,c})
    (hcapbc : CleanFourCap v x y {b,c}) :
    HasCompleteEFX v := by
  classical
  by_contra hno
  have rejects (E : Finset Good)
      (hE : ∃ j, NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j E)
      (hcap : CleanFourCap v x y E)
      (i : Agent) : ¬ (∀ g ∈ E, v i g ≤ value v i (pureGoods x y \ E)) := by
    intro hacc
    obtain ⟨j,hj⟩ := hE
    by_cases hij : twoClanAnchors x y i ≠ twoClanAnchors x y j
    · apply hno
      apply clean_five_pair_guarded hn hxy hp E hj.1 hj.2.1 hcap i j hij hacc
      intro g hg
      have hM : (pureGoods x y \ E).card = 5 := by
        rw [Finset.card_sdiff_of_subset hj.1,pureGoods_card hxy,hj.2.1]
      exact (hcap j ((pureGoods x y \ E).erase g) (Finset.erase_subset _ _)
        (by rw [Finset.card_erase_of_mem hg,hM])).trans hj.2.2
    · have hsame : twoClanAnchors x y i = twoClanAnchors x y j := not_not.mp hij
      obtain ⟨k,hk⟩ : ∃ k, twoClanAnchors x y k ≠ twoClanAnchors x y j := by
        fin_cases j
        · exact ⟨2,hxy.symm⟩
        · exact ⟨2,hxy.symm⟩
        · exact ⟨0,hxy⟩
        · exact ⟨0,hxy⟩
      have hknot : ¬ (∀ g ∈ E, v k g ≤ value v k (pureGoods x y \ E)) := by
        intro hkacc
        apply hno
        apply clean_five_pair_guarded hn hxy hp E hj.1 hj.2.1 hcap k j hk hkacc
        intro g hg
        have hM : (pureGoods x y \ E).card = 5 := by
          rw [Finset.card_sdiff_of_subset hj.1,pureGoods_card hxy,hj.2.1]
        exact (hcap j ((pureGoods x y \ E).erase g) (Finset.erase_subset _ _)
          (by rw [Finset.card_erase_of_mem hg,hM])).trans hj.2.2
      have hwhole : value v k (pureGoods x y \ E) < value v k E := by
        by_contra! hle
        apply hknot
        intro g hg
        exact (Finset.single_le_sum (fun t _ => hn k t) hg).trans hle
      apply hno
      exact clean_five_pair_guarded hn hxy hp E hj.1 hj.2.1 hcap i k
        (by rw [hsame]; exact hk.symm) hacc
        (fun g hg => (value_erase_le v hn k _ g hg).trans hwhole.le)
  have atomPool (d : Good) (E : Finset Good) (hd : d ∈ pureGoods x y) (hdE : d ∉ E) :
      v 0 d ≤ value v 0 (pureGoods x y \ E) :=
    Finset.single_le_sum (fun g _ => hn 0 g) (Finset.mem_sdiff.mpr ⟨hd,hdE⟩)
  by_cases hba : v 0 b ≤ v 0 a
  · by_cases hca : v 0 c ≤ v 0 a
    · apply rejects {b,c} hpbc hcapbc 0
      have haM := atomPool a {b,c} ha (by simp [hab,hac])
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact hba.trans haM
      · have heq : g = c := Finset.mem_singleton.mp hg
        subst g
        exact hca.trans haM
    · apply rejects {a,b} hpab hcapab 0
      have hcM := atomPool c {a,b} hc (by simp [hac.symm,hbc.symm])
      have hac' : v 0 a ≤ v 0 c := (lt_of_not_ge hca).le
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact hac'.trans hcM
      · have heq : g = b := Finset.mem_singleton.mp hg
        subst g
        exact (hba.trans hac').trans hcM
  · have hab' : v 0 a ≤ v 0 b := (lt_of_not_ge hba).le
    by_cases hcb : v 0 c ≤ v 0 b
    · apply rejects {a,c} hpac hcapac 0
      have hbM := atomPool b {a,c} hb (by simp [hab.symm,hbc])
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact hab'.trans hbM
      · have heq : g = c := Finset.mem_singleton.mp hg
        subst g
        exact hcb.trans hbM
    · apply rejects {a,b} hpab hcapab 0
      have hcM := atomPool c {a,b} hc (by simp [hac.symm,hbc.symm])
      have hbc' : v 0 b ≤ v 0 c := (lt_of_not_ge hcb).le
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact (hab'.trans hbc').trans hcM
      · have heq : g = b := Finset.mem_singleton.mp hg
        subst g
        exact hbc'.trans hcM

end Pro22TwoClans

