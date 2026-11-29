import Pro22TwoClans.AnchoredScalar
import Pro22TwoClans.PacketMarkets

/-! Minimum-depth actual native quotes for the wrong-clan triangle's
paid-three scalar recut. UNCHECKED pending pinned replay. -/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

/-- Minimum physical depth, not minimum positive-price depth. The base
and its deletion are explicitly tested, including a zero-valued base. -/
theorem exists_minimal_anchor_quote
    {v : Valuation} (hn : Nonnegative v) (J : Finset Agent)
    (b : Agent → ℝ) (x : Good) (V : Finset Good) (hx : x ∉ V)
    (hbase : ∀ i ∈ J, v i x ≤ b i)
    (hpure : ∀ i ∈ J, value v i V ≤ b i)
    (hbad : ∃ i ∈ J, ∃ g ∈ insert x V,
      b i < value v i ((insert x V).erase g)) :
    ∃ Z : Finset Good, Z ⊆ V ∧ 1 ≤ Z.card ∧ Z.card < V.card ∧
      (∃ i ∈ J, b i < value v i (insert x Z)) ∧
      ∀ i ∈ J, HeadBound v i (insert x Z) (b i) := by
  classical
  obtain ⟨i,hi,g,hg,hdebt⟩ := hbad
  have hgV : g ∈ V := by
    rcases Finset.mem_insert.mp hg with rfl | hmem
    · have h := hpure i hi
      rw [Finset.erase_insert hx] at hdebt
      exact False.elim ((not_lt_of_ge h) hdebt)
    · exact hmem
  have hgx : g ≠ x := fun he => hx (he ▸ hgV)
  have hhead : (insert x V).erase g = insert x (V.erase g) := by
    ext t
    simp only [Finset.mem_erase,Finset.mem_insert]
    aesop
  let E := V.powerset.filter (fun Z : Finset Good =>
    ∃ i ∈ J, b i < value v i (insert x Z))
  have hE (Z : Finset Good) : Z ∈ E ↔ Z ⊆ V ∧
      ∃ i ∈ J, b i < value v i (insert x Z) := by simp [E]
  have hseed : V.erase g ∈ E := (hE _).mpr
    ⟨Finset.erase_subset _ _,i,hi,by simpa [hhead] using hdebt⟩
  obtain ⟨Z,hZ,hmin⟩ := Finset.exists_min_image E Finset.card ⟨V.erase g,hseed⟩
  obtain ⟨hZV,hquote⟩ := (hE Z).mp hZ
  have hZcard : Z.card < V.card := by
    have h := hmin (V.erase g) hseed
    rw [Finset.card_erase_of_mem hgV] at h
    have hpos := Finset.card_pos.mpr ⟨g,hgV⟩
    omega
  have hZpos : 1 ≤ Z.card := by
    by_contra! hzero
    have he : Z = ∅ := Finset.card_eq_zero.mp (by omega)
    obtain ⟨k,hk,hq⟩ := hquote
    simp [he,value] at hq
    exact (not_lt_of_ge (hbase k hk)) hq
  have hxZ : x ∉ Z := fun hh => hx (hZV hh)
  refine ⟨Z,hZV,hZpos,hZcard,hquote,?_⟩
  intro k hk a ha
  rcases Finset.mem_insert.mp ha with rfl | haZ
  · rw [Finset.erase_insert hxZ]
    exact (value_subset_monotone hn k hZV).trans (hpure k hk)
  · have hax : a ≠ x := fun he => hxZ (he ▸ haZ)
    have he : (insert x Z).erase a = insert x (Z.erase a) := by
      ext t
      simp only [Finset.mem_erase,Finset.mem_insert]
      aesop
    rw [he]
    by_contra! hq
    have hm : Z.erase a ∈ E := (hE _).mpr
      ⟨(Finset.erase_subset _ _).trans hZV,k,hk,hq⟩
    have hh := hmin (Z.erase a) hm
    rw [Finset.card_erase_of_mem haZ] at hh
    have hp := Finset.card_pos.mpr ⟨a,haZ⟩
    omega

/-- Expose the actual outside-label split in a cut that keeps h and e
apart. This is a physical equality, not only equality of bundle prices. -/
theorem separated_scalar_outsider_view
    (h e : Good) (O N W : Finset Good) (hhO : h ∉ O)
    (hs : ScalarStock (insert h (insert e O)) N W)
    (hhN : h ∈ N) (heW : e ∈ W) :
    ∃ V : Finset Good, V ⊆ O ∧ N = insert h V ∧ W = insert e (O \ V) := by
  let V := N.erase h
  have heN : e ∉ N := fun he => Finset.disjoint_left.mp hs.disjoint he heW
  have hVO : V ⊆ O := by
    intro g hg
    have hgN := Finset.mem_of_mem_erase hg
    have hgS := hs.left_subset hgN
    rcases Finset.mem_insert.mp hgS with hgh | hgS
    · exact False.elim ((Finset.mem_erase.mp hg).1 hgh)
    rcases Finset.mem_insert.mp hgS with hge | hgO
    · exact False.elim (heN (hge ▸ hgN))
    · exact hgO
  have hN : N = insert h V := (Finset.insert_erase hhN).symm
  have hW : W = insert e (O \ V) := by
    ext g
    constructor
    · intro hg
      have hgS := hs.right_subset hg
      rcases Finset.mem_insert.mp hgS with hgh | hgS
      · exact False.elim (Finset.disjoint_left.mp hs.disjoint hhN (hgh ▸ hg))
      rcases Finset.mem_insert.mp hgS with hge | hgO
      · exact Finset.mem_insert.mpr (Or.inl hge)
      · apply Finset.mem_insert_of_mem
        refine Finset.mem_sdiff.mpr ⟨hgO,?_⟩
        intro hgV
        exact Finset.disjoint_left.mp hs.disjoint (Finset.mem_of_mem_erase hgV) hg
    · intro hg
      rcases Finset.mem_insert.mp hg with rfl | hgO
      · exact heW
      have hgS : g ∈ insert h (insert e O) :=
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_sdiff.mp hgO).1)
      rw [← hs.union_eq] at hgS
      rcases Finset.mem_union.mp hgS with hgN | hgW
      · have hgh : g ≠ h := fun heq => hhO (heq ▸ (Finset.mem_sdiff.mp hgO).1)
        exact False.elim ((Finset.mem_sdiff.mp hgO).2 (Finset.mem_erase.mpr ⟨hgh,hgN⟩))
      · exact hgW
  exact ⟨V,hVO,hN,hW⟩

/-- Physical complete stock for any split of four outsiders between
the native x and the one pure mark e, with the complementary pure pair. -/
theorem anchored_outsider_complete_stock
    {x y e : Good} (hxy : x ≠ y) (O P V : Finset Good)
    (hs : ScalarStock (pureGoods x y) (insert e O) P)
    (heO : e ∉ O) (hV : V ⊆ O) :
    Complete (![insert x V,insert e (O \ V),P,{y}] : Agent → Finset Good) := by
  have hxp : x ∉ insert e O := fun hh => (mem_pureGoods.mp (hs.left_subset hh)).1 rfl
  have hxe : x ≠ e := by intro heq; exact hxp (by simp [heq])
  have hxO : x ∉ O := fun hh => hxp (Finset.mem_insert_of_mem hh)
  have hxV : x ∉ V := fun hh => hxO (hV hh)
  have heV : e ∉ V := fun hh => heO (hV hh)
  have hold : ScalarStock (insert x (insert e O)) {x} (insert e O) := by
    constructor
    · simp [hxp]
    · simpa using Finset.insert_comm e x O
  have hnew : ScalarStock (insert x (insert e O))
      (insert x V) (insert e (O \ V)) := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro g hg hg'
      rcases Finset.mem_insert.mp hg with rfl | hgV
      · rcases Finset.mem_insert.mp hg' with heq | hgO
        · exact hxe heq
        · exact hxO (Finset.mem_sdiff.mp hgO).1
      · rcases Finset.mem_insert.mp hg' with heq | hgO
        · exact heV (heq ▸ hgV)
        · exact (Finset.mem_sdiff.mp hgO).2 hgV
    · ext g
      constructor
      · intro hg
        rcases Finset.mem_union.mp hg with hg | hg
        · rcases Finset.mem_insert.mp hg with rfl | hgV
          · simp
          · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hV hgV))
        · exact Finset.mem_insert_of_mem (Finset.insert_subset_insert e Finset.sdiff_subset hg)
      · intro hg
        rcases Finset.mem_insert.mp hg with rfl | hg
        · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
        rcases Finset.mem_insert.mp hg with rfl | hgO
        · exact Finset.mem_union_right _ (Finset.mem_insert_self _ _)
        by_cases hgV : g ∈ V
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem hgV)
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
            (Finset.mem_sdiff.mpr ⟨hgO,hgV⟩))
  exact complete_recut_first_two (pure_partition_complete hxy hs) hold hnew

/-- General literal verification for three physical packets and one bare
anchor; it is useful when an owner pays heads without buying rival wholes. -/
theorem complete_three_packets_bare_by_budgets
    {v : Valuation} (hn : Nonnegative v)
    (A B C : Finset Good) (y : Good) (X : Agent → Finset Good)
    (hc : Complete X)
    (hblocks : ∀ j, X j = A ∨ X j = B ∨ X j = C ∨ X j = {y})
    (hA : ∀ i, HeadBound v i A (value v i (X i)))
    (hB : ∀ i, HeadBound v i B (value v i (X i)))
    (hC : ∀ i, HeadBound v i C (value v i (X i))) :
    HasCompleteEFX v := by
  refine ⟨X,hc,?_⟩
  intro i j g hg
  rcases hblocks j with he | he | he | he
  · rw [he] at hg ⊢
    exact hA i g hg
  · rw [he] at hg ⊢
    exact hB i g hg
  · rw [he] at hg ⊢
    exact hC i g hg
  · rw [he] at hg ⊢
    have heq : g = y := Finset.mem_singleton.mp hg
    subst g
    simpa [value] using value_nonnegative v hn i (X i)

end Pro22TwoClans

