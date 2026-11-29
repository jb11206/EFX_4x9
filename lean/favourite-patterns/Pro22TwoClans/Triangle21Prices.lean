import Pro22TwoClans.Triangle21Setup

/-! Physical price lemmas for the same-clan 2+1 triangle, including the
single possible wide-head overage at its unique-edge row. UNCHECKED. -/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

/-- Cap a smaller pure set using its unpadded physical favorite when the
set has at most one member, and its actual no-payment premise at size two. -/
theorem small_unpaid_pure_value
    {v : Valuation} (hn : Nonnegative v) {x y : Good}
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (i : Agent) (P : Finset Good) (hP : P ⊆ pureGoods x y) (hc : P.card ≤ 2)
    (hno : ¬ NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i P) :
    value v i P ≤ v i (twoClanAnchors x y i) := by
  by_cases hs : P.card ≤ 1
  · have hnative := native_not_in_pure i hP
    have hh := small_bundle_head_le_favorite v hn i _ (hp i)
      (insert (twoClanAnchors x y i) P)
      (by rw [Finset.card_insert_of_notMem hnative]; omega)
      (twoClanAnchors x y i) (Finset.mem_insert_self _ _)
    simpa [hnative] using hh
  · by_contra! hbad
    exact hno ⟨hP,by omega,hbad.le⟩

/-- Promote the sole marked atom, or one physical tail if none is used,
to a dearer chosen mark. The other atoms remain actual tails. -/
theorem promote_bank_to_mark
    {v : Valuation} (i : Agent) {O T : Finset Good} {m r : Good} {n : ℕ}
    (hrO : r ∉ O) (hT : T ⊆ insert m O) (hTc : T.card = n) (hn : 0 < n)
    (hrm : v i m ≤ v i r) (hro : ∀ a ∈ O, v i a ≤ v i r) :
    ∃ U : Finset Good, U ⊆ insert r O ∧ U.card = n ∧ r ∈ U ∧ value v i T ≤ value v i U := by
  classical
  by_cases hrT : r ∈ T
  · have hU : T ⊆ insert r O := by
      intro g hg
      rcases Finset.mem_insert.mp (hT hg) with he | hgO
      · by_cases hmr : m = r
        · exact Finset.mem_insert.mpr (Or.inl (he.trans hmr))
        · have hrm' : r = m := (Finset.mem_insert.mp (hT hrT)).resolve_right hrO
          exact False.elim (hmr hrm'.symm)
      · exact Finset.mem_insert_of_mem hgO
    exact ⟨T,hU,hTc,hrT,le_rfl⟩
  have hchoose : ∃ a ∈ T, T.erase a ⊆ O ∧ v i a ≤ v i r := by
    by_cases hmT : m ∈ T
    · refine ⟨m,hmT,?_,hrm⟩
      intro g hg
      exact (Finset.mem_insert.mp (hT (Finset.mem_of_mem_erase hg))).resolve_left
        (Finset.mem_erase.mp hg).1
    · obtain ⟨a,ha⟩ := Finset.card_pos.mp (by rw [hTc]; exact hn)
      have hTO : T ⊆ O := by
        intro g hg
        rcases Finset.mem_insert.mp (hT hg) with he | he
        · exact False.elim (hmT (he ▸ hg))
        · exact he
      exact ⟨a,ha,(Finset.erase_subset _ _).trans hTO,hro a (hTO ha)⟩
  obtain ⟨a,ha,hErase,hprice⟩ := hchoose
  let U := insert r (T.erase a)
  have hrErase : r ∉ T.erase a := fun hh => hrT (Finset.mem_of_mem_erase hh)
  refine ⟨U,Finset.insert_subset_insert r hErase,?_,Finset.mem_insert_self _ _,?_⟩
  · rw [Finset.card_insert_of_notMem hrErase,Finset.card_erase_of_mem ha,hTc]
    omega
  · have ht := value_erase v i a T ha
    have hu := value_insert v i r (T.erase a) hrErase
    change value v i T ≤ value v i (insert r (T.erase a))
    linarith

namespace SameClanTriangle21

variable {v : Valuation} {x y r p q : Good}

theorem hub_free_zero_cap (h : SameClanTriangle21 v x y r p q)
    (P : Finset Good) (hP : P ⊆ pureGoods x y) (hc : P.card ≤ 2) (hr : r ∉ P) :
    value v 0 P ≤ v 0 x := by
  apply small_unpaid_pure_value h.nonnegative h.favorite 0 P hP hc
  intro hpaid
  rcases (h.paid_zero P).mp hpaid with he | he <;>
    exact hr (by rw [he]; simp)

theorem unique_pair_one_lt (h : SameClanTriangle21 v x y r p q)
    (P : Finset Good) (hP : P ⊆ pureGoods x y) (hc : P.card = 2)
    (hne : P ≠ ({p,q} : Finset Good)) : value v 1 P < v 1 x := by
  by_contra! hpaid
  exact hne ((h.paid_one P).mp ⟨hP,hc,hpaid⟩)

theorem outside_atom_pair_bounds (h : SameClanTriangle21 v x y r p q)
    {g : Good} (hg : g ∈ pureGoods x y \ ({p,q} : Finset Good)) :
    v 1 p + v 1 g ≤ v 1 x ∧ v 1 q + v 1 g ≤ v 1 x := by
  have hgL := (Finset.mem_sdiff.mp hg).1
  have hgE := (Finset.mem_sdiff.mp hg).2
  have hpg : p ≠ g := fun he => hgE (by simp [← he])
  have hqg : q ≠ g := fun he => hgE (by simp [← he])
  have bound (a : Good) (haL : a ∈ pureGoods x y) (hag : a ≠ g) :
      v 1 a + v 1 g ≤ v 1 x := by
    have hsub : ({a,g} : Finset Good) ⊆ pureGoods x y := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact haL
      · exact (Finset.mem_singleton.mp hz).symm ▸ hgL
    have hneq : ({a,g} : Finset Good) ≠ ({p,q} : Finset Good) := by
      intro he
      exact hgE (by rw [← he]; simp)
    have hh := (h.unique_pair_one_lt {a,g} hsub (by simp [hag]) hneq).le
    simpa only [value,Finset.sum_pair hag] using hh
  exact ⟨bound p h.p_pure hpg,bound q h.q_pure hqg⟩

/-- After the physical spare fails the paid-pair surplus gate, every
wide head containing that spare is natively capped at the unique-edge row.
Only deletion of the spare itself can expose the original triple whole. -/
theorem unique_pair_small_spare_width
    (h : SameClanTriangle21 v x y r p q) {T : Finset Good} {w : Good}
    (hT : T ⊆ pureGoods x y \ ({p,q} : Finset Good)) (hTc : T.card = 3)
    (hwT : w ∉ T) (hw : v 1 x + v 1 w < value v 1 ({p,q} : Finset Good))
    (b : ℝ) (hb : v 1 x ≤ b) (hTb : value v 1 T ≤ b) :
    HeadBound v 1 (insert w T) b := by
  intro g hg
  by_cases hgw : g = w
  · subst g
    simpa [hwT] using hTb
  have hgT : g ∈ T := (Finset.mem_insert.mp hg).resolve_left hgw
  have hc : (T.erase g).card = 2 := by rw [Finset.card_erase_of_mem hgT,hTc]
  obtain ⟨a,c,hac,hEq⟩ := Finset.card_eq_two.mp hc
  have haT : a ∈ T := Finset.mem_of_mem_erase (by rw [hEq]; simp)
  have hcT : c ∈ T := Finset.mem_of_mem_erase (by rw [hEq]; simp)
  have hpa := (h.outside_atom_pair_bounds (hT haT)).1
  have hqc := (h.outside_atom_pair_bounds (hT hcT)).2
  have hhead : (insert w T).erase g = insert w (T.erase g) := by
    ext z
    simp only [Finset.mem_erase,Finset.mem_insert]
    aesop
  rw [hhead,value_insert v 1 w (T.erase g)
    (fun hh => hwT (Finset.mem_of_mem_erase hh)),hEq]
  simp only [value,Finset.sum_pair hac]
  have hw' : v 1 x + v 1 w < v 1 p + v 1 q := by
    simpa only [value,Finset.sum_pair h.pq_ne] using hw
  linarith

theorem top_r_mem (h : SameClanTriangle21 v x y r p q) {T : Finset Good}
    (hT : TopPhysicalSubset v 0 (pureGoods x y \ ({p,q} : Finset Good)) 3 T) :
    r ∈ T := by
  classical
  by_contra hrT
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by rw [hT.card]; decide)
  have haL := (Finset.mem_sdiff.mp (hT.subset ha)).1
  have haE := (Finset.mem_sdiff.mp (hT.subset ha)).2
  have har : a ≠ r := fun he => hrT (he ▸ ha)
  have haO : a ∈ tails x y r p q := by
    apply Finset.mem_sdiff.mpr
    refine ⟨haL,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton]
    intro hh
    rcases hh with he | he | he
    · exact har he
    · exact haE (by simp [he])
    · exact haE (by simp [he])
  have hrM : r ∈ pureGoods x y \ ({p,q} : Finset Good) := by
    exact Finset.mem_sdiff.mpr ⟨h.r_pure,by simp [h.rp_ne,h.rq_ne]⟩
  exact (not_lt_of_ge (hT.rank ha hrM hrT)) (h.r_dominates_tail_zero haO)

theorem spare_tail_of_r_mem (h : SameClanTriangle21 v x y r p q)
    {T : Finset Good} {u w : Good} (s : FundedTripleStock v x y T {p,q} u w)
    (hrT : r ∈ T) :
    u ∈ tails x y r p q ∧ w ∈ tails x y r p q := by
  have hu := (SharedReserveContext.spare_in_pool s).1
  have hw := (SharedReserveContext.spare_in_pool s).2
  have each (a : Good) (ha : a ∈ (pureGoods x y \ ({p,q} : Finset Good)) \ T) :
      a ∈ tails x y r p q := by
    have haM := (Finset.mem_sdiff.mp ha).1
    have haT := (Finset.mem_sdiff.mp ha).2
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp haM).1,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton]
    intro hh
    rcases hh with he | he | he
    · exact haT (he.symm ▸ hrT)
    · exact (Finset.mem_sdiff.mp haM).2 (by simp [he])
    · exact (Finset.mem_sdiff.mp haM).2 (by simp [he])
  exact ⟨each u hu,each w hw⟩

end SameClanTriangle21
end Pro22TwoClans

