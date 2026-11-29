import Pro22TwoClans.ReserveTripleMarkets
import Pro22TwoClans.CleanTriples

/-! Finite physical top subsets and shared-reserve stock.
Prices may tie; every statement is weak and every label remains physical.
                                     -/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

structure TopPhysicalSubset (v : Valuation) (i : Agent)
    (M : Finset Good) (n : ℕ) (T : Finset Good) : Prop where
  subset : T ⊆ M
  card : T.card = n
  greatest : ∀ U : Finset Good, U ⊆ M → U.card = n → value v i U ≤ value v i T

theorem exists_top_physical_subset (v : Valuation) (i : Agent)
    (M : Finset Good) (n : ℕ) (hcard : n ≤ M.card) :
    ∃ T, TopPhysicalSubset v i M n T := by
  classical
  obtain ⟨T₀,hT₀,hTc₀⟩ := Finset.exists_subset_card_eq hcard
  let C := M.powerset.filter (fun T => T.card = n)
  have hC : C.Nonempty :=
    ⟨T₀,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT₀,hTc₀⟩⟩
  obtain ⟨T,hT,hmax⟩ := Finset.exists_max_image C (value v i) hC
  obtain ⟨hTM,hTc⟩ := Finset.mem_filter.mp hT
  refine ⟨T,Finset.mem_powerset.mp hTM,hTc,?_⟩
  intro U hUM hUc
  exact hmax U (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hUM,hUc⟩)

theorem TopPhysicalSubset.rank {v : Valuation} {i : Agent}
    {M : Finset Good} {n : ℕ} {T : Finset Good}
    (h : TopPhysicalSubset v i M n T) {a b : Good}
    (ha : a ∈ T) (hb : b ∈ M) (hbT : b ∉ T) : v i b ≤ v i a := by
  classical
  let U := insert b (T.erase a)
  have hbE : b ∉ T.erase a := fun hh => hbT (Finset.mem_of_mem_erase hh)
  have hU : U ⊆ M := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact hb
    · exact h.subset (Finset.mem_of_mem_erase hg)
  have hUc : U.card = n := by
    rw [Finset.card_insert_of_notMem hbE,Finset.card_erase_of_mem ha,h.card]
    have hp : 0 < n := h.card ▸ Finset.card_pos.mpr ⟨a,ha⟩
    omega
  have hprice := h.greatest U hU hUc
  have ht := value_erase v i a T ha
  have hu := value_insert v i b (T.erase a) hbE
  change value v i (insert b (T.erase a)) ≤ value v i T at hprice
  linarith

/-- Every omitted price of a greatest n-set is no larger than some
physical omission of any other n-set. This is the exact finite turnover
fact used by the nonrecursive shared-reserve mirror. -/
theorem TopPhysicalSubset.omitted_le_old_omission
    {v : Valuation} {i : Agent} {M : Finset Good} {n : ℕ} {T S : Finset Good}
    (h : TopPhysicalSubset v i M n T) (hS : S ⊆ M) (hSc : S.card = n)
    {s : Good} (hsM : s ∈ M) (hsT : s ∉ T) :
    ∃ t ∈ M \ S, v i s ≤ v i t := by
  classical
  by_cases hsS : s ∈ S
  · have hex : ∃ t, t ∈ T ∧ t ∉ S := by
      by_contra! hn
      have hTS : T ⊆ S := hn
      have he : T = S := Finset.eq_of_subset_of_card_le hTS (by rw [h.card,hSc])
      exact hsT (by simpa only [he] using hsS)
    obtain ⟨t,htT,htS⟩ := hex
    exact ⟨t,Finset.mem_sdiff.mpr ⟨h.subset htT,htS⟩,h.rank htT hsM hsT⟩
  · exact ⟨s,Finset.mem_sdiff.mpr ⟨hsM,hsS⟩,le_rfl⟩

theorem TopPhysicalSubset.wide_heads
    {v : Valuation} {i : Agent} {M : Finset Good} {T : Finset Good}
    (h : TopPhysicalSubset v i M 3 T) {w : Good} (hwM : w ∈ M) (hwT : w ∉ T) :
    HeadBound v i (insert w T) (value v i T) := by
  intro g hg
  apply h.greatest ((insert w T).erase g)
  · intro s hs
    rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hs) with rfl | hs
    · exact hwM
    · exact h.subset hs
  · rw [Finset.card_erase_of_mem hg,Finset.card_insert_of_notMem hwT,h.card]

/-- Removing a paid triple and its disjoint physical pair from the
seven pure labels leaves exactly two distinct physical spares. -/
theorem pure_triple_pair_spares
    {x y : Good} (hxy : x ≠ y) {T E : Finset Good}
    (hT : T ⊆ pureGoods x y) (hE : E ⊆ pureGoods x y)
    (hTc : T.card = 3) (hEc : E.card = 2) (hd : Disjoint T E) :
    ∃ u w : Good, u ≠ w ∧ u ∉ E ∧ w ∉ E ∧
      ScalarStock (pureGoods x y) T (insert u (insert w E)) := by
  classical
  let R := pureGoods x y \ (T ∪ E)
  have hTEsub : T ∪ E ⊆ pureGoods x y := Finset.union_subset hT hE
  have hRc : R.card = 2 := by
    rw [Finset.card_sdiff_of_subset hTEsub,pureGoods_card hxy,
      Finset.card_union_of_disjoint hd,hTc,hEc]
  obtain ⟨u,w,huw,hR⟩ := Finset.card_eq_two.mp hRc
  have hRsub : ({u,w} : Finset Good) ⊆ pureGoods x y \ (T ∪ E) := by
    rw [← hR]
  have hpure (s : Good) (hs : s ∈ ({u,w} : Finset Good)) : s ∈ pureGoods x y :=
    (Finset.mem_sdiff.mp (hRsub hs)).1
  have hfreeT (s : Good) (hs : s ∈ ({u,w} : Finset Good)) : s ∉ T :=
    fun ht => (Finset.mem_sdiff.mp (hRsub hs)).2 (Finset.mem_union_left _ ht)
  have hfreeE (s : Good) (hs : s ∈ ({u,w} : Finset Good)) : s ∉ E :=
    fun he => (Finset.mem_sdiff.mp (hRsub hs)).2 (Finset.mem_union_right _ he)
  refine ⟨u,w,huw,hfreeE u (by simp),hfreeE w (by simp),?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro g hgT hg
    rcases Finset.mem_insert.mp hg with he | hg
    · exact hfreeT g (by simp [he]) hgT
    rcases Finset.mem_insert.mp hg with he | hg
    · exact hfreeT g (by simp [he]) hgT
    exact Finset.disjoint_left.mp hd hgT hg
  · ext g
    constructor
    · intro hg
      rcases Finset.mem_union.mp hg with hg | hg
      · exact hT hg
      rcases Finset.mem_insert.mp hg with he | hg
      · exact hpure g (by simp [he])
      rcases Finset.mem_insert.mp hg with he | hg
      · exact hpure g (by simp [he])
      · exact hE hg
    · intro hg
      by_cases ht : g ∈ T
      · exact Finset.mem_union_left _ ht
      by_cases he : g ∈ E
      · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he))
      have hgR : g ∈ R := Finset.mem_sdiff.mpr
        ⟨hg,fun hh => (Finset.mem_union.mp hh).elim ht he⟩
      rw [hR,Finset.mem_insert,Finset.mem_singleton] at hgR
      rcases hgR with rfl | rfl <;> simp

theorem exists_funded_triple_stock
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    {T E : Finset Good}
    (hT : T ⊆ pureGoods x y \ E) (hTc : T.card = 3)
    (hE : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 E)
    (hpay : v 0 x ≤ value v 0 T)
    (hcaps : PureCap v (twoClanAnchors x y) (pureGoods x y \ E) 2) :
    ∃ u w, FundedTripleStock v x y T E u w := by
  have hTL : T ⊆ pureGoods x y := fun _ hg => (Finset.mem_sdiff.mp (hT hg)).1
  have hd : Disjoint T E := Finset.disjoint_left.mpr
    (fun g hg he => (Finset.mem_sdiff.mp (hT hg)).2 he)
  obtain ⟨u,w,huw,huE,hwE,hs⟩ := pure_triple_pair_spares hxy hTL hE.1 hTc hE.2.1 hd
  refine ⟨u,w,hn,hxy,hp,hTc,hE.2.1,huw,huE,hwE,hs,hpay,hE.2.2,?_,?_⟩
  · intro i
    exact hcaps.head i T hT (by omega)
  · intro i
    apply hcaps i {u,w}
    · intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact Finset.mem_sdiff.mpr ⟨hs.right_subset (Finset.mem_insert_self _ _),huE⟩
      · have he : g = w := Finset.mem_singleton.mp hg
        subst g
        exact Finset.mem_sdiff.mpr
          ⟨hs.right_subset (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),hwE⟩
    · simp [huw]

/-- Head of T+w either is T itself or consists of w and an actual
two-good subset of T. This is a physical, not positive-price, split. -/
theorem wide_heads_from_pair_cap
    {v : Valuation} (i : Agent) {T : Finset Good} (hTc : T.card = 3)
    {w : Good} (hw : w ∉ T) (r b : ℝ)
    (hpair : ∀ P : Finset Good, P ⊆ T → P.card ≤ 2 → value v i P ≤ r)
    (hT : value v i T ≤ b) (hpad : r + v i w ≤ b) :
    HeadBound v i (insert w T) b := by
  intro g hg
  by_cases hgw : g = w
  · subst g
    simpa [hw] using hT
  have hgT : g ∈ T := (Finset.mem_insert.mp hg).resolve_left hgw
  have hhead : (insert w T).erase g = insert w (T.erase g) := by
    ext a
    simp only [Finset.mem_erase,Finset.mem_insert]
    aesop
  rw [hhead,value_insert v i w (T.erase g) (fun hh => hw (Finset.mem_of_mem_erase hh))]
  have hh := hpair (T.erase g) (Finset.erase_subset _ _)
    (by rw [Finset.card_erase_of_mem hgT,hTc])
  linarith

end Pro22TwoClans

