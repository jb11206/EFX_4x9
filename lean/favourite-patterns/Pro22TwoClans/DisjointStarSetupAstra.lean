import Pro22TwoClans.SharedStarLargeSetup

/-! Disjoint native leaf markets, in the remaining one-empty-clan physical
star of the pinned 2+2 proof. No valuation is perturbed here. -/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

structure DisjointNativeStar (v : Valuation) (x y r : Good) : Prop where
  nonnegative : Nonnegative v
  distinct : x ≠ y
  favorite : ∀ i, Favorite v i (twoClanAnchors x y i)
  hub_pure : r ∈ pureGoods x y
  star : ∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), r ∈ P
  foreign_pairs : ∀ i : Agent, i = 2 ∨ i = 3 →
    ∀ P : Finset Good, P ⊆ pureGoods x y → P.card ≤ 2 → value v i P ≤ v i y
  nonempty_zero : (starLeaves v x y r 0).Nonempty
  nonempty_one : (starLeaves v x y r 1).Nonempty
  disjoint : Disjoint (starLeaves v x y r 0) (starLeaves v x y r 1)

namespace DisjointNativeStar

variable {v : Valuation} {x y r : Good}

theorem outside_card (h : DisjointNativeStar v x y r) :
    (starOutside x y r).card = 6 := by
  rw [starOutside,Finset.card_erase_of_mem h.hub_pure,pureGoods_card h.distinct]

theorem intersect (h : DisjointNativeStar v x y r) :
    ∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
    ∀ Q ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), ∃ g, g ∈ P ∧ g ∈ Q :=
  fun P hP Q hQ => ⟨r,h.star P hP,h.star Q hQ⟩

theorem leaves_subset (h : DisjointNativeStar v x y r) (i : Agent) :
    starLeaves v x y r i ⊆ starOutside x y r := by
  intro a ha
  obtain ⟨haL,har,_⟩ := mem_starLeaves.mp ha
  exact Finset.mem_erase.mpr ⟨har,haL⟩

theorem outside_pairs (h : DisjointNativeStar v x y r) :
    PureCap v (twoClanAnchors x y) (starOutside x y r) 2 := by
  intro i P hP hc
  apply small_unpaid_pure_value h.nonnegative h.favorite i P
    (fun g hg => Finset.mem_of_mem_erase (hP hg)) hc
  intro hp
  have hrP := h.star P (mem_paidSupport.mpr ⟨i,hp⟩)
  exact (Finset.mem_erase.mp (hP hrP)).1 rfl

theorem leaf_pair (h : DisjointNativeStar v x y r)
    {i : Agent} {q : Good} (hq : q ∈ starLeaves v x y r i) :
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i {r,q} :=
  (mem_starLeaves.mp hq).2.2

theorem leaf_pair_support (h : DisjointNativeStar v x y r)
    {i : Agent} {q : Good} (hq : q ∈ starLeaves v x y r i) :
    ({r,q} : Finset Good) ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y) :=
  mem_paidSupport.mpr ⟨i,h.leaf_pair hq⟩

theorem unpaid_leaf_strict (h : DisjointNativeStar v x y r)
    (i : Agent) {a : Good} (ha : a ∈ starOutside x y r)
    (hna : a ∉ starLeaves v x y r i) :
    value v i ({r,a} : Finset Good) < v i (twoClanAnchors x y i) := by
  by_contra! hb
  have har := (Finset.mem_erase.mp ha).1
  apply hna
  refine mem_starLeaves.mpr ⟨Finset.mem_of_mem_erase ha,har,?_,by simp [har.symm],hb⟩
  intro g hg
  rcases Finset.mem_insert.mp hg with rfl | hg
  · exact h.hub_pure
  · exact (Finset.mem_singleton.mp hg).symm ▸ Finset.mem_of_mem_erase ha

theorem paid_leaf_strict (h : DisjointNativeStar v x y r)
    (i : Agent) {a b : Good} (ha : a ∈ starLeaves v x y r i)
    (hb : b ∈ starOutside x y r) (hnb : b ∉ starLeaves v x y r i) :
    v i b < v i a := by
  have hra := (mem_starLeaves.mp ha).2.1.symm
  have hrb := (Finset.mem_erase.mp hb).1.symm
  have hh := (h.leaf_pair ha).2.2
  have hh' := h.unpaid_leaf_strict i hb hnb
  simp only [value,Finset.sum_pair hra] at hh
  simp only [value,Finset.sum_pair hrb] at hh'
  linarith

theorem top_market_comparable (h : DisjointNativeStar v x y r)
    {i : Agent} {n : ℕ} {T : Finset Good}
    (hT : TopPhysicalSubset v i (starOutside x y r) n T) :
    starLeaves v x y r i ⊆ T ∨ T ⊆ starLeaves v x y r i := by
  classical
  by_cases hh : starLeaves v x y r i ⊆ T
  · exact Or.inl hh
  right
  intro b hb
  by_contra hnb
  obtain ⟨a,ha,hna⟩ : ∃ a, a ∈ starLeaves v x y r i ∧ a ∉ T := by
    by_contra! hn
    exact hh hn
  have hrank := hT.rank hb (h.leaves_subset i ha) hna
  exact (not_le_of_gt (h.paid_leaf_strict i ha (hT.subset hb) hnb)) hrank

/-- A three-set omits a mate leaf when each of the disjoint markets has at
least two physical labels; if either market has at least three, it omits
at least two mate leaves. -/
theorem omitted_mate_leaf_budget (h : DisjointNativeStar v x y r)
    {i j : Agent} {T : Finset Good}
    (hi : 2 ≤ (starLeaves v x y r i).card)
    (hj : 2 ≤ (starLeaves v x y r j).card)
    (hd : Disjoint (starLeaves v x y r i) (starLeaves v x y r j))
    (hT : TopPhysicalSubset v i (starOutside x y r) 3 T) :
    1 ≤ (starLeaves v x y r j \ T).card ∧
      ((3 ≤ (starLeaves v x y r i).card ∨ 3 ≤ (starLeaves v x y r j).card) →
        2 ≤ (starLeaves v x y r j \ T).card) := by
  classical
  let A := starLeaves v x y r i
  let B := starLeaves v x y r j
  have part := Finset.card_sdiff_add_card_inter B T
  have incomparable (hTA : T ⊆ A) : (B ∩ T).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact Finset.disjoint_left.mp hd (hTA (Finset.mem_inter.mp ha).2) (Finset.mem_inter.mp ha).1
  rcases h.top_market_comparable hT with hAT | hTA
  · have hin : B ∩ T ⊆ T \ A := by
      intro k hk
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hk).2,fun ha =>
        Finset.disjoint_left.mp hd ha (Finset.mem_inter.mp hk).1⟩
    have hle := Finset.card_le_card hin
    have ht := Finset.card_sdiff_add_card_eq_card hAT
    change (T \ A).card + A.card = T.card at ht
    change 2 ≤ A.card at hi
    change 2 ≤ B.card at hj
    rw [hT.card] at ht
    constructor
    · change 1 ≤ (B \ T).card
      omega
    · intro hm
      change 2 ≤ (B \ T).card
      change 3 ≤ A.card ∨ 3 ≤ B.card at hm
      omega
  · have hz := incomparable hTA
    change 2 ≤ B.card at hj
    constructor
    · change 1 ≤ (B \ T).card
      omega
    · intro _
      change 2 ≤ (B \ T).card
      omega

end DisjointNativeStar
end Pro22TwoClans
