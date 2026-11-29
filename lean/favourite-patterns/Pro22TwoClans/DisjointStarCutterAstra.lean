import Pro22TwoClans.DisjointStarTopAstra
import Pro22TwoClans.SharedStarLargeCutter

/-! The ordinary marked 3/3/2/1 cutter for disjoint leaf markets, requiring
exactly two compatible mate leaves outside its funded top triple. -/
namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird
namespace DisjointNativeStar
variable {v : Valuation} {x y r : Good}

theorem ordinary_cutter (h : DisjointNativeStar v x y r)
    {T : Finset Good} (hT : T ⊆ starOutside x y r) (hTc : T.card = 3)
    (hpay : v 0 x ≤ value v 0 T)
    (hTwo : 2 ≤ (starLeaves v x y r 1 \ T).card)
    (hraw : ∀ a ∈ starOutside x y r \ T,
      value v 0 ({r,a} : Finset Good) ≤ value v 0 T) : HasCompleteEFX v := by
  classical
  let S := starOutside x y r \ T
  have hSc : S.card = 3 := by
    rw [Finset.card_sdiff_of_subset hT,h.outside_card,hTc]
  obtain ⟨w,hw,hmax⟩ := Finset.exists_max_image S (v 1)
    (Finset.card_pos.mp (by omega : 0 < S.card))
  have hwV := (Finset.mem_sdiff.mp hw).1
  have hwT := (Finset.mem_sdiff.mp hw).2
  have hwr := (Finset.mem_erase.mp hwV).1
  have hwL := Finset.mem_of_mem_erase hwV
  have hrS : r ∉ S := fun hr => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hr).1).1 rfl
  let R := S.erase w
  let Q := insert r R
  let N : Finset Good := {w,x}
  have hRc : R.card = 2 := by rw [Finset.card_erase_of_mem hw,hSc]
  have hrR : r ∉ R := fun hh => hrS (Finset.mem_of_mem_erase hh)
  have hRL : R ⊆ pureGoods x y := by
    intro a ha
    exact Finset.mem_of_mem_erase (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase ha)).1
  have hRV : R ⊆ starOutside x y r := by
    intro a ha
    exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase ha)).1
  have hQL : Q ⊆ pureGoods x y := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact h.hub_pure
    · exact hRL ha
  have hQc : Q.card = 3 := by rw [Finset.card_insert_of_notMem hrR,hRc]
  have hNc : N.card ≤ 2 := by simp [N,(mem_pureGoods.mp hwL).1]
  have hNfloor (i : Agent) : v i x ≤ value v i N :=
    Finset.single_le_sum (fun g _ => h.nonnegative i g) (by simp [N])
  have hNprice : value v 1 N = v 1 x + v 1 w := by
    simp [N,value,(mem_pureGoods.mp hwL).1,add_comm]
  have hs : ScalarStock (pureGoods x y) T (insert r S) := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro a haT ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact (Finset.mem_erase.mp (hT haT)).1 rfl
      · exact (Finset.mem_sdiff.mp ha).2 haT
    · ext a
      constructor
      · intro ha
        rcases Finset.mem_union.mp ha with ha | ha
        · exact Finset.mem_of_mem_erase (hT ha)
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact h.hub_pure
        · exact Finset.mem_of_mem_erase (Finset.mem_sdiff.mp ha).1
      · intro ha
        by_cases har : a = r
        · simp [har]
        by_cases haT : a ∈ T
        · exact Finset.mem_union_left _ haT
        · exact Finset.mem_union_right _ (Finset.mem_insert_of_mem
            (Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨har,ha⟩,haT⟩))
  have hstock : Complete (![T,Q,N,{y}] : Agent → Finset Good) := by
    have hc := complete_move_middle_atom
      (complete_swap_first (pure_partition_complete h.distinct hs))
      (Finset.mem_insert_of_mem hw)
    have he : (insert r S).erase w = Q := by
      ext a
      simp only [Q,R,Finset.mem_erase,Finset.mem_insert]
      constructor
      · rintro ⟨haw,har | haS⟩
        · exact Or.inl har
        · exact Or.inr ⟨haw,haS⟩
      · rintro (har | ⟨haw,haS⟩)
        · subst a
          exact ⟨hwr.symm,Or.inl rfl⟩
        · exact ⟨haw,Or.inr haS⟩
    exact complete_swap_middle (by simpa only [he,N] using hc)
  have hqexists : ∃ q ∈ starLeaves v x y r 1, q ∉ insert w T := by
    by_contra! hcov
    have hsub : starLeaves v x y r 1 \ T ⊆ ({w} : Finset Good) := by
      intro q hq
      obtain ⟨hqL,hqT⟩ := Finset.mem_sdiff.mp hq
      rcases Finset.mem_insert.mp (hcov q hqL) with he | he
      · simpa only [Finset.mem_singleton] using he
      · exact False.elim (hqT he)
    have hc := Finset.card_le_card hsub
    simp at hc
    omega
  obtain ⟨q,hq,hqout⟩ := hqexists
  have hqV := h.leaves_subset 1 hq
  have hqw : q ≠ w := fun he => hqout (by simp [he])
  have hqT : q ∉ T := fun ht => hqout (Finset.mem_insert_of_mem ht)
  have hqR : q ∈ R := Finset.mem_erase.mpr
    ⟨hqw,Finset.mem_sdiff.mpr ⟨hqV,hqT⟩⟩
  have hQfloor : v 1 x ≤ value v 1 Q := by
    apply (mem_starLeaves.mp hq).2.2.2.2.trans
    apply value_subset_monotone h.nonnegative 1
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem ((Finset.mem_singleton.mp ha).symm ▸ hqR)
  have hThead (i : Agent) : HeadBound v i T (v i (twoClanAnchors x y i)) :=
    h.outside_pairs.head i T hT (by omega)
  have hQ0 : Buys v 0 T Q := by
    apply head_insert_pair_le 0 hRc r hrR _
    · exact (h.outside_pairs 0 R hRV (by omega)).trans hpay
    · intro a ha
      have haS := Finset.mem_of_mem_erase ha
      have har : r ≠ a :=
        (Finset.mem_erase.mp (Finset.mem_sdiff.mp haS).1).1.symm
      simpa only [value,Finset.sum_pair har] using hraw a haS
  have hNQ1 : Buys v 1 N Q := by
    apply head_insert_pair_le 1 hRc r hrR _
    · exact (h.outside_pairs 1 R hRV (by omega)).trans (hNfloor 1)
    · intro a ha
      have horder := hmax a (Finset.mem_of_mem_erase ha)
      have hrfav := h.favorite 1 r
      rw [hNprice]
      change v 1 r ≤ v 1 x at hrfav
      linarith
  apply raw_bank_market h.nonnegative T Q N y hstock hQ0
  · exact buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0) hNc hpay
  · intro g hg
    exact (hThead 0 g hg).trans (hNfloor 0)
  · exact buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) hNc hQfloor
  · exact hNQ1
  · intro g hg
    exact (hThead 1 g hg).trans hQfloor
  · intro g hg
    exact (hThead 1 g hg).trans (hNfloor 1)
  · exact hThead 3
  · intro g hg
    apply h.foreign_pairs 3 (by simp) (Q.erase g)
      ((Finset.erase_subset _ _).trans hQL)
    rw [Finset.card_erase_of_mem hg,hQc]
  · exact small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) N hNc


end DisjointNativeStar
end Pro22TwoClans
