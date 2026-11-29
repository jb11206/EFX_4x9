import Pro22TwoClans.DisjointStarCrossDispatchAstra
import Pro22TwoClans.DisjointStarLargeAstra

/-! Turn the exact two-by-two failed-ordinary-cut case into its named
physical labels; no valuation words stand in for a physical label. -/

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird

private theorem physical_two_set_one_omission
    {F T : Finset Good} (hf : F.card = 2) (ho : (F \ T).card = 1) :
    ∃ a p : Good, F = ({a,p} : Finset Good) ∧ a ∈ T ∧ p ∉ T := by
  classical
  have hs := Finset.card_sdiff_add_card_inter F T
  have hI : (F ∩ T).card = 1 := by omega
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < (F ∩ T).card by omega)
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < (F \ T).card by omega)
  obtain ⟨haF,haT⟩ := Finset.mem_inter.mp ha
  obtain ⟨hpF,hpT⟩ := Finset.mem_sdiff.mp hp
  have hn : a ≠ p := fun h => hpT (h ▸ haT)
  have hSub : ({a,p} : Finset Good) ⊆ F := by
    intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> assumption
  have he := Finset.eq_of_subset_of_card_le hSub (by simpa [hf,hn])
  exact ⟨a,p,he.symm,haT,hpT⟩

structure CrossedLeafGeometry (v : Valuation) (x y r : Good) (T S : Finset Good)
    (a b p q z w : Good) : Prop where
  labels : Function.Injective (![x,y,r,a,b,p,q,z,w] : Good → Good)
  topZero : T = {a,b,p}
  topOne : S = {a,b,q}
  leafZero : starLeaves v x y r 0 = {a,p}
  leafOne : starLeaves v x y r 1 = {b,q}
  spareZ : z ∈ starOutside x y r
  spareW : w ∈ starOutside x y r
  outsideZ0 : z ∉ starLeaves v x y r 0
  outsideW0 : w ∉ starLeaves v x y r 0
  outsideZ1 : z ∉ starLeaves v x y r 1
  outsideW1 : w ∉ starLeaves v x y r 1
  cheapZero : v 0 w ≤ v 0 z

namespace DisjointNativeStar
variable {v : Valuation} {x y r : Good}

theorem crossed_leaf_geometry_astra (h : DisjointNativeStar v x y r)
    (hm0 : (starLeaves v x y r 0).card = 2) (hm1 : (starLeaves v x y r 1).card = 2)
    {T S : Finset Good}
    (hT : TopPhysicalSubset v 0 (starOutside x y r) 3 T)
    (hS : TopPhysicalSubset v 1 (starOutside x y r) 3 S)
    (hTs : ¬ 2 ≤ (starLeaves v x y r 1 \ T).card)
    (hSs : ¬ 2 ≤ (starLeaves v x y r 0 \ S).card) :
    ∃ a b p q z w, CrossedLeafGeometry v x y r T S a b p q z w := by
  classical
  let F := starLeaves v x y r 0
  let G := starLeaves v x y r 1
  have hcardT := (h.omitted_mate_leaf_budget hm0.ge hm1.ge h.disjoint hT).1
  have hcardS := (h.omitted_mate_leaf_budget hm1.ge hm0.ge h.disjoint.symm hS).1
  have hFT : F ⊆ T := by
    rcases h.top_market_comparable hT with hs | hs
    · exact hs
    · have no := Finset.card_le_card hs
      rw [hT.card,hm0] at no
      omega
  have hGS : G ⊆ S := by
    rcases h.top_market_comparable hS with hs | hs
    · exact hs
    · have no := Finset.card_le_card hs
      rw [hS.card,hm1] at no
      omega
  obtain ⟨a,p,hF,haS,hpS⟩ := physical_two_set_one_omission hm0
    (show (starLeaves v x y r 0 \ S).card = 1 from by omega)
  obtain ⟨b,q,hG,hbT,hqT⟩ := physical_two_set_one_omission hm1
    (show (starLeaves v x y r 1 \ T).card = 1 from by omega)
  change F = {a,p} at hF
  change G = {b,q} at hG
  have haF : a ∈ F := by rw [hF]; simp
  have hpF : p ∈ F := by rw [hF]; simp
  have hbG : b ∈ G := by rw [hG]; simp
  have hqG : q ∈ G := by rw [hG]; simp
  have hd : Disjoint F G := h.disjoint
  have hap : a ≠ p := fun he => hpS (he ▸ haS)
  have hbq : b ≠ q := fun he => hqT (he ▸ hbT)
  have hab : a ≠ b := fun he => Finset.disjoint_left.mp hd haF (he.symm ▸ hbG)
  have hbp : b ≠ p := fun he => Finset.disjoint_left.mp hd hpF (he ▸ hbG)
  have haq : a ≠ q := fun he => Finset.disjoint_left.mp hd haF (he.symm ▸ hqG)
  have hTs' : ({a,b,p} : Finset Good) ⊆ T := by
    intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · exact hFT haF
    · exact hbT
    · exact hFT hpF
  have hSs' : ({a,b,q} : Finset Good) ⊆ S := by
    intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · exact haS
    · exact hGS hbG
    · exact hGS hqG
  have hTe : T = ({a,b,p} : Finset Good) :=
    (Finset.eq_of_subset_of_card_le hTs' (by simp [hT.card,hab,hap,hbp])).symm
  have hSe : S = ({a,b,q} : Finset Good) :=
    (Finset.eq_of_subset_of_card_le hSs' (by simp [hS.card,hab,haq,hbq])).symm
  let R := starOutside x y r \ (F ∪ G)
  have hR : R.card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset (h.leaves_subset 0) (h.leaves_subset 1)),
      h.outside_card,Finset.card_union_of_disjoint hd,hm0,hm1]
  obtain ⟨e,f,hef,hEF⟩ := Finset.card_eq_two.mp hR
  have finish (z w : Good) (hR' : R = ({z,w} : Finset Good)) (hcheap : v 0 w ≤ v 0 z) :
      ∃ a b p q z w, CrossedLeafGeometry v x y r T S a b p q z w := by
    have hzR : z ∈ R := by rw [hR']; simp
    have hwR : w ∈ R := by rw [hR']; simp
    have ⟨hzV,hzU⟩ := Finset.mem_sdiff.mp hzR
    have ⟨hwV,hwU⟩ := Finset.mem_sdiff.mp hwR
    let L : Good → Good := ![x,y,r,a,b,p,q,z,w]
    have hsurj : Function.Surjective L := by
      intro g
      by_cases hx : g = x
      · exact ⟨0,hx.symm⟩
      by_cases hy : g = y
      · exact ⟨1,hy.symm⟩
      by_cases hr : g = r
      · exact ⟨2,hr.symm⟩
      have hgV : g ∈ starOutside x y r :=
        Finset.mem_erase.mpr ⟨hr,mem_pureGoods.mpr ⟨hx,hy⟩⟩
      by_cases hgF : g ∈ F
      · rw [hF] at hgF
        simp only [Finset.mem_insert,Finset.mem_singleton] at hgF
        rcases hgF with hh | hh
        · exact ⟨3,hh.symm⟩
        · exact ⟨5,hh.symm⟩
      by_cases hgG : g ∈ G
      · rw [hG] at hgG
        simp only [Finset.mem_insert,Finset.mem_singleton] at hgG
        rcases hgG with hh | hh
        · exact ⟨4,hh.symm⟩
        · exact ⟨6,hh.symm⟩
      have hgR : g ∈ R := Finset.mem_sdiff.mpr
        ⟨hgV,fun hh => (Finset.mem_union.mp hh).elim hgF hgG⟩
      rw [hR'] at hgR
      simp only [Finset.mem_insert,Finset.mem_singleton] at hgR
      rcases hgR with hh | hh
      · exact ⟨7,hh.symm⟩
      · exact ⟨8,hh.symm⟩
    exact ⟨a,b,p,q,z,w,Finite.injective_iff_surjective.mpr hsurj,hTe,hSe,hF,hG,hzV,hwV,
      fun hz => hzU (Finset.mem_union_left _ hz),fun hw => hwU (Finset.mem_union_left _ hw),
      fun hz => hzU (Finset.mem_union_right _ hz),fun hw => hwU (Finset.mem_union_right _ hw),
      hcheap⟩
  rcases le_total (v 0 f) (v 0 e) with hle | hle
  · exact finish e f hEF hle
  · exact finish f e (hEF.trans (by ext g; simp [or_comm])) hle

end DisjointNativeStar
end Pro22TwoClans
