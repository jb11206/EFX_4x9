import EFXFourThird.TwoBankSeed

/-! The same physical two-bank seed is used by the opposite-clan branch
and the mandatory marked pad in the pinned three-anchor pure-atom proof. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

private def otherShared (i : Agent) : Agent := if i = 0 then 1 else 0
private def otherDetached (j : Agent) : Agent := if j = 2 then 3 else 2

private theorem roles_distinct {i j : Agent} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3) :
    i ≠ j ∧ i ≠ otherShared i ∧ i ≠ otherDetached j ∧
      j ≠ otherShared i ∧ j ≠ otherDetached j ∧ otherShared i ≠ otherDetached j := by
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide

private theorem pShared {x y z : Good} {i : Agent} (hi : i = 0 ∨ i = 1) :
    threeAnchors x y z i = x := by
  rcases hi with rfl | rfl <;> rfl

private theorem pOtherShared {x y z : Good} {i : Agent} (hi : i = 0 ∨ i = 1) :
    threeAnchors x y z (otherShared i) = x := by
  rcases hi with rfl | rfl <;> rfl

private theorem three_tail_not_peak {x y z t : Good} (ht : t ∈ threeTails x y z) :
    t ≠ x ∧ t ≠ y ∧ t ≠ z := by
  have hn := (Finset.mem_sdiff.mp ht).2
  simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using hn

/-- Detached pure pairs must include every physical tail whose mount on
their own anchor would fund a shared row, unless there is a four-pair seed. -/
theorem three_anchors_paid_pair_contains_paid_pad
    {v : Valuation} (hn : Nonnegative v) (x y z : Good)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hno : ¬ ∃ P g, PairSeed v (threeAnchors x y z) P g)
    {i j : Agent} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3)
    {t : Good} (ht : t ∈ threeTails x y z)
    (hpad : v i x ≤ v i (threeAnchors x y z j) + v i t)
    (T : Finset Good) (hT : T ⊆ threeTails x y z) (hTcard : T.card = 2)
    (hpay : v j (threeAnchors x y z j) ≤ value v j T) : t ∈ T := by
  classical
  by_contra htT
  let p := threeAnchors x y z
  obtain ⟨hij,hic,hid,hjc,hjd,hcd⟩ := roles_distinct hi hj
  let c := otherShared i
  let d := otherDetached j
  have hx1 : p i = x := pShared hi
  have hx2 : p c = x := pOtherShared hi
  have noX : x ∉ T := fun h => (three_tail_not_peak (hT h)).1 rfl
  have noY : y ∉ T := fun h => (three_tail_not_peak (hT h)).2.1 rfl
  have noZ : z ∉ T := fun h => (three_tail_not_peak (hT h)).2.2 rfl
  obtain ⟨htx,hty,htz⟩ := three_tail_not_peak ht
  have hJ : p j ≠ t := by
    rcases hj with rfl | rfl
    · exact hty.symm
    · exact htz.symm
  let U : Finset Good := {p j,t}
  have hcU : U.card = 2 := by simp [U, Finset.card_insert_of_notMem, hJ]
  have hTU : Disjoint T U := by
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    rcases Finset.mem_insert.mp ha' with h | h
    · have hh : p j ∉ T := by
        rcases hj with rfl | rfl
        · exact noY
        · exact noZ
      exact hh (h ▸ ha)
    · exact htT ((Finset.mem_singleton.mp h) ▸ ha)
  have hUfund : v i (p i) ≤ value v i U := by
    rw [hx1, value_insert _ _ _ _ (by simpa only [Finset.mem_singleton] using hJ)]
    simpa [value] using hpad
  have hCfree : p c ∉ T ∪ U := by
    rw [hx2]
    have hxp : x ≠ p j := by
      rcases hj with rfl | rfl
      · exact hxy
      · exact hxz
    simp [U,noX,hxp,htx.symm]
  have hDfree : p d ∉ T ∪ U := by
    rcases hj with rfl | rfl
    · change z ∉ T ∪ ({y,t} : Finset Good)
      simp [noZ,hyz.symm,htz.symm]
    · change y ∉ T ∪ ({z,t} : Finset Good)
      simp [noY,hyz,hty.symm]
  have hcdFav : p c ≠ p d := by
    rw [hx2]
    rcases hj with rfl | rfl
    · exact hxz
    · exact hxy
  exact hno (seed_of_two_paid_banks hn hij.symm hjc hjd hic hid hcd
    T U hTcard hcU hTU hpay hUfund hCfree hDfree hcdFav)

abbrev twoClanAnchors (x y : Good) : Agent → Good := ![x,x,y,y]

/-- Complete opposite-group disjoint-pair branch of the exact 2+2 router. -/
theorem two_clans_opposite_paid_pairs
    {v : Valuation} (hn : Nonnegative v) (x y : Good) (hxy : x ≠ y)
    (hp : ∀ k, Favorite v k (twoClanAnchors x y k))
    {i j : Agent} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3)
    (T U : Finset Good) (hT : T.card = 2) (hU : U.card = 2)
    (hdis : Disjoint T U) (hx : x ∉ T ∪ U) (hy : y ∉ T ∪ U)
    (hTf : v i x ≤ value v i T) (hUf : v j y ≤ value v j U) :
    HasCompleteEFX v := by
  let p := twoClanAnchors x y
  let c := otherShared i
  let d := otherDetached j
  obtain ⟨hij,hic,hid,hjc,hjd,hcd⟩ := roles_distinct hi hj
  have hpi : p i = x := by rcases hi with rfl | rfl <;> rfl
  have hpj : p j = y := by rcases hj with rfl | rfl <;> rfl
  have hpc : p c = x := by rcases hi with rfl | rfl <;> rfl
  have hpd : p d = y := by rcases hj with rfl | rfl <;> rfl
  have hcFree : p c ∉ T ∪ U := by rw [hpc]; exact hx
  have hdFree : p d ∉ T ∪ U := by rw [hpd]; exact hy
  have hcDiff : p c ≠ p d := by rw [hpc,hpd]; exact hxy
  obtain ⟨_,_,hs⟩ := seed_of_two_paid_banks (p := p) hn hij hic hid hjc hjd hcd
    T U hT hU hdis (by simpa only [hpi] using hTf) (by simpa only [hpj] using hUf)
    hcFree hdFree hcDiff
  exact complete_four_paid_pairs hn hp hs

end EFXFourThird
