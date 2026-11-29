import Pro22TwoClans.StarResidualInterfaceAstra
import Pro22TwoClans.SharedStarLargeCutter
import Pro22TwoClans.SharedStarSmallReindex

/-! Arbitrary-row export for every shared-leaf common-hub star.
The small-market selector and the large-market outside-triple normalization
are both complete source theorems. UNCHECKED. -/

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird

theorem LargeSharedStar.complete_or_dominant
    {v : Valuation} {x y r e : Good} (h : LargeSharedStar v x y r)
    (hE0 : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 {r,e})
    (hE1 : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 {r,e}) :
    HasCompleteEFX v ∨
      ∃ a b : Good, a ∈ pureGoods x y ∧ b ∈ pureGoods x y ∧ a ≠ b ∧
        ∀ i, value v i ((Finset.univ : Finset Good) \ {x,y,a,b}) <
          max (v i a) (v i b) := by
  apply (h.reserve hE0 hE1).complete_or_dominant_of_three
  intro hno i T hT hc
  apply h.outside_three hno i T ?_ hc
  intro a ha
  rw [LargeSharedStar.pair_pool] at hT
  exact (Finset.mem_sdiff.mp (hT ha)).1

theorem shared_hub_pair_complete_or_dominant
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ j, Favorite v j (twoClanAnchors x y j))
    (hinter : ∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
      ∀ Q ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), ∃ g, g ∈ P ∧ g ∈ Q)
    (hboth : ¬ BothClansPaid v x y) (hshared : SharedHubPair v x y) :
    HasCompleteEFX v ∨
      ∃ a b : Good, a ∈ pureGoods x y ∧ b ∈ pureGoods x y ∧ a ≠ b ∧
        ∀ j, value v j ((Finset.univ : Finset Good) \ {x,y,a,b}) <
          max (v j a) (v j b) := by
  classical
  by_cases hsmall : SmallSharedStar v x y
  · exact small_shared_star_complete_or_dominant hn hxy hp hinter hboth hsmall
  obtain ⟨i,r,e,hr,he,hre,hEi,hEm,hstar⟩ := hshared
  have hcount (j : Agent) (hj : j = i ∨ j = clanMate i) :
      5 ≤ (starLeaves v x y r j).card := by
    by_contra! hc
    apply hsmall
    rcases hj with rfl | rfl
    · exact ⟨_,r,e,hr,he,hre,hEi,hEm,hstar,by omega⟩
    · have hmate : clanMate (clanMate i) = i := by fin_cases i <;> rfl
      exact ⟨clanMate i,r,e,hr,he,hre,hEm,by simpa only [hmate] using hEi,
        hstar,by omega⟩
  let ρ := cutterOrder i
  let w : Valuation := fun j g => v (ρ j) g
  let a := twoClanAnchors x y i
  let b := twoClanAnchors x y (oppositeRow i)
  have hwn : Nonnegative w := fun j g => hn (ρ j) g
  have hnat (j : Agent) : twoClanAnchors x y (ρ j) = twoClanAnchors a b j :=
    congrFun (cutterOrder_native x y i) j
  have hwp : ∀ j, Favorite w j (twoClanAnchors a b j) := by
    intro j g
    change v (ρ j) g ≤ v (ρ j) (twoClanAnchors a b j)
    rw [← hnat j]
    exact hp (ρ j) g
  have hsupport : paidSupport w (twoClanAnchors a b) (pureGoods a b) =
      paidSupport v (twoClanAnchors x y) (pureGoods x y) := cutterOrder_support v x y i
  have hE0 : NativePaidPair w (twoClanAnchors a b) (pureGoods a b) 0 {r,e} := by
    apply (cutterOrder_paid_iff v x y i 0 {r,e}).mpr
    simpa only [cutterOrder_zero] using hEi
  have hE1 : NativePaidPair w (twoClanAnchors a b) (pureGoods a b) 1 {r,e} := by
    apply (cutterOrder_paid_iff v x y i 1 {r,e}).mpr
    simpa only [cutterOrder_one] using hEm
  have hY : ∀ j : Agent, j = 2 ∨ j = 3 →
      ¬ ∃ P, NativePaidPair w (twoClanAnchors a b) (pureGoods a b) j P := by
    intro j hj hP
    obtain ⟨P,hP⟩ := hP
    have hjb : twoClanAnchors a b j = b := by rcases hj with rfl | rfl <;> rfl
    have hij : twoClanAnchors x y i ≠ twoClanAnchors x y (ρ j) := by
      rw [hnat j,hjb]
      exact oppositeRow_native hxy i
    exact opposite_clan_empty_of_not_both hboth hEi (ρ j) hij
      ⟨P,(cutterOrder_paid_iff v x y i j P).mp hP⟩
  have hc : LargeSharedStar w a b r := by
    refine ⟨hwn,oppositeRow_native hxy i,hwp,?_,?_,?_,?_⟩
    · simpa only [a,b,cutterOrder_pure] using hr
    · simpa only [hsupport] using hstar
    · intro j hj P hP hPc
      have hjb : twoClanAnchors a b j = b := by rcases hj with rfl | rfl <;> rfl
      simpa only [hjb] using unpaid_row_pure_pair_cap (v := w) (x := a) (y := b) hwn (oppositeRow_native hxy i)
        j (hY j hj) P hP hPc
    · intro j hj
      have hleaves : starLeaves w a b r j = starLeaves v x y r (ρ j) := by
        ext g
        rw [mem_starLeaves,mem_starLeaves,cutterOrder_paid_iff v x y i j {r,g}]
        simp only [a,b,ρ,cutterOrder_pure]
      have hj' : ρ j = i ∨ ρ j = clanMate i := by
        rcases hj with rfl | rfl
        · exact Or.inl (cutterOrder_zero i)
        · exact Or.inr (cutterOrder_one i)
      simpa only [hleaves] using hcount (ρ j) hj'
  rcases hc.complete_or_dominant hE0 hE1 with hd | ⟨u,t,hu,ht,hut,hdom⟩
  · exact Or.inl (unpermute_rows_complete_efx ρ hd)
  · right
    have hu' : u ∈ pureGoods x y := by simpa only [a,b,cutterOrder_pure] using hu
    have ht' : t ∈ pureGoods x y := by simpa only [a,b,cutterOrder_pure] using ht
    have hM : (Finset.univ : Finset Good) \ {a,b,u,t} =
        (Finset.univ : Finset Good) \ {x,y,u,t} := by
      calc
        _ = pureGoods a b \ {u,t} := by ext g; simp [pureGoods,and_assoc]
        _ = pureGoods x y \ {u,t} := by rw [cutterOrder_pure]
        _ = _ := by ext g; simp [pureGoods,and_assoc]
    refine ⟨u,t,hu',ht',hut,?_⟩
    intro j
    have hrow := hdom (ρ.symm j)
    simpa only [w,value,hM,Equiv.apply_symm_apply] using hrow

end Pro22TwoClans
