import Pro22TwoClans.StarResidualInterfaceAstra
import Pro22TwoClans.SharedStarSmall

/-! Arbitrary-row transport and the exact small shared-star entrance.
All graph labels and physical favorite ties are preserved. UNCHECKED. -/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem small_shared_star_complete_or_dominant
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ j, Favorite v j (twoClanAnchors x y j))
    (hinter : ∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
      ∀ Q ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), ∃ g, g ∈ P ∧ g ∈ Q)
    (hboth : ¬ BothClansPaid v x y) (hsmall : SmallSharedStar v x y) :
    HasCompleteEFX v ∨
      ∃ a b : Good, a ∈ pureGoods x y ∧ b ∈ pureGoods x y ∧ a ≠ b ∧
        ∀ j, value v j ((Finset.univ : Finset Good) \ {x,y,a,b}) <
          max (v j a) (v j b) := by
  obtain ⟨i,r,e,hr,he,hre,hEi,hEm,hstar,hcount⟩ := hsmall
  let ρ := cutterOrder i
  let w : Valuation := fun j g => v (ρ j) g
  let h := twoClanAnchors x y i
  let k := twoClanAnchors x y (oppositeRow i)
  have hwn : Nonnegative w := fun j g => hn (ρ j) g
  have hnat (j : Agent) : twoClanAnchors x y (ρ j) = twoClanAnchors h k j :=
    congrFun (cutterOrder_native x y i) j
  have hwp : ∀ j, Favorite w j (twoClanAnchors h k j) := by
    intro j g
    change v (ρ j) g ≤ v (ρ j) (twoClanAnchors h k j)
    rw [← hnat j]
    exact hp (ρ j) g
  have hsupport : paidSupport w (twoClanAnchors h k) (pureGoods h k) =
      paidSupport v (twoClanAnchors x y) (pureGoods x y) := cutterOrder_support v x y i
  have hEi' : NativePaidPair w (twoClanAnchors h k) (pureGoods h k) 0 {r,e} := by
    apply (cutterOrder_paid_iff v x y i 0 {r,e}).mpr
    simpa only [cutterOrder_zero] using hEi
  have hEm' : NativePaidPair w (twoClanAnchors h k) (pureGoods h k) 1 {r,e} := by
    apply (cutterOrder_paid_iff v x y i 1 {r,e}).mpr
    simpa only [cutterOrder_one] using hEm
  have hY' : ∀ j : Agent, j = 2 ∨ j = 3 →
      ¬ ∃ P, NativePaidPair w (twoClanAnchors h k) (pureGoods h k) j P := by
    intro j hj hP
    obtain ⟨P,hP⟩ := hP
    have hjk : twoClanAnchors h k j = k := by rcases hj with rfl | rfl <;> rfl
    have hij : twoClanAnchors x y i ≠ twoClanAnchors x y (ρ j) := by
      rw [hnat j,hjk]
      exact oppositeRow_native hxy i
    exact opposite_clan_empty_of_not_both hboth hEi (ρ j) hij
      ⟨P,(cutterOrder_paid_iff v x y i j P).mp hP⟩
  have hleaves : starLeaves w h k r 0 = starLeaves v x y r i := by
    ext a
    rw [mem_starLeaves,mem_starLeaves,cutterOrder_paid_iff v x y i 0 {r,a},cutterOrder_zero]
    simp only [h,k,cutterOrder_pure]
  have hc : SharedStarSmallContext w h k r e := by
    refine ⟨?_,?_,?_,hre,?_,?_⟩
    · refine ⟨hwn,oppositeRow_native hxy i,hwp,?_,?_,?_⟩
      · intro j hj
        rcases hj with rfl | rfl
        · exact hEi'
        · exact hEm'
      · simpa only [hsupport] using hinter
      · intro j hj P hP hPc
        have hjk : twoClanAnchors h k j = k := by rcases hj with rfl | rfl <;> rfl
        simpa only [hjk] using unpaid_row_pure_pair_cap (v := w) (x := h) (y := k) hwn (oppositeRow_native hxy i)
          j (hY' j hj) P hP hPc
    · simpa only [h,k,cutterOrder_pure] using hr
    · simpa only [h,k,cutterOrder_pure] using he
    · simpa only [hsupport] using hstar
    · simpa only [hleaves] using hcount
  rcases hc.complete_or_dominant with hd | ⟨a,b,ha,hb,hab,hdom⟩
  · exact Or.inl (unpermute_rows_complete_efx ρ hd)
  · right
    have ha' : a ∈ pureGoods x y := by simpa only [h,k,cutterOrder_pure] using ha
    have hb' : b ∈ pureGoods x y := by simpa only [h,k,cutterOrder_pure] using hb
    have hM : (Finset.univ : Finset Good) \ {h,k,a,b} =
        (Finset.univ : Finset Good) \ {x,y,a,b} := by
      calc
        _ = pureGoods h k \ {a,b} := by ext g; simp [pureGoods,and_assoc]
        _ = pureGoods x y \ {a,b} := by rw [cutterOrder_pure]
        _ = _ := by ext g; simp [pureGoods,and_assoc]
    refine ⟨a,b,ha',hb',hab,?_⟩
    intro j
    have hrow := hdom (ρ.symm j)
    simpa only [w,value,hM,Equiv.apply_symm_apply] using hrow

end Pro22TwoClans

