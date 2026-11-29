import Pro22TwoClans.TriangleMarkets
import Pro22TwoClans.CommonPaidEdge
import EFXFourThird.RoleNormal

/-! Row transport for the new scalar markets. Physical labels and their
tie order are not changed. UNCHECKED pending the pinned Lean replay. -/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

def oppositeRow (i : Agent) : Agent := if i = 0 ∨ i = 1 then 2 else 0

def swapClans : Equiv.Perm Agent := (Equiv.swap 0 2).trans (Equiv.swap 1 3)

def cutterOrder (i : Agent) : Equiv.Perm Agent :=
  if i = 0 then Equiv.refl _
  else if i = 1 then Equiv.swap 0 1
  else if i = 2 then swapClans
  else (Equiv.swap 0 1).trans swapClans

theorem cutterOrder_zero (i : Agent) : cutterOrder i 0 = i := by
  fin_cases i <;> (first | rfl | simp [cutterOrder,swapClans,Equiv.swap_apply_def])

theorem cutterOrder_one (i : Agent) : cutterOrder i 1 = clanMate i := by
  fin_cases i <;> (first | rfl | simp [cutterOrder,swapClans,clanMate,Equiv.swap_apply_def])

theorem cutterOrder_native (x y : Good) (i : Agent) :
    (fun k => twoClanAnchors x y (cutterOrder i k)) =
      twoClanAnchors (twoClanAnchors x y i) (twoClanAnchors x y (oppositeRow i)) := by
  funext k
  fin_cases i <;> fin_cases k <;>
    (first | rfl | simp [cutterOrder,swapClans,oppositeRow,twoClanAnchors,Equiv.swap_apply_def])

theorem oppositeRow_native {x y : Good} (hxy : x ≠ y) (i : Agent) :
    twoClanAnchors x y i ≠ twoClanAnchors x y (oppositeRow i) := by
  fin_cases i <;> simp [oppositeRow,twoClanAnchors,hxy,hxy.symm]

theorem cutterOrder_pure (x y : Good) (i : Agent) :
    pureGoods (twoClanAnchors x y i) (twoClanAnchors x y (oppositeRow i)) =
      pureGoods x y := by
  fin_cases i <;> ext g <;>
    simp [pureGoods,twoClanAnchors,oppositeRow,and_comm]

theorem same_clan_mate {x y : Good} (hxy : x ≠ y) {i j : Agent}
    (hij : i ≠ j) (hp : twoClanAnchors x y i = twoClanAnchors x y j) :
    j = clanMate i := by
  fin_cases i <;> fin_cases j <;>
    simp_all [twoClanAnchors,clanMate,hxy,hxy.symm]

/-- Actual row transport of the same-clan quartet/pair market. -/
theorem same_clan_paid_four_pair_at
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (i : Agent) (U P : Finset Good)
    (hU : U ⊆ pureGoods x y) (hP : P ⊆ pureGoods x y)
    (hUc : U.card = 4) (hPc : P.card = 2) (hd : Disjoint U P)
    (hpayU : v i (twoClanAnchors x y i) ≤ value v i U)
    (hpayP : v (clanMate i) (twoClanAnchors x y (clanMate i)) ≤
      value v (clanMate i) P)
    (hcaps : ∀ j g, g ∈ U →
      value v j (U.erase g) ≤ v j (twoClanAnchors x y j)) :
    HasCompleteEFX v := by
  let e := cutterOrder i
  let w : Valuation := fun j g => v (e j) g
  let h := twoClanAnchors x y i
  let k := twoClanAnchors x y (oppositeRow i)
  have hwn : Nonnegative w := fun j g => hn (e j) g
  have hnatives (j : Agent) : twoClanAnchors x y (e j) = twoClanAnchors h k j :=
    congrFun (cutterOrder_native x y i) j
  have hwp : ∀ j, Favorite w j (twoClanAnchors h k j) := by
    intro j g
    change v (e j) g ≤ v (e j) (twoClanAnchors h k j)
    rw [← hnatives j]
    exact hp (e j) g
  have hU' : U ⊆ pureGoods h k := by
    rw [cutterOrder_pure]
    exact hU
  have hP' : P ⊆ pureGoods h k := by
    rw [cutterOrder_pure]
    exact hP
  have hpay0 : w 0 h ≤ value w 0 U := by
    simpa [w,e,cutterOrder_zero,h,value] using hpayU
  have hpay1 : w 1 h ≤ value w 1 P := by
    simpa [w,e,cutterOrder_one,h,clanMate_native,value] using hpayP
  have hheads : ∀ j g, g ∈ U →
      value w j (U.erase g) ≤ w j (twoClanAnchors h k j) := by
    intro j g hg
    have hh := hcaps (e j) g hg
    simpa only [w,value,hnatives j] using hh
  apply unpermute_rows_complete_efx e
  exact same_clan_paid_four_pair hwn (oppositeRow_native hxy i) hwp U P
    hU' hP' hUc hPc hd hpay0 hpay1 hheads

/-- Actual opposite-clan funders of one edge imply CommonPaidEdge. -/
theorem common_edge_of_opposite_funders
    {v : Valuation} {x y : Good} {i j : Agent} {E : Finset Good}
    (hij : twoClanAnchors x y i ≠ twoClanAnchors x y j)
    (hi : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i E)
    (hj : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j E) :
    CommonPaidEdge v x y := by
  have split (k : Agent) : (k = 0 ∨ k = 1) ∨ (k = 2 ∨ k = 3) := by
    fin_cases k <;> simp
  have atX (k : Agent) (hk : k = 0 ∨ k = 1) : twoClanAnchors x y k = x := by
    rcases hk with rfl | rfl <;> rfl
  have atY (k : Agent) (hk : k = 2 ∨ k = 3) : twoClanAnchors x y k = y := by
    rcases hk with rfl | rfl <;> rfl
  rcases split i with hiX | hiY <;> rcases split j with hjX | hjY
  · exact False.elim (hij ((atX i hiX).trans (atX j hjX).symm))
  · exact ⟨E,⟨i,hiX,hi⟩,⟨j,hjY,hj⟩⟩
  · exact ⟨E,⟨j,hjX,hj⟩,⟨i,hiY,hi⟩⟩
  · exact False.elim (hij ((atY i hiY).trans (atY j hjY).symm))

end Pro22TwoClans

