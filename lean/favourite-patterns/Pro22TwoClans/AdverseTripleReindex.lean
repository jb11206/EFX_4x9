import Pro22TwoClans.AdverseTripleMarket
import Pro22TwoClans.RowReindex

/-! Physical row transport for the complete adverse clean-triple market.
No physical good, price tie, or deletion is changed. UNCHECKED. -/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem adverse_triple_market_at
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ j, Favorite v j (twoClanAnchors x y j))
    (i : Agent) (T E : Finset Good) (u w : Good)
    (hTc : T.card = 3) (hEc : E.card = 2) (huw : u ≠ w)
    (huE : u ∉ E) (hwE : w ∉ E)
    (hs : ScalarStock (pureGoods x y) T (insert u (insert w E)))
    (hTpay : v i (twoClanAnchors x y i) ≤ value v i T)
    (hEpay : v (clanMate i) (twoClanAnchors x y (clanMate i)) ≤ value v (clanMate i) E)
    (hT : ∀ j, HeadBound v j T (v j (twoClanAnchors x y j)))
    (hwide : ∀ j : Agent, j ≠ i → ∀ s ∈ ({u,w} : Finset Good),
      HeadBound v j (insert s T) (v j (twoClanAnchors x y j)))
    (hcut : ∀ s ∈ ({u,w} : Finset Good), HeadBound v i (insert s T) (value v i T))
    (hpad : ∀ s ∈ ({u,w} : Finset Good), ∀ j : Agent,
      HeadBound v j (insert s E)
        (if j = clanMate i then value v j E else v j (twoClanAnchors x y j)))
    (hspare : ∀ j, value v j ({u,w} : Finset Good) ≤ v j (twoClanAnchors x y j)) :
    HasCompleteEFX v := by
  let ρ := cutterOrder i
  let z : Valuation := fun j g => v (ρ j) g
  let h := twoClanAnchors x y i
  let k := twoClanAnchors x y (oppositeRow i)
  have hr0 : ρ 0 = i := cutterOrder_zero i
  have hr1 : ρ 1 = clanMate i := cutterOrder_one i
  have hnat (j : Agent) : twoClanAnchors x y (ρ j) = twoClanAnchors h k j :=
    congrFun (cutterOrder_native x y i) j
  have hzn : Nonnegative z := fun j g => hn (ρ j) g
  have hzp : ∀ j, Favorite z j (twoClanAnchors h k j) := by
    intro j g
    change v (ρ j) g ≤ v (ρ j) (twoClanAnchors h k j)
    rw [← hnat j]
    exact hp (ρ j) g
  have hs' : ScalarStock (pureGoods h k) T (insert u (insert w E)) := by
    rw [cutterOrder_pure]
    exact hs
  have hh : AdverseTripleMarket z h k T E u w := by
    refine ⟨hzn,oppositeRow_native hxy i,hzp,hTc,hEc,huw,huE,hwE,hs',
      ?_,?_,?_,?_,?_,?_,?_⟩
    · simpa only [z,value,hr0,h] using hTpay
    · simpa only [z,value,hr1,h,clanMate_native] using hEpay
    · intro j g hg
      simpa only [z,value,hnat j] using hT (ρ j) g hg
    · intro j hj s hs g hg
      have hji : ρ j ≠ i := fun he => hj (ρ.injective (he.trans hr0.symm))
      simpa only [z,value,hnat j] using hwide (ρ j) hji s hs g hg
    · intro s hs g hg
      simpa only [z,value,hr0] using hcut s hs g hg
    · intro s hs j g hg
      have hm : ρ j = clanMate i ↔ j = 1 := by
        constructor
        · intro he
          exact ρ.injective (he.trans hr1.symm)
        · intro he
          simpa only [he] using hr1
      simpa only [z,value,hm,hnat j] using hpad s hs (ρ j) g hg
    · intro j
      simpa only [z,value,hnat j] using hspare (ρ j)
  apply unpermute_rows_complete_efx ρ
  exact hh.complete

end Pro22TwoClans

