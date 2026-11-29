import Pro22TwoClans.WrongClanTriple
import Pro22TwoClans.RowReindex

/-! Literal row transport of the complete wrong-clan paid-three market.
No physical good or canonical tie order is relabeled. UNCHECKED. -/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem wrong_clan_paid_three_market_at
    {v : Valuation} (hn : Nonnegative v) {x y m : Good} (hxy : x ≠ y)
    (hp : ∀ j, Favorite v j (twoClanAnchors x y j))
    (i : Agent) (O P : Finset Good) (hO : O.card = 4)
    (hmO : m ∉ O) (hP : P.card = 2)
    (hs : ScalarStock (pureGoods x y) (insert m O) P)
    (hpaidP : v (clanMate i) (twoClanAnchors x y (clanMate i)) ≤
      value v (clanMate i) P)
    (hpool2 : PureCap v (twoClanAnchors x y) (insert m O) 2)
    (hother3 : ∀ j : Agent, j ≠ i → ∀ T : Finset Good,
      T ⊆ insert m O → T.card ≤ 3 →
      value v j T ≤ v j (twoClanAnchors x y j))
    (hO3 : ∀ T : Finset Good, T ⊆ O → T.card ≤ 3 →
      value v i T ≤ v i (twoClanAnchors x y i))
    (hpad : ∀ u ∈ O, ∀ j : Agent, HeadBound v j (insert u P)
      (if j = clanMate i then value v j P else v j (twoClanAnchors x y j)))
    (hfund : ∃ F : Finset Good, F ⊆ O ∧ F.card = 2 ∧
      v i (twoClanAnchors x y i) ≤ v i m + value v i F) :
    HasCompleteEFX v := by
  let ρ := cutterOrder i
  let w : Valuation := fun j g => v (ρ j) g
  let h := twoClanAnchors x y i
  let k := twoClanAnchors x y (oppositeRow i)
  have hr0 : ρ 0 = i := cutterOrder_zero i
  have hr1 : ρ 1 = clanMate i := cutterOrder_one i
  have hnat (j : Agent) : twoClanAnchors x y (ρ j) = twoClanAnchors h k j :=
    congrFun (cutterOrder_native x y i) j
  have hwn : Nonnegative w := fun j g => hn (ρ j) g
  have hwp : ∀ j, Favorite w j (twoClanAnchors h k j) := by
    intro j g
    change v (ρ j) g ≤ v (ρ j) (twoClanAnchors h k j)
    rw [← hnat j]
    exact hp (ρ j) g
  have hs' : ScalarStock (pureGoods h k) (insert m O) P := by
    rw [cutterOrder_pure]
    exact hs
  have hpP : w 1 h ≤ value w 1 P := by
    simpa only [w,value,hr1,h,clanMate_native] using hpaidP
  have hp2 : PureCap w (twoClanAnchors h k) (insert m O) 2 := by
    intro j T hT hc
    simpa only [w,value,hnat j] using hpool2 (ρ j) T hT hc
  have hp3 : ∀ j : Agent, j ≠ 0 → ∀ T : Finset Good,
      T ⊆ insert m O → T.card ≤ 3 →
      value w j T ≤ w j (twoClanAnchors h k j) := by
    intro j hj T hT hc
    have hji : ρ j ≠ i := fun he => hj (ρ.injective (he.trans hr0.symm))
    simpa only [w,value,hnat j] using hother3 (ρ j) hji T hT hc
  have hO3' : ∀ T : Finset Good, T ⊆ O → T.card ≤ 3 → value w 0 T ≤ w 0 h := by
    intro T hT hc
    simpa only [w,value,hr0,h] using hO3 T hT hc
  have hpad' : ∀ u ∈ O, ∀ j : Agent, HeadBound w j (insert u P)
      (if j = 1 then value w j P else w j (twoClanAnchors h k j)) := by
    intro u hu j g hg
    have hm : ρ j = clanMate i ↔ j = 1 := by
      constructor
      · intro he
        exact ρ.injective (he.trans hr1.symm)
      · intro he
        simpa only [he] using hr1
    simpa only [w,value,hm,hnat j] using hpad u hu (ρ j) g hg
  have hfund' : ∃ F : Finset Good, F ⊆ O ∧ F.card = 2 ∧
      w 0 h ≤ w 0 m + value w 0 F := by
    obtain ⟨F,hF,hFc,hpay⟩ := hfund
    refine ⟨F,hF,hFc,?_⟩
    simpa only [w,value,hr0,h] using hpay
  apply unpermute_rows_complete_efx ρ
  exact wrong_clan_paid_three_market hwn (oppositeRow_native hxy i) hwp O P hO hmO hP
    hs' hpP hp2 hp3 hO3' hpad' hfund'

end Pro22TwoClans

