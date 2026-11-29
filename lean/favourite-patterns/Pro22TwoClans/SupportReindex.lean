import Pro22TwoClans.SharedHull

/-! Row normalization of paid support and the complete small shared hull.
Physical goods and their fixed favorite tie order are unchanged. UNCHECKED. -/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

/-- A paid physical pair shared by both native mates inside one
three-mark hull. The complete shared-reserve route handles this entrance. -/
def SharedSmallHull (v : Valuation) (x y : Good) : Prop :=
  ∃ (i : Agent) (E K : Finset Good),
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i E ∧
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) (clanMate i) E ∧
    K.card = 3 ∧
    ∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), P ⊆ K

/-- At most one actual row has any paid pure pair. This is the exact
one-defective-row entrance, without assumptions on synthetic valuations. -/
def OnePaidRow (v : Valuation) (x y : Good) : Prop :=
  ∃ i : Agent, ∀ j : Agent, j ≠ i →
    ¬ ∃ P, NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j P

theorem cutterOrder_paid_iff (v : Valuation) (x y : Good) (i j : Agent) (P : Finset Good) :
    NativePaidPair (fun k g => v (cutterOrder i k) g)
      (twoClanAnchors (twoClanAnchors x y i) (twoClanAnchors x y (oppositeRow i)))
      (pureGoods (twoClanAnchors x y i) (twoClanAnchors x y (oppositeRow i))) j P ↔
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) (cutterOrder i j) P := by
  have hnat := congrFun (cutterOrder_native x y i) j
  change (P ⊆ pureGoods (twoClanAnchors x y i) (twoClanAnchors x y (oppositeRow i)) ∧
      P.card = 2 ∧
      v (cutterOrder i j)
        (twoClanAnchors (twoClanAnchors x y i) (twoClanAnchors x y (oppositeRow i)) j) ≤
      value v (cutterOrder i j) P) ↔ _
  rw [cutterOrder_pure,← hnat]
  rfl

theorem cutterOrder_support (v : Valuation) (x y : Good) (i : Agent) :
    paidSupport (fun k g => v (cutterOrder i k) g)
      (twoClanAnchors (twoClanAnchors x y i) (twoClanAnchors x y (oppositeRow i)))
      (pureGoods (twoClanAnchors x y i) (twoClanAnchors x y (oppositeRow i))) =
    paidSupport v (twoClanAnchors x y) (pureGoods x y) := by
  ext P
  constructor
  · intro hP
    obtain ⟨j,hj⟩ := mem_paidSupport.mp hP
    exact mem_paidSupport.mpr ⟨cutterOrder i j,(cutterOrder_paid_iff v x y i j P).mp hj⟩
  · intro hP
    obtain ⟨j,hj⟩ := mem_paidSupport.mp hP
    refine mem_paidSupport.mpr ⟨(cutterOrder i).symm j,?_⟩
    apply (cutterOrder_paid_iff v x y i _ P).mpr
    simpa using hj

theorem both_clans_paid_of_opposite_funders
    {v : Valuation} {x y : Good} {i j : Agent} {E F : Finset Good}
    (hij : twoClanAnchors x y i ≠ twoClanAnchors x y j)
    (hi : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i E)
    (hj : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j F) :
    BothClansPaid v x y := by
  have split (k : Agent) : (k = 0 ∨ k = 1) ∨ (k = 2 ∨ k = 3) := by
    fin_cases k <;> simp
  have atX (k : Agent) (hk : k = 0 ∨ k = 1) : twoClanAnchors x y k = x := by
    rcases hk with rfl | rfl <;> rfl
  have atY (k : Agent) (hk : k = 2 ∨ k = 3) : twoClanAnchors x y k = y := by
    rcases hk with rfl | rfl <;> rfl
  rcases split i with hiX | hiY <;> rcases split j with hjX | hjY
  · exact False.elim (hij ((atX i hiX).trans (atX j hjX).symm))
  · exact ⟨⟨i,hiX,E,hi⟩,⟨j,hjY,F,hj⟩⟩
  · exact ⟨⟨j,hjX,F,hj⟩,⟨i,hiY,E,hi⟩⟩
  · exact False.elim (hij ((atY i hiY).trans (atY j hjY).symm))

theorem opposite_clan_empty_of_not_both
    {v : Valuation} {x y : Good} (hboth : ¬ BothClansPaid v x y)
    {i : Agent} {E : Finset Good}
    (hi : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i E) :
    ∀ j, twoClanAnchors x y i ≠ twoClanAnchors x y j →
      ¬ ∃ F, NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j F := by
  intro j hij hF
  obtain ⟨F,hF⟩ := hF
  exact hboth (both_clans_paid_of_opposite_funders hij hi hF)

theorem shared_hull_complete_or_dominant_at
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ j, Favorite v j (twoClanAnchors x y j))
    (hinter : ∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
      ∀ Q ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), ∃ g, g ∈ P ∧ g ∈ Q)
    (hboth : ¬ BothClansPaid v x y)
    (i : Agent) (K E : Finset Good) (hK : K.card = 3)
    (hHull : ∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), P ⊆ K)
    (hEi : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i E)
    (hEm : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) (clanMate i) E) :
    HasCompleteEFX v ∨
      ∃ a b : Good, a ∈ pureGoods x y ∧ b ∈ pureGoods x y ∧ a ≠ b ∧
        ∀ j, value v j ((Finset.univ : Finset Good) \ {x,y,a,b}) <
          max (v j a) (v j b) := by
  let ρ := cutterOrder i
  let w : Valuation := fun j g => v (ρ j) g
  let h := twoClanAnchors x y i
  let k := twoClanAnchors x y (oppositeRow i)
  have hnat (j : Agent) : twoClanAnchors x y (ρ j) = twoClanAnchors h k j :=
    congrFun (cutterOrder_native x y i) j
  have hwp : ∀ j, Favorite w j (twoClanAnchors h k j) := by
    intro j g
    change v (ρ j) g ≤ v (ρ j) (twoClanAnchors h k j)
    rw [← hnat j]
    exact hp (ρ j) g
  have hsupport : paidSupport w (twoClanAnchors h k) (pureGoods h k) =
      paidSupport v (twoClanAnchors x y) (pureGoods x y) := cutterOrder_support v x y i
  have hEi' : NativePaidPair w (twoClanAnchors h k) (pureGoods h k) 0 E := by
    apply (cutterOrder_paid_iff v x y i 0 E).mpr
    simpa only [cutterOrder_zero] using hEi
  have hEm' : NativePaidPair w (twoClanAnchors h k) (pureGoods h k) 1 E := by
    apply (cutterOrder_paid_iff v x y i 1 E).mpr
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
  have hh := shared_hull_complete_or_dominant (v := w) (x := h) (y := k)
    (fun j g => hn (ρ j) g) (oppositeRow_native hxy i) hwp
    (by simpa only [hsupport] using hinter) hY' K E hK
    (by simpa only [hsupport] using hHull) hEi' hEm'
  rcases hh with hc | ⟨a,b,ha,hb,hab,hd⟩
  · exact Or.inl (unpermute_rows_complete_efx ρ hc)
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
    have hrow := hd (ρ.symm j)
    change value v j ((Finset.univ : Finset Good) \ {x,y,a,b}) < max (v j a) (v j b)
    rw [← hM]
    simpa only [w,value,Equiv.apply_symm_apply] using hrow

end Pro22TwoClans

