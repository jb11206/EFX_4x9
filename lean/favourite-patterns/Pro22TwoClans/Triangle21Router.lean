import Pro22TwoClans.Triangle21Complete

/-! Exhaustive row and edge incidence normalization of a physical full
triangle with one clan empty and no same-clan shared edge. UNCHECKED. -/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem same_clan_triangle21_at
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ j, Favorite v j (twoClanAnchors x y j))
    (hboth : ¬ BothClansPaid v x y)
    (i : Agent) (r p q : Good) (hrp : r ≠ p) (hrq : r ≠ q) (hpq : p ≠ q)
    (hr : r ∈ pureGoods x y) (hpure : p ∈ pureGoods x y) (hq : q ∈ pureGoods x y)
    (hpaid_i : ∀ P : Finset Good,
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i P ↔
      P = {r,p} ∨ P = {r,q})
    (hpaid_m : ∀ P : Finset Good,
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) (clanMate i) P ↔
      P = {p,q}) : HasCompleteEFX v := by
  let e := cutterOrder i
  let w : Valuation := fun j g => v (e j) g
  let a := twoClanAnchors x y i
  let b := twoClanAnchors x y (oppositeRow i)
  have hnatives (j : Agent) : twoClanAnchors x y (e j) = twoClanAnchors a b j :=
    congrFun (cutterOrder_native x y i) j
  have h : SameClanTriangle21 w a b r p q := by
    refine ⟨fun j g => hn (e j) g,oppositeRow_native hxy i,?_,hrp,hrq,hpq,
      ?_,?_,?_,?_,?_,?_⟩
    · intro j g
      change v (e j) g ≤ v (e j) (twoClanAnchors a b j)
      rw [← hnatives j]
      exact hp (e j) g
    · simpa only [a,b,cutterOrder_pure] using hr
    · simpa only [a,b,cutterOrder_pure] using hpure
    · simpa only [a,b,cutterOrder_pure] using hq
    · intro P
      rw [cutterOrder_paid_iff,cutterOrder_zero]
      exact hpaid_i P
    · intro P
      rw [cutterOrder_paid_iff,cutterOrder_one]
      exact hpaid_m P
    · intro j hj hP
      obtain ⟨P,hP⟩ := hP
      have hjb : twoClanAnchors a b j = b := by rcases hj with rfl | rfl <;> rfl
      have hdiff : twoClanAnchors x y i ≠ twoClanAnchors x y (e j) := by
        rw [hnatives j,hjb]
        exact oppositeRow_native hxy i
      have hEi := (hpaid_i {r,p}).mpr (Or.inl rfl)
      exact opposite_clan_empty_of_not_both hboth hEi (e j) hdiff
        ⟨P,(cutterOrder_paid_iff v x y i j P).mp hP⟩
  exact unpermute_rows_complete_efx e h.complete

/-- In a full triangle, absence of a small shared hull gives uniqueness
of the actual funding row of every edge. -/
theorem triangle_funder_unique
    {v : Valuation} {x y : Good} (hxy : x ≠ y)
    (hboth : ¬ BothClansPaid v x y) (hshared : ¬ SharedSmallHull v x y)
    (K : Finset Good) (hK : K.card = 3)
    (hHull : ∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), P ⊆ K)
    {i j : Agent} {E : Finset Good}
    (hi : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i E)
    (hj : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j E) : i = j := by
  by_contra hij
  have hsame : twoClanAnchors x y i = twoClanAnchors x y j := by
    by_contra hdiff
    exact hboth (both_clans_paid_of_opposite_funders hdiff hi hj)
  have hjm := same_clan_mate hxy hij hsame
  exact hshared ⟨i,E,K,hi,by simpa only [hjm] using hj,hK,hHull⟩

/-- If two different triangle edges are paid at i and the third at j,
unique actual funders force the exact two-plus-one row pattern. -/
theorem triangle_two_one_funders_complete
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ j, Favorite v j (twoClanAnchors x y j))
    (hboth : ¬ BothClansPaid v x y)
    (r p q : Good) (hrp : r ≠ p) (hrq : r ≠ q) (hpq : p ≠ q)
    (hfamily : ∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
      P = {r,p} ∨ P = {r,q} ∨ P = {p,q})
    (hunique : ∀ (P : Finset Good) (i j : Agent),
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i P →
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j P → i = j)
    {i j : Agent} (hij : i ≠ j)
    (hrpPaid : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i {r,p})
    (hrqPaid : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i {r,q})
    (hpqPaid : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j {p,q}) :
    HasCompleteEFX v := by
  have hsame : twoClanAnchors x y i = twoClanAnchors x y j := by
    by_contra hdiff
    exact hboth (both_clans_paid_of_opposite_funders hdiff hrpPaid hpqPaid)
  have hj : j = clanMate i := same_clan_mate hxy hij hsame
  apply same_clan_triangle21_at hn hxy hp hboth i r p q hrp hrq hpq
    (hrpPaid.1 (by simp)) (hrpPaid.1 (by simp)) (hrqPaid.1 (by simp))
  · intro P
    constructor
    · intro hP
      rcases hfamily P (mem_paidSupport.mpr ⟨i,hP⟩) with he | he | he
      · exact Or.inl he
      · exact Or.inr he
      · exact False.elim (hij (hunique P i j hP (by simpa only [he] using hpqPaid)))
    · rintro (rfl | rfl)
      · exact hrpPaid
      · exact hrqPaid
  · intro P
    constructor
    · intro hP
      have hPj : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j P := by
        simpa only [hj] using hP
      rcases hfamily P (mem_paidSupport.mpr ⟨j,hPj⟩) with he | he | he
      · exact False.elim (hij (hunique P i j (by simpa only [he] using hrpPaid) hPj))
      · exact False.elim (hij (hunique P i j (by simpa only [he] using hrqPaid) hPj))
      · exact he
    · intro he
      simpa only [he,hj] using hpqPaid

/-- Full one-empty triangle after the already completed shared-edge
entrance: it either completes by the explicit 2+1 markets or has exactly
the remaining one-defective-row support shape. -/
theorem one_empty_triangle_complete_or_one_row
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ j, Favorite v j (twoClanAnchors x y j))
    (hboth : ¬ BothClansPaid v x y) (hshared : ¬ SharedSmallHull v x y)
    (a b c : Good) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hfamily : paidSupport v (twoClanAnchors x y) (pureGoods x y) =
      ({({a,b} : Finset Good),{b,c},{a,c}} : Finset (Finset Good))) :
    HasCompleteEFX v ∨ OnePaidRow v x y := by
  classical
  have habS : ({a,b} : Finset Good) ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y) := by
    rw [hfamily]; simp
  have hacS : ({a,c} : Finset Good) ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y) := by
    rw [hfamily]; simp
  have hbcS : ({b,c} : Finset Good) ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y) := by
    rw [hfamily]; simp
  obtain ⟨i,hi⟩ := mem_paidSupport.mp habS
  obtain ⟨j,hj⟩ := mem_paidSupport.mp hacS
  obtain ⟨k,hk⟩ := mem_paidSupport.mp hbcS
  have family : ∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
      P = {a,b} ∨ P = {a,c} ∨ P = {b,c} := by
    intro P hP
    rw [hfamily] at hP
    simpa only [Finset.mem_insert,Finset.mem_singleton,or_assoc,or_left_comm,or_comm] using hP
  have hHull : ∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
      P ⊆ ({a,b,c} : Finset Good) := by
    intro P hP
    rcases family P hP with rfl | rfl | rfl <;> simp
  have hK : ({a,b,c} : Finset Good).card = 3 := by simp [hab,hac,hbc]
  have uniq : ∀ (P : Finset Good) (i j : Agent),
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i P →
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j P → i = j :=
    fun _ _ _ hi hj => triangle_funder_unique hxy hboth hshared {a,b,c} hK hHull hi hj
  by_cases hij : i = j
  · subst j
    by_cases hik : i = k
    · subst k
      right
      refine ⟨i,?_⟩
      intro l hli hP
      obtain ⟨P,hP⟩ := hP
      rcases family P (mem_paidSupport.mpr ⟨l,hP⟩) with he | he | he
      · exact hli (uniq P l i hP (by simpa only [he] using hi))
      · exact hli (uniq P l i hP (by simpa only [he] using hj))
      · exact hli (uniq P l i hP (by simpa only [he] using hk))
    · exact Or.inl (triangle_two_one_funders_complete hn hxy hp hboth a b c hab hac hbc
        family uniq hik hi hj hk)
  · by_cases hik : i = k
    · subst k
      left
      apply triangle_two_one_funders_complete hn hxy hp hboth b a c hab.symm hbc hac
        ?_ uniq hij (by simpa only [Finset.pair_comm] using hi) hk hj
      intro P hP
      simpa only [Finset.pair_comm,or_assoc,or_left_comm,or_comm] using family P hP
    · have hsij : twoClanAnchors x y i = twoClanAnchors x y j := by
        by_contra hd
        exact hboth (both_clans_paid_of_opposite_funders hd hi hj)
      have hsik : twoClanAnchors x y i = twoClanAnchors x y k := by
        by_contra hd
        exact hboth (both_clans_paid_of_opposite_funders hd hi hk)
      have hjm := same_clan_mate hxy hij hsij
      have hkm := same_clan_mate hxy hik hsik
      have hjk : j = k := hjm.trans hkm.symm
      have hk' : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j {b,c} := hjk.symm ▸ hk
      left
      apply triangle_two_one_funders_complete hn hxy hp hboth c a b hac.symm hbc.symm hab
        ?_ uniq (Ne.symm hij) (by simpa only [Finset.pair_comm] using hj)
        (by simpa only [Finset.pair_comm] using hk') hi
      intro P hP
      simpa only [Finset.pair_comm,or_assoc,or_left_comm,or_comm] using family P hP

end Pro22TwoClans

