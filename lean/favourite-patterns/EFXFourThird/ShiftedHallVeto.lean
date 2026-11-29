import EFXFourThird.ShiftedHallCore

/-! The exact physical crop reached after consecutive A and C Hall vetoes. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

def shiftedHallTails (x y z p q : Good) : Finset Good :=
  ((threeTails x y z).erase q).erase p

def shiftedHallTriple (x y z p q r : Good) : Finset Good :=
  (shiftedHallTails x y z p q).erase r

def shiftedHallPair (x y z p q r s : Good) : Finset Good :=
  (shiftedHallTriple x y z p q r).erase s

structure ShiftedHallRefusal (v : Valuation) (x y z p q r s : Good) : Prop where
  r_mem : r ∈ shiftedHallTails x y z p q
  r_min : ∀ t ∈ shiftedHallTails x y z p q, v 0 r ≤ v 0 t
  a_expensive : v 0 x < value v 0 (shiftedHallTriple x y z p q r)
  s_mem : s ∈ shiftedHallTriple x y z p q r
  s_min : ∀ t ∈ shiftedHallTriple x y z p q r, v 2 s ≤ v 2 t
  c_expensive : v 2 y + v 2 p < value v 2 (shiftedHallPair x y z p q r s)

theorem shifted_hall_cheapest_head_value
    (v : Valuation) (i : Agent) (T : Finset Good) (r : Good)
    (hr : r ∈ T) (cheap : ∀ t ∈ T, v i r ≤ v i t) :
    ∀ t ∈ T, value v i (T.erase t) ≤ value v i (T.erase r) := by
  intro t ht
  linarith [value_erase v i r T hr,value_erase v i t T ht,cheap t ht]

/-- Both actual vetoes survive with physically cheapest omissions.
The one explicit callback is the remainder of the original Hall proof. -/
theorem shifted_hall_reduce_to_first_two_vetoes
    {v : Valuation} {x y z p q : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q)
    (remaining : ∀ r s, ShiftedHallRefusal v x y z p q r s → HasCompleteEFX v) :
    HasCompleteEFX v := by
  let T := shiftedHallTails x y z p q
  obtain ⟨_,tc,_⟩ := shifted_hall_physical_bank ctx h
  have tc' : T.card = 4 := tc
  by_cases a : ∀ t ∈ T, value v 0 (T.erase t) ≤ v 0 x
  · exact shifted_hall_complete_if_A_pays ctx h a
  push Not at a
  obtain ⟨l,hl,hCost⟩ := a
  obtain ⟨r,hr,hCheap⟩ := Finset.exists_min_image T (v 0)
    (Finset.card_pos.mp (by rw [tc']; decide))
  have ha : v 0 x < value v 0 (T.erase r) :=
    hCost.trans_le (shifted_hall_cheapest_head_value v 0 T r hr hCheap l hl)
  let U := shiftedHallTriple x y z p q r
  have uc : U.card = 3 := by
    change (T.erase r).card = 3
    rw [Finset.card_erase_of_mem hr,tc']
  by_cases c : ∀ t ∈ U, value v 2 (U.erase t) ≤ v 2 y + v 2 p
  · exact shifted_hall_first_A_spend ctx h hr ha c
  push Not at c
  obtain ⟨k,hk,hp⟩ := c
  obtain ⟨s,hs,hcs⟩ := Finset.exists_min_image U (v 2)
    (Finset.card_pos.mp (by rw [uc]; decide))
  have pay : v 2 y + v 2 p < value v 2 (U.erase s) :=
    hp.trans_le (shifted_hall_cheapest_head_value v 2 U s hs hcs k hk)
  exact remaining r s ⟨hr,hCheap,ha,hs,hcs,pay⟩

theorem shifted_hall_paid_P_guard
    {v : Valuation} {x y z p q r s : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s) :
    let P := shiftedHallPair x y z p q r s
    P.card = 2 ∧ P ⊆ threeTails x y z ∧
    (∀ (i : Agent), i = 0 ∨ i = 1 → ∀ t ∈ threeTails x y z, t ∉ P →
      v i y + v i t < v i x) ∧
    v 0 y < value v 0 P ∧
    (∀ t ∈ P, value v 2 P ≤ v 2 y + v 2 t) := by
  dsimp
  let T := shiftedHallTails x y z p q
  let U := shiftedHallTriple x y z p q r
  let P := shiftedHallPair x y z p q r s
  obtain ⟨_,tc,_⟩ := shifted_hall_physical_bank ctx h
  have hPtoU : P ⊆ U := Finset.erase_subset _ _
  have hUtoT : U ⊆ T := Finset.erase_subset _ _
  have hTtoL : T ⊆ threeTails x y z := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have pc : P.card = 2 := by
    change ((T.erase r).erase s).card = 2
    have sr : s ∈ T.erase r := bad.s_mem
    have hr : r ∈ T := bad.r_mem
    have tc' : T.card = 4 := tc
    rw [Finset.card_erase_of_mem sr,Finset.card_erase_of_mem hr,tc']
  have pl : P ⊆ threeTails x y z := hPtoU.trans (hUtoT.trans hTtoL)
  have paid : v 2 y ≤ value v 2 P := by
    have hs := bad.c_expensive
    change v 2 y + v 2 p < value v 2 P at hs
    linarith [ctx.nonnegative 2 p]
  have guard : ∀ (i : Agent), i = 0 ∨ i = 1 → ∀ t ∈ threeTails x y z, t ∉ P →
      v i y + v i t < v i x := by
    intro i hi t ht hn
    by_contra! charge
    exact hn (three_anchors_paid_pair_contains_paid_pad ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz
      ctx.no_seed hi (Or.inl rfl) ht charge P pl pc paid)
  have sn : s ∉ P := Finset.notMem_erase _ _
  have sL : s ∈ threeTails x y z := hTtoL (hUtoT bad.s_mem)
  have hVal := value_erase v 0 s U bad.s_mem
  have hU := bad.a_expensive
  change v 0 x < value v 0 U at hU
  have ap : v 0 y < value v 0 P := by
    change value v 0 U = v 0 s + value v 0 P at hVal
    linarith [guard 0 (Or.inl rfl) s sL sn]
  refine ⟨pc,pl,guard,ap,?_⟩
  intro t ht
  have hbudget := small_bundle_head_le_favorite v ctx.nonnegative 2 y
    (ctx.favorites 2) P pc.le t ht
  linarith [value_erase v 2 t P ht]

end EFXFourThird
