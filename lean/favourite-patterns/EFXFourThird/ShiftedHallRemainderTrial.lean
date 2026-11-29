import EFXFourThird.ShiftedHallGreatestQ

/-! First actual trial for the greatest D mark in the crop remainder. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem shifted_hall_remainder_pad_stock
    {v : Valuation} {x y z p q b : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (hb : b ∈ shiftedHallTails x y z p q) :
    ScalarStock (insert y ((threeTails x y z).erase b))
      (insert y ({p,q} : Finset Good)) ((shiftedHallTails x y z p q).erase b) := by
  let L := threeTails x y z
  let T := shiftedHallTails x y z p q
  have pL : p ∈ L := Finset.mem_of_mem_erase h.p_mem
  have pQ : p ≠ q := (Finset.mem_erase.mp h.p_mem).1
  have qL : q ∈ L := h.q_mem
  have bp : b ≠ p := (Finset.mem_erase.mp hb).1
  have bq : b ≠ q := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hb)).1
  have hyL : y ∉ L := fun h => (threeTails_avoids h).2.1 rfl
  have mid (g : Good) : g ∈ T.erase b ↔ g ≠ b ∧ g ≠ p ∧ g ≠ q ∧ g ∈ L := by
    simp [T,shiftedHallTails,L,Finset.mem_erase]
  constructor
  · apply Finset.disjoint_left.mpr
    intro g hg ht
    obtain ⟨_,np,nq,gL⟩ := (mid g).mp ht
    rcases Finset.mem_insert.mp hg with e | e
    · exact hyL (e ▸ gL)
    · rcases Finset.mem_insert.mp e with f | f
      · exact np f
      · exact nq (Finset.mem_singleton.mp f)
  · ext g
    change (g ∈ insert y ({p,q} : Finset Good) ∪ T.erase b) ↔ g ∈ insert y (L.erase b)
    rw [Finset.mem_union,mid]
    simp only [Finset.mem_insert,Finset.mem_singleton,Finset.mem_erase]
    constructor
    · rintro ((hy | hp | hq) | ⟨gb,_,_,gL⟩)
      · exact Or.inl hy
      · exact Or.inr ⟨fun hh => bp (hh.symm.trans hp),hp.symm ▸ pL⟩
      · exact Or.inr ⟨fun hh => bq (hh.symm.trans hq),hq.symm ▸ qL⟩
      · exact Or.inr ⟨gb,gL⟩
    · rintro (hy | ⟨gb,gL⟩)
      · exact Or.inl (Or.inl hy)
      · by_cases gp : g = p
        · exact Or.inl (Or.inr (Or.inl gp))
        by_cases gq : g = q
        · exact Or.inl (Or.inr (Or.inr gq))
        exact Or.inr ⟨gb,gp,gq,gL⟩

set_option maxHeartbeats 1500000 in
theorem shifted_hall_remainder_pad_first_trial
    {v : Valuation} {x y z p q r s b : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (hb : b ∈ shiftedHallTails x y z p q)
    (bP : b ∉ shiftedHallPair x y z p q r s)
    (pb : v 3 p ≤ v 3 b) (qb : v 3 q ≤ v 3 b)
    (cf : ∀ t ∈ insert y ({p,q} : Finset Good),
      value v 2 ((insert y ({p,q} : Finset Good)).erase t) ≤
        value v 2 ((shiftedHallTails x y z p q).erase b)) : HasCompleteEFX v := by
  let T := shiftedHallTails x y z p q
  let P := shiftedHallPair x y z p q r s
  let E : Finset Good := {p,q}
  let B := insert y E
  let C := T.erase b
  have pL := Finset.mem_of_mem_erase h.p_mem
  have qL := h.q_mem
  have hT : T ⊆ threeTails x y z := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have bL := hT hb
  have hpq := (Finset.mem_erase.mp h.p_mem).1
  have Ecard : E.card = 2 := by simp [E,Finset.card_insert_of_notMem,hpq]
  have yhP := (threeTails_avoids pL).2.1.symm
  have yhQ := (threeTails_avoids qL).2.1.symm
  have hyE : y ∉ E := by simp [E,yhP,yhQ]
  have hPtoT : P ⊆ T := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have pP : p ∉ P := fun ht => (Finset.mem_erase.mp (hPtoT ht)).1 rfl
  have qP : q ∉ P := fun ht => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hPtoT ht))).1 rfl
  obtain ⟨_,tc,_⟩ := shifted_hall_physical_bank ctx h
  obtain ⟨pc,pl,noMarket,_,_⟩ := shifted_hall_paid_P_guard ctx h bad
  have hCcard : C.card = 3 := by
    change (T.erase b).card = 3
    rw [Finset.card_erase_of_mem hb]
    rw [show T.card = 4 from tc]
  have cFloor : v 2 y ≤ value v 2 C := by
    have pFloor : v 2 y ≤ value v 2 P := by
      have ex := bad.c_expensive
      change v 2 y + v 2 p < value v 2 P at ex
      linarith [ctx.nonnegative 2 p]
    exact pFloor.trans (value_subset_monotone ctx.nonnegative 2
      (fun a ha => Finset.mem_erase.mpr ⟨fun he => bP (he ▸ ha),hPtoT ha⟩))
  have bFloor : v 1 y ≤ value v 1 B :=
    atom_le_whole_of_member ctx.nonnegative 1 B (by simp [B])
  have bOld : v 1 y + v 1 p ≤ value v 1 B := by
    rw [← value_physical_pair v 1 yhP]
    apply value_subset_monotone ctx.nonnegative 1
    intro a ha
    simp only [B,E,Finset.mem_insert,Finset.mem_singleton] at ha ⊢
    tauto
  have ae : value v 0 E ≤ v 0 x :=
    (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz ctx.no_seed 0
      (Or.inl rfl) E (Finset.insert_subset_iff.mpr ⟨pL,Finset.singleton_subset_iff.mpr qL⟩) Ecard).le
  have ay : ∀ a ∈ E, v 0 y + v 0 a ≤ v 0 x := by
    intro a ha
    rcases Finset.mem_insert.mp ha with hp | hq
    · rw [hp]; exact (noMarket 0 (Or.inl rfl) p pL pP).le
    · rw [Finset.mem_singleton.mp hq]; exact (noMarket 0 (Or.inl rfl) q qL qP).le
  have dFav : Favorite v 3 z := ctx.favorites 3
  have de : value v 3 E ≤ v 3 z + v 3 b := by
    rw [value_physical_pair v 3 hpq]
    linarith [dFav p]
  have dy : ∀ a ∈ E, v 3 y + v 3 a ≤ v 3 z + v 3 b := by
    intro a ha
    rcases Finset.mem_insert.mp ha with hp | hq
    · rw [hp]; linarith [dFav y]
    · rw [Finset.mem_singleton.mp hq]; linarith [dFav y]
  refine shifted_hall_guarded_active_same_width ctx bL B C (shifted_hall_remainder_pad_stock ctx h hb)
    (literal_insert_pair_heads 0 E y _ Ecard hyE ae ay) ?_
    (literal_insert_pair_heads 3 E y _ Ecard hyE de dy) ?_ bFloor cFloor ?_ cf
  · intro a ha
    have ac : (C.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha,hCcard]
    have sub : C.erase a ⊆ threeTails x y z :=
      (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans hT)
    exact (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz
      ctx.no_seed 0 (Or.inl rfl) (C.erase a) sub ac).le
  · intro a ha
    exact (value_erase_le v ctx.nonnegative 3 C a ha).trans
      ((h.d_heads b hb).trans (by linarith))
  · intro a ha
    exact (value_erase_le v ctx.nonnegative 1 C a ha).trans ((h.b_heads b hb).trans bOld)

/-- Failure of the first remainder-pad trial at C is precisely an
over-expensive y+q head; its other mixed head is already paid. -/
theorem shifted_hall_first_remainder_C_tariff
    {v : Valuation} {x y z p q r s a b : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (aP : a ∉ shiftedHallPair x y z p q r s)
    (crop : (shiftedHallTails x y z p q).erase b =
      insert a (shiftedHallPair x y z p q r s))
    (cNo : ¬ ∀ t ∈ insert y ({p,q} : Finset Good),
      value v 2 ((insert y ({p,q} : Finset Good)).erase t) ≤
        value v 2 ((shiftedHallTails x y z p q).erase b)) :
    value v 2 (shiftedHallPair x y z p q r s) - v 2 y + v 2 a < v 2 q := by
  let P := shiftedHallPair x y z p q r s
  let E : Finset Good := {p,q}
  let C := (shiftedHallTails x y z p q).erase b
  have hpL := Finset.mem_of_mem_erase h.p_mem
  have hpq := (Finset.mem_erase.mp h.p_mem).1
  have hyP := (threeTails_avoids hpL).2.1.symm
  have hyQ := (threeTails_avoids h.q_mem).2.1.symm
  have hEc : E.card = 2 := by simp [E,Finset.card_insert_of_notMem,hpq]
  have hyE : y ∉ E := by simp [E,hyP,hyQ]
  have cp : value v 2 C = v 2 a + value v 2 P := by
    change value v 2 ((shiftedHallTails x y z p q).erase b) = _
    rw [crop,value_insert v 2 a P aP]
  have paid := bad.c_expensive
  change v 2 y + v 2 p < value v 2 P at paid
  change value v 2 P - v 2 y + v 2 a < v 2 q
  by_contra! no
  have fav : Favorite v 2 y := ctx.favorites 2
  have pure : value v 2 E ≤ value v 2 C := by
    rw [value_physical_pair v 2 hpq]
    linarith [fav p]
  refine cNo (literal_insert_pair_heads 2 E y _ hEc hyE pure ?_)
  intro t ht
  rcases Finset.mem_insert.mp ht with h | h
  · rw [h]; linarith [ctx.nonnegative 2 a]
  · rw [Finset.mem_singleton.mp h]; linarith

end EFXFourThird

/-! Exact B tariff remaining after the crop-remainder pad is used. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 1200000 in
theorem shifted_hall_second_remainder_B_tariff
    {v : Valuation} {x y z p q r s a b : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (ha : a ∈ shiftedHallTails x y z p q) (hb : b ∈ shiftedHallTails x y z p q)
    (aP : a ∉ shiftedHallPair x y z p q r s)
    (bP : b ∉ shiftedHallPair x y z p q r s)
    (aCrop : (shiftedHallTails x y z p q).erase b = insert a (shiftedHallPair x y z p q r s))
    (bCrop : (shiftedHallTails x y z p q).erase a = insert b (shiftedHallPair x y z p q r s))
    (fee : ¬ ∀ t ∈ insert q (shiftedHallPair x y z p q r s),
      value v 1 ((insert q (shiftedHallPair x y z p q r s)).erase t) ≤ v 1 y + v 1 p + v 1 a) :
    (∃ d ∈ shiftedHallPair x y z p q r s, v 1 y + v 1 p + v 1 a < v 1 q + v 1 d) ∧
    v 1 p + v 1 a < v 1 q ∧
    value v 1 (shiftedHallPair x y z p q r s) - v 1 y + max (v 1 a) (v 1 b) ≤ v 1 p := by
  let P := shiftedHallPair x y z p q r s
  let T := shiftedHallTails x y z p q
  obtain ⟨pc,pl,_,_,_⟩ := shifted_hall_paid_P_guard ctx h bad
  have aa : value v 1 (T.erase b) ≤ v 1 y + v 1 p := h.b_heads b hb
  have bb : value v 1 (T.erase a) ≤ v 1 y + v 1 p := h.b_heads a ha
  change value v 1 ((shiftedHallTails x y z p q).erase b) ≤ _ at aa
  change value v 1 ((shiftedHallTails x y z p q).erase a) ≤ _ at bb
  rw [aCrop,value_insert v 1 a P aP] at aa
  rw [bCrop,value_insert v 1 b P bP] at bb
  have top : value v 1 P - v 1 y + max (v 1 a) (v 1 b) ≤ v 1 p := by
    rcases le_total (v 1 a) (v 1 b) with ho | ho
    · rw [max_eq_right ho]; linarith
    · rw [max_eq_left ho]; linarith
  have qp : q ∉ P := by
    have hPT : P ⊆ T := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    intro hm
    exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hPT hm))).1 rfl
  have raw : value v 1 P ≤ v 1 y + v 1 p + v 1 a := by
    linarith [ctx.nonnegative 1 a]
  have mixed : ∃ d ∈ P, v 1 y + v 1 p + v 1 a < v 1 q + v 1 d := by
    by_contra! all
    exact fee (literal_insert_pair_heads 1 P q _ pc qp raw all)
  obtain ⟨d,hd,refuse⟩ := mixed
  exact ⟨⟨d,hd,refuse⟩,by linarith [ctx.pure_ceiling d (pl hd)],top⟩

end EFXFourThird
