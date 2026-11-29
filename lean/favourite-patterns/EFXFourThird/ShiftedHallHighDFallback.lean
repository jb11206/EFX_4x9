import EFXFourThird.ShiftedHallHighDScalar

/-! Exact fallback when both active choices leave B below y_B. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

private theorem shifted_hall_high_swap_middle {A B C D : Finset Good}
    (h : Complete (![A,B,C,D] : Agent → Finset Good)) :
    Complete (![A,C,B,D] : Agent → Finset Good) := by
  intro g
  obtain ⟨i,hi,hu⟩ := h g
  let e := Equiv.swap (1 : Agent) 2
  have he (j : Agent) : (![A,C,B,D] : Agent → Finset Good) j =
      (![A,B,C,D] : Agent → Finset Good) (e j) := by fin_cases j <;> rfl
  refine ⟨e.symm i,?_ ,?_⟩
  · change g ∈ (![A,C,B,D] : Agent → Finset Good) (e.symm i)
    rw [he,Equiv.apply_symm_apply]; exact hi
  · intro j hj
    apply e.injective
    rw [Equiv.apply_symm_apply]
    change g ∈ (![A,C,B,D] : Agent → Finset Good) j at hj
    rw [he] at hj
    exact hu (e j) hj

set_option maxHeartbeats 2400000 in
theorem shifted_hall_high_D_B_floor_refused_fallback
    {v : Valuation} {x y z p q r s d : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (hi : ShiftedHallHighResidual v x y z p q r s)
    (nat : ShiftedHallHighDRefusal v x y z p q r s d)
    (short : v 1 z + v 1 p < v 1 y) : HasCompleteEFX v := by
  let L := threeTails x y z
  let T := shiftedHallTails x y z p q
  let P := shiftedHallPair x y z p q r s
  let W := insert r (insert q P)
  let U := W.erase d
  let Q := U.erase q
  let B : Finset Good := {y,s}
  let C := insert r P
  let K : Finset Good := {p,q}
  let D := insert q ({z,p} : Finset Good)
  let X : Agent → Finset Good := ![{x},B,C,D]
  have pL := Finset.mem_of_mem_erase h.p_mem
  have qL := h.q_mem
  have hT : T ⊆ L := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have sT : s ∈ T := Finset.mem_of_mem_erase bad.s_mem
  have sL := hT sT
  have rL := hT bad.r_mem
  obtain ⟨pc,pl,_,_,_⟩ := shifted_hall_paid_P_guard ctx h bad
  obtain ⟨stock,wc,wL⟩ := shifted_hall_p_high_quartet_stock ctx h bad
  have qW : q ∈ W := by simp [W]
  have rP : r ∉ P := fun hm => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hm)).1 rfl
  have qP : q ∉ P := fun hm => (Finset.mem_erase.mp (Finset.mem_of_mem_erase
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm)))).1 rfl
  have rq := (Finset.mem_erase.mp (Finset.mem_of_mem_erase bad.r_mem)).1
  have hCrop : W.erase q = C := by
    rw [show W = insert r (insert q P) by rfl,Finset.erase_insert_of_ne rq,Finset.erase_insert qP]
  have oldCrop : T.erase s = C := shifted_hall_high_old_T_erase_s bad
  have highStock := padded_native_mount_inventory ctx.xy ctx.xz ctx.yz pL stock.symm qW
  have stock' : Complete X := by
    have eq : Complete (![({x} : Finset Good),W.erase q,B,D] : Agent → Finset Good) := highStock
    rw [hCrop] at eq
    exact shifted_hall_high_swap_middle eq
  have bf0 := (threeTails_avoids sL).2.1.symm
  have bCrd : B.card = 2 := by simp [B,Finset.card_insert_of_notMem,bf0]
  have bTot : value v 1 B = v 1 y + v 1 s := value_physical_pair v 1 bf0
  have pP : p ∉ P := by
    have toT : P ⊆ T := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    intro he
    exact (Finset.mem_erase.mp (toT he)).1 rfl
  have pR : p ≠ r := (Finset.mem_erase.mp bad.r_mem).1.symm
  have pQ := (Finset.mem_erase.mp h.p_mem).1
  have pW : p ∉ W := by simp [W,pR,pQ,pP]
  have pN : p ∉ Q := fun hm => pW (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))
  have qN : q ∉ Q := Finset.notMem_erase _ _
  have zp := (threeTails_avoids pL).2.2.symm
  have zq := (threeTails_avoids qL).2.2.symm
  have kc : K.card = 2 := by simp [K,Finset.card_insert_of_notMem,pQ]
  have hzK : z ∉ K := by simp [K,zp,zq]
  have zEq : D = insert z K := by
    ext a
    simp only [D,K,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (e | e | e)
      · exact Or.inr (Or.inr e)
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    · rintro (e | e | e)
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
      · exact Or.inl e
  have cSize : C.card = 3 := by rw [Finset.card_insert_of_notMem rP,pc]
  have cSub : C ⊆ L := Finset.insert_subset_iff.mpr ⟨rL,pl⟩
  have cTot : value v 2 C = v 2 r + value v 2 P := value_insert v 2 r P rP
  have hcOld : v 2 y + v 2 p < value v 2 P := bad.c_expensive
  have hcLow := hi.qr_low
  have cFloor : v 2 y ≤ value v 2 C := by
    linarith [ctx.nonnegative 2 r,ctx.nonnegative 2 p]
  have dFloor : v 3 z ≤ value v 3 D := by
    exact atom_le_whole_of_member ctx.nonnegative 3 D (by simp [D])
  have dOrig : v 3 z + v 3 q ≤ value v 3 D := by
    rw [← value_physical_pair v 3 zq]
    apply value_subset_monotone ctx.nonnegative 3
    intro a ha
    rcases Finset.mem_insert.mp ha with e | e
    · rw [e]; simp [D]
    · rw [Finset.mem_singleton.mp e]; simp [D]
  have cs : v 1 q + v 1 r < v 1 s := hi.b_spread
  have cf : Favorite v 2 y := ctx.favorites 2
  have ak : value v 0 K ≤ v 0 x :=
    (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz ctx.no_seed
      0 (Or.inl rfl) K (Finset.insert_subset_iff.mpr ⟨pL,Finset.singleton_subset_iff.mpr qL⟩) kc).le
  have aMixed : ∀ t ∈ K, v 0 z + v 0 t ≤ v 0 x := by
    intro t ht
    rcases Finset.mem_insert.mp ht with e | e
    · rw [e]; exact (nat.marks 0 (Or.inl rfl) p pL pN).le
    · rw [Finset.mem_singleton.mp e]; exact (nat.marks 0 (Or.inl rfl) q qL qN).le
  have bk : value v 1 K ≤ value v 1 B := by
    rw [value_physical_pair v 1 pQ,bTot]
    linarith [ctx.pure_ceiling p pL,ctx.nonnegative 1 r]
  have bMixed : ∀ t ∈ K, v 1 z + v 1 t ≤ value v 1 B := by
    intro t ht
    rcases Finset.mem_insert.mp ht with e | e
    · rw [e,bTot]; linarith [ctx.nonnegative 1 s]
    · rw [Finset.mem_singleton.mp e,bTot]; linarith [ctx.anchor_order,ctx.nonnegative 1 r]
  have ck : value v 2 K ≤ value v 2 C := by
    rw [value_physical_pair v 2 pQ]
    linarith [cf p,ctx.nonnegative 2 r]
  have cMixed : ∀ t ∈ K, v 2 z + v 2 t ≤ value v 2 C := by
    intro t ht
    rcases Finset.mem_insert.mp ht with e | e
    · rw [e]; linarith [cf z,ctx.nonnegative 2 r]
    · rw [Finset.mem_singleton.mp e]; linarith [cf z,ctx.nonnegative 2 r]
  refine ⟨X,stock',?_⟩
  intro i j g hg
  fin_cases j
  · have e : g = x := by simpa [X] using hg
    subst g
    simpa [X,value] using value_nonnegative v ctx.nonnegative i (X i)
  · change g ∈ B at hg
    fin_cases i
    · simpa [X,value] using small_bundle_head_le_favorite v ctx.nonnegative 0 x (ctx.favorites 0) B bCrd.le g hg
    · exact value_erase_le v ctx.nonnegative 1 B g hg
    · exact (small_bundle_head_le_favorite v ctx.nonnegative 2 y (ctx.favorites 2) B bCrd.le g hg).trans cFloor
    · exact (small_bundle_head_le_favorite v ctx.nonnegative 3 z (ctx.favorites 3) B bCrd.le g hg).trans dFloor
  · change g ∈ C at hg
    fin_cases i
    · have cap := (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz ctx.no_seed
        0 (Or.inl rfl) (C.erase g) ((Finset.erase_subset _ _).trans cSub)
        (by rw [Finset.card_erase_of_mem hg,cSize])).le
      simpa [X,value] using cap
    · have bc : value v 1 C ≤ value v 1 B := by
        rw [bTot,← hCrop]
        exact (hi.budgets q qW).1
      exact (value_erase_le v ctx.nonnegative 1 C g hg).trans bc
    · exact value_erase_le v ctx.nonnegative 2 C g hg
    · have dc : value v 3 C ≤ value v 3 D := by
        rw [← oldCrop]
        exact (h.d_heads s sT).trans dOrig
      exact (value_erase_le v ctx.nonnegative 3 C g hg).trans dc
  · change g ∈ D at hg
    have inZ : g ∈ insert z K := zEq ▸ hg
    fin_cases i
    · have cap := literal_insert_pair_heads 0 K z _ kc hzK ak aMixed g inZ
      rw [← zEq] at cap
      simpa [X,value] using cap
    · have cap := literal_insert_pair_heads 1 K z _ kc hzK bk bMixed g inZ
      rwa [← zEq] at cap
    · have cap := literal_insert_pair_heads 2 K z _ kc hzK ck cMixed g inZ
      rwa [← zEq] at cap
    · exact value_erase_le v ctx.nonnegative 3 D g hg

theorem shifted_hall_high_D_complete
    {v : Valuation} {x y z p q r s d : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (pGreat : ∀ t ∈ shiftedHallJ q r s, v 3 t ≤ v 3 p)
    (hi : ShiftedHallHighResidual v x y z p q r s)
    (nat : ShiftedHallHighDRefusal v x y z p q r s d) : HasCompleteEFX v := by
  let U := (insert r (insert q (shiftedHallPair x y z p q r s))).erase d
  have pick (hm km : Good) (order : (hm = s ∧ km = d) ∨ (hm = d ∧ km = s))
      (sh : v 2 s ≤ v 2 hm) (kh : v 2 km ≤ v 2 hm) : HasCompleteEFX v := by
    by_cases b : v 1 y ≤ value v 1 U ∨ v 1 y ≤ value v 1 (insert km ({z,p} : Finset Good))
    · exact shifted_hall_high_D_scalar_trial ctx h bad pGreat hi nat order sh kh b
    push Not at b
    have zp := (threeTails_avoids (Finset.mem_of_mem_erase h.p_mem)).2.2.symm
    have raw : v 1 z + v 1 p ≤ value v 1 (insert km ({z,p} : Finset Good)) := by
      rw [← value_physical_pair v 1 zp]
      exact value_subset_monotone ctx.nonnegative 1 (Finset.subset_insert _ _)
    exact shifted_hall_high_D_B_floor_refused_fallback ctx h bad hi nat (raw.trans_lt b.2)
  rcases le_total (v 2 d) (v 2 s) with hh | hh
  · exact pick s d (Or.inl ⟨rfl,rfl⟩) le_rfl hh
  · exact pick d s (Or.inr ⟨rfl,rfl⟩) hh hh

end EFXFourThird
