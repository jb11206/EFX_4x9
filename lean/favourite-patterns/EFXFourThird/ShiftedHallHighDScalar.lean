import EFXFourThird.ShiftedHallHighDStock

/-! Check the paid U | z+p+k scalar transfer under the exact high-s D veto. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem shifted_hall_high_old_T_erase_s
    {v : Valuation} {x y z p q r s : Good}
    (bad : ShiftedHallRefusal v x y z p q r s) :
    (shiftedHallTails x y z p q).erase s = insert r (shiftedHallPair x y z p q r s) := by
  let T := shiftedHallTails x y z p q
  let P := shiftedHallPair x y z p q r s
  have sr := (Finset.mem_erase.mp bad.s_mem).1
  have hr : r ∈ T.erase s := Finset.mem_erase.mpr ⟨sr.symm,bad.r_mem⟩
  have e : (T.erase s).erase r = P := by
    change (T.erase s).erase r = (T.erase r).erase s
    ext g
    simp only [Finset.mem_erase]
    tauto
  exact (Finset.insert_erase hr).symm.trans (congrArg (insert r) e)

set_option maxHeartbeats 2500000 in
theorem shifted_hall_high_D_scalar_trial
    {v : Valuation} {x y z p q r s d hmark kmark : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (pGreat : ∀ t ∈ shiftedHallJ q r s, v 3 t ≤ v 3 p)
    (hi : ShiftedHallHighResidual v x y z p q r s)
    (nat : ShiftedHallHighDRefusal v x y z p q r s d)
    (order : (hmark = s ∧ kmark = d) ∨ (hmark = d ∧ kmark = s))
    (sh : v 2 s ≤ v 2 hmark) (kh : v 2 kmark ≤ v 2 hmark)
    (floorB : v 1 y ≤ value v 1 ((insert r (insert q (shiftedHallPair x y z p q r s))).erase d)
      ∨ v 1 y ≤ value v 1 (insert kmark ({z,p} : Finset Good))) :
    HasCompleteEFX v := by
  let L := threeTails x y z
  let T := shiftedHallTails x y z p q
  let P := shiftedHallPair x y z p q r s
  let W := insert r (insert q P)
  let U := W.erase d
  let Q := U.erase q
  let Y : Finset Good := {y,hmark}
  let K : Finset Good := {p,kmark}
  let Z := insert kmark ({z,p} : Finset Good)
  have pL := Finset.mem_of_mem_erase h.p_mem
  have hT : T ⊆ L := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have sT : s ∈ T := Finset.mem_of_mem_erase bad.s_mem
  have sL := hT sT
  obtain ⟨stock,wc,wL⟩ := shifted_hall_p_high_quartet_stock ctx h bad
  have dL := wL nat.d_mem
  have dP : d ≠ p := (Finset.mem_erase.mp
    ((Finset.mem_insert.mp (stock.right_subset nat.d_mem)).resolve_left (threeTails_avoids dL).2.1)).1
  have sP : s ≠ p := (Finset.mem_erase.mp sT).1
  have hL : hmark ∈ L := by
    rcases order with e | e
    · rw [e.1]; exact sL
    · rw [e.1]; exact dL
  have kL : kmark ∈ L := by
    rcases order with e | e
    · rw [e.2]; exact dL
    · rw [e.2]; exact sL
  have kp : kmark ≠ p := by
    rcases order with e | e
    · rw [e.2]; exact dP
    · rw [e.2]; exact sP
  have hkD : v 3 kmark ≤ v 3 p := by
    rcases order with e | e
    · rw [e.2]
      exact (nat.d_min q (by simp)).trans (pGreat q (by simp [shiftedHallJ]))
    · rw [e.2]; exact pGreat s (by simp [shiftedHallJ])
  have zK : z ∉ K := by
    simp [K,(threeTails_avoids pL).2.2.symm,(threeTails_avoids kL).2.2.symm]
  have kc : K.card = 2 := by simp [K,Finset.card_insert_of_notMem,kp.symm]
  have zEq : Z = insert z K := by
    ext t
    simp only [Z,K,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (e | e | e)
      · exact Or.inr (Or.inr e)
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    · rintro (e | e | e)
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
      · exact Or.inl e
  have uc : U.card = 3 := by
    change (W.erase d).card = 3
    have hd : d ∈ W := nat.d_mem
    rw [Finset.card_erase_of_mem hd,show W.card = 4 from wc]
  have yp := (threeTails_avoids hL).2.1.symm
  have yCard : Y.card = 2 := by simp [Y,Finset.card_insert_of_notMem,yp]
  have cTot : value v 2 Y = v 2 y + v 2 hmark := value_physical_pair v 2 yp
  have cFloor : v 2 y ≤ value v 2 Y := by linarith [ctx.nonnegative 2 hmark]
  have dU : v 3 z + v 3 p < value v 3 U := nat.paid_triple
  have dUF : v 3 z ≤ value v 3 U := by linarith [ctx.nonnegative 3 p]
  have dZF : v 3 z + v 3 p ≤ value v 3 Z := by
    have zp := (threeTails_avoids pL).2.2.symm
    rw [← value_physical_pair v 3 zp]
    exact value_subset_monotone ctx.nonnegative 3 (Finset.subset_insert _ _)
  have cHi := hi.s_high
  have cP : v 2 y + v 2 p < value v 2 P := bad.c_expensive
  have hpC : v 2 p ≤ v 2 hmark := by
    linarith [le_max_left (v 2 q) (v 2 r),ctx.nonnegative 2 q]
  have uQ : U = insert q Q := (Finset.insert_erase nat.q_kept).symm
  have qQ : q ∉ Q := Finset.notMem_erase _ _
  have qL := h.q_mem
  have uL : U ⊆ L := (Finset.erase_subset _ _).trans wL
  have pP : p ∉ P := by
    intro hm
    have toT : P ⊆ T := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    exact (Finset.mem_erase.mp (toT hm)).1 rfl
  have qP : q ∉ P := by
    intro hm
    have toT : P ⊆ T := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (toT hm))).1 rfl
  have rq : r ≠ q := (Finset.mem_erase.mp (Finset.mem_of_mem_erase bad.r_mem)).1
  have crop : W.erase q = T.erase s := by
    rw [show W = insert r (insert q P) by rfl,Finset.erase_insert_of_ne rq,Finset.erase_insert qP]
    exact (shifted_hall_high_old_T_erase_s bad).symm
  have Qsmall : Q ⊆ T.erase s := by
    rw [← crop]
    intro a ha
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1,
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)⟩
  have dQ : value v 3 Q ≤ v 3 z + v 3 p := by
    have old := h.d_heads s sT
    change value v 3 (T.erase s) ≤ _ at old
    exact (value_subset_monotone ctx.nonnegative 3 Qsmall).trans
      (old.trans (by linarith [pGreat q (by simp [shiftedHallJ])]))
  have df : Favorite v 3 z := ctx.favorites 3
  have cf : Favorite v 2 y := ctx.favorites 2
  have stock0 := shifted_hall_high_D_trial_stock ctx h bad nat order
  have not_in_Q (t : Good) (ht : t ∈ Z) : t ∉ Q := by
    intro hh
    have act : t ∈ U := Finset.mem_of_mem_erase hh
    have mismatch := (stock0 t).unique (show t ∈ (![({x} : Finset Good),Y,U,Z] : Agent → Finset Good) 2 from act)
        (show t ∈ (![({x} : Finset Good),Y,U,Z] : Agent → Finset Good) 3 from ht)
    exact (by decide : (2 : Agent) ≠ 3) mismatch
  have aZ : ∀ t ∈ Z, value v 0 (Z.erase t) ≤ v 0 x := by
    rw [zEq]
    have pure : value v 0 K ≤ v 0 x :=
      (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz ctx.no_seed
        0 (Or.inl rfl) K (Finset.insert_subset_iff.mpr ⟨pL,Finset.singleton_subset_iff.mpr kL⟩) kc).le
    refine literal_insert_pair_heads 0 K z _ kc zK pure ?_
    intro t ht
    have tZ : t ∈ Z := by rw [zEq]; exact Finset.mem_insert_of_mem ht
    have tL : t ∈ L := Finset.insert_subset_iff.mpr ⟨pL,Finset.singleton_subset_iff.mpr kL⟩ ht
    exact (nat.marks 0 (Or.inl rfl) t tL (not_in_Q t tZ)).le
  have aU : ∀ t ∈ U, value v 0 (U.erase t) ≤ v 0 x := by
    intro t ht
    exact (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz ctx.no_seed
      0 (Or.inl rfl) (U.erase t) ((Finset.erase_subset _ _).trans uL)
      (by rw [Finset.card_erase_of_mem ht,uc])).le
  have cU : ∀ t ∈ U, value v 2 (U.erase t) ≤ value v 2 Y := by
    intro t ht
    have price : value v 2 U ≤ v 2 y + v 2 s := (hi.budgets d nat.d_mem).2
    exact (value_erase_le v ctx.nonnegative 2 U t ht).trans (price.trans (by rw [cTot]; linarith))
  have cZ : ∀ t ∈ Z, value v 2 (Z.erase t) ≤ value v 2 Y := by
    rw [zEq]
    have pure : value v 2 K ≤ value v 2 Y := by
      rw [value_physical_pair v 2 kp.symm,cTot]
      linarith [cf p]
    refine literal_insert_pair_heads 2 K z _ kc zK pure ?_
    intro t ht
    rcases Finset.mem_insert.mp ht with e | e
    · rw [e,cTot]; linarith [cf z]
    · rw [Finset.mem_singleton.mp e,cTot]; linarith [cf z]
  have dPaysU : ∀ t ∈ U, value v 3 (U.erase t) ≤ value v 3 Z := by
    rw [uQ]
    refine literal_insert_pair_heads 3 Q q _ nat.pair_size qQ (dQ.trans dZF) ?_
    intro t ht
    linarith [df t,pGreat q (by simp [shiftedHallJ])]
  have dPaysZ : ∀ t ∈ Z, value v 3 (Z.erase t) ≤ value v 3 U := by
    rw [zEq]
    have pure : value v 3 K ≤ value v 3 U := by
      rw [value_physical_pair v 3 kp.symm]
      linarith [df kmark]
    refine literal_insert_pair_heads 3 K z _ kc zK pure ?_
    intro t ht
    rcases Finset.mem_insert.mp ht with e | e
    · rw [e]; exact dU.le
    · rw [Finset.mem_singleton.mp e]; linarith
  have finish (B D : Finset Good)
      (side : (B = U ∧ D = Z) ∨ (B = Z ∧ D = U))
      (bf : v 1 y ≤ value v 1 B) (pref : value v 1 D ≤ value v 1 B) : HasCompleteEFX v := by
    let X : Agent → Finset Good := ![{x},B,Y,D]
    have permute (perm : Equiv.Perm Agent)
        (eq : ∀ j, X j = (![({x} : Finset Good),Y,U,Z] : Agent → Finset Good) (perm j)) :
        Complete X := by
      intro g
      obtain ⟨i,hi,hu⟩ := stock0 g
      refine ⟨perm.symm i,by change g ∈ X (perm.symm i); rw [eq,perm.apply_symm_apply]; exact hi,?_⟩
      intro j hj
      apply perm.injective
      rw [perm.apply_symm_apply]
      change g ∈ X j at hj
      rw [eq] at hj
      exact hu (perm j) hj
    have complete : Complete X := by
      rcases side with e | e
      · let perm := Equiv.swap (1 : Agent) 2
        refine permute perm ?_
        intro j
        fin_cases j
        · rfl
        · change B = U; exact e.1
        · rfl
        · change D = Z; exact e.2
      · let perm := (Equiv.swap (1 : Agent) 2).trans (Equiv.swap (2 : Agent) 3)
        refine permute perm ?_
        intro j
        fin_cases j
        · rfl
        · change B = Z; exact e.1
        · rfl
        · change D = U; exact e.2
    have aBudget (S : Finset Good) (ss : S = B ∨ S = D) :
        ∀ t ∈ S, value v 0 (S.erase t) ≤ v 0 x := by
      rcases side with e | e <;> rcases ss with ss | ss
      · rw [ss,e.1]; exact aU
      · rw [ss,e.2]; exact aZ
      · rw [ss,e.1]; exact aZ
      · rw [ss,e.2]; exact aU
    have cBudget (S : Finset Good) (ss : S = B ∨ S = D) :
        ∀ t ∈ S, value v 2 (S.erase t) ≤ value v 2 Y := by
      rcases side with e | e <;> rcases ss with ss | ss
      · rw [ss,e.1]; exact cU
      · rw [ss,e.2]; exact cZ
      · rw [ss,e.1]; exact cZ
      · rw [ss,e.2]; exact cU
    have dPay : ∀ t ∈ B, value v 3 (B.erase t) ≤ value v 3 D := by
      rcases side with e | e
      · rw [e.1,e.2]; exact dPaysU
      · rw [e.1,e.2]; exact dPaysZ
    have dFloor : v 3 z ≤ value v 3 D := by
      rcases side with e | e
      · rw [e.2]; linarith [ctx.nonnegative 3 p]
      · rw [e.2]; exact dUF
    refine ⟨X,complete,?_⟩
    intro i j g hg
    fin_cases j
    · have he : g = x := by simpa [X] using hg
      subst g
      simpa [X,value] using value_nonnegative v ctx.nonnegative i (X i)
    · change g ∈ B at hg
      fin_cases i
      · simpa [X,value] using aBudget B (Or.inl rfl) g hg
      · exact value_erase_le v ctx.nonnegative 1 B g hg
      · exact cBudget B (Or.inl rfl) g hg
      · exact dPay g hg
    · change g ∈ Y at hg
      fin_cases i
      · simpa [X,value] using small_bundle_head_le_favorite v ctx.nonnegative 0 x (ctx.favorites 0) Y yCard.le g hg
      · refine literal_small_packet_head_from_atom_caps ctx.nonnegative 1 Y _ yCard.le
          (value_nonnegative v ctx.nonnegative 1 B) ?_ g hg
        intro t ht
        rcases Finset.mem_insert.mp ht with e | e
        · rw [e]; exact bf
        · rw [Finset.mem_singleton.mp e]; exact (ctx.pure_ceiling hmark hL).trans bf
      · exact value_erase_le v ctx.nonnegative 2 Y g hg
      · exact (small_bundle_head_le_favorite v ctx.nonnegative 3 z (ctx.favorites 3) Y yCard.le g hg).trans dFloor
    · change g ∈ D at hg
      fin_cases i
      · simpa [X,value] using aBudget D (Or.inr rfl) g hg
      · exact (value_erase_le v ctx.nonnegative 1 D g hg).trans pref
      · exact cBudget D (Or.inr rfl) g hg
      · exact value_erase_le v ctx.nonnegative 3 D g hg
  rcases le_total (value v 1 U) (value v 1 Z) with eq | eq
  · apply finish Z U (Or.inr ⟨rfl,rfl⟩) _ eq
    rcases floorB with f | f
    · exact f.trans eq
    · exact f
  · apply finish U Z (Or.inl ⟨rfl,rfl⟩) _ eq
    rcases floorB with f | f
    · exact f
    · exact f.trans eq

end EFXFourThird
