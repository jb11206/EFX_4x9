import EFXFourThird.ShiftedHallStrongDUnmarkedStock

/-! The two exact unmarked pure-D placements. A real B refusal of
the first placement forces the original p mark to B. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 3800000 in
theorem shifted_hall_strong_D_pure_unmarked_complete
    {v : Valuation} {x y z p q r s : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (pGreat : ∀ t ∈ shiftedHallJ q r s, v 3 t ≤ v 3 p)
    (gap : ShiftedHallStrongCGap v x y z p q r s)
    (fee : v 3 z + v 3 p < value v 3 (shiftedHallJ q r s))
    (yCheap : ∀ t ∈ shiftedHallJ q r s, v 3 y ≤ v 3 t)
    (noZ : ∀ t ∈ threeTails x y z, v 0 z + v 0 t ≤ v 0 x) :
    HasCompleteEFX v := by
  let L := threeTails x y z
  let P := shiftedHallPair x y z p q r s
  let J := shiftedHallJ q r s
  obtain ⟨st,jc,jsub⟩ := shifted_hall_greatest_p_stock ctx h bad
  obtain ⟨pc,pl,noY,_,delta⟩ := shifted_hall_paid_P_guard ctx h bad
  have jc' : J.card = 3 := jc
  obtain ⟨t,ht,min⟩ := Finset.exists_min_image J (v 1) (Finset.card_pos.mp (by rw [jc']; decide))
  let K := J.erase t
  let H : Finset Good := {p,t}
  let U := insert y K
  let Z := insert t ({z,p} : Finset Good)
  let U' := insert y H
  let Z' := insert z K
  let R := insert p J
  have jL : J ⊆ L := jsub.trans (Finset.erase_subset _ _)
  have pL := Finset.mem_of_mem_erase h.p_mem
  have tL := jL ht
  have kL : K ⊆ L := (Finset.erase_subset _ _).trans jL
  obtain ⟨tx,ty,tz⟩ := threeTails_avoids tL
  obtain ⟨px,py,pz⟩ := threeTails_avoids pL
  have tp : t ≠ p := (Finset.mem_erase.mp (jsub ht)).1
  have hc : H.card = 2 := by simp [H,Finset.card_insert_of_notMem,tp.symm]
  have kc : K.card = 2 := by
    change ((shiftedHallJ q r s).erase t).card = 2
    have ht' : t ∈ shiftedHallJ q r s := ht
    rw [Finset.card_erase_of_mem ht',jc]
  have yK : y ∉ K := fun a => (threeTails_avoids (kL a)).2.1 rfl
  have zK : z ∉ K := fun a => (threeTails_avoids (kL a)).2.2 rfl
  have yH : y ∉ H := by simp [H,py.symm,ty.symm]
  have zH : z ∉ H := by simp [H,pz.symm,tz.symm]
  have zeq : Z = insert z H := by
    ext g
    simp only [Z,H,Finset.mem_insert,Finset.mem_singleton]
    tauto
  have hR : H ⊆ R := by
    intro d hd
    rcases Finset.mem_insert.mp hd with e | e
    · rw [e]; exact Finset.mem_insert_self _ _
    · rw [Finset.mem_singleton.mp e]; exact Finset.mem_insert_of_mem ht
  have kR : K ⊆ R := (Finset.erase_subset _ _).trans (Finset.subset_insert _ _)
  have RL : R ⊆ L := Finset.insert_subset_iff.mpr ⟨pL,jL⟩
  have pP : p ∉ P := fun hm => (Finset.mem_erase.mp
    (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hm))).1 rfl
  have notP (d : Good) (hd : d ∈ R) : d ∉ P := by
    rcases Finset.mem_insert.mp hd with e | e
    · rw [e]; exact pP
    · intro hp
      exact Finset.disjoint_left.mp st.disjoint hp (Finset.mem_insert_of_mem e)
  have cPaid : v 2 y + v 2 p < value v 2 P := bad.c_expensive
  have cf : v 2 y ≤ value v 2 P := by linarith [ctx.nonnegative 2 p]
  have cFav : Favorite v 2 y := ctx.favorites 2
  have dFav : Favorite v 3 z := ctx.favorites 3
  have cAtom (d : Good) (hd : d ∈ R) : v 2 d ≤ value v 2 P - v 2 y := by
    rcases Finset.mem_insert.mp hd with e | e
    · rw [e]; linarith
    · exact (shifted_hall_strong_C_atom_price ctx gap e).le
  have aGuard (c : Good) (S : Finset Good) (sub : S ⊆ R)
      (sc : S.card = 2) (fresh : c ∉ S) (casec : c = y ∨ c = z) :
      ∀ g ∈ insert c S, value v 0 ((insert c S).erase g) ≤ v 0 x := by
    have pcost := (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz ctx.no_seed
      0 (Or.inl rfl) S (sub.trans RL) sc).le
    refine literal_insert_pair_heads 0 S c _ sc fresh pcost ?_
    intro d hd
    rcases casec with e | e
    · rw [e]; exact (noY 0 (Or.inl rfl) d (RL (sub hd)) (notP d (sub hd))).le
    · rw [e]; exact noZ d (RL (sub hd))
  have cGuard (c : Good) (S : Finset Good) (sub : S ⊆ R)
      (sc : S.card = 2) (fresh : c ∉ S) :
      ∀ g ∈ insert c S, value v 2 ((insert c S).erase g) ≤ value v 2 P := by
    have pcost : value v 2 S ≤ value v 2 P := by
      obtain ⟨a,b,ab,ee⟩ := Finset.card_eq_two.mp sc
      have ha : a ∈ S := by rw [ee]; simp
      have hb : b ∈ S := by rw [ee]; simp
      rw [ee,value_physical_pair v 2 ab]
      linarith [cFav a,cAtom b (sub hb)]
    exact literal_insert_pair_heads 2 S c _ sc fresh pcost
      (fun d hd => by linarith [cFav c,cAtom d (sub hd)])
  have Kz : value v 3 K ≤ v 3 z + v 3 p := by
    obtain ⟨a,b,ab,ee⟩ := Finset.card_eq_two.mp kc
    have ha : a ∈ K := by rw [ee]; simp
    rw [ee,value_physical_pair v 3 ab]
    linarith [dFav b,pGreat a (Finset.mem_of_mem_erase ha)]
  have dHeadU : ∀ g ∈ U, value v 3 (U.erase g) ≤ value v 3 K := by
    refine literal_insert_pair_heads 3 K y _ kc yK le_rfl ?_
    intro d hd
    obtain ⟨a,b,ab,ee⟩ := Finset.card_eq_two.mp kc
    have aa : a ∈ K := by rw [ee]; simp
    have bb : b ∈ K := by rw [ee]; simp
    rw [ee,value_physical_pair v 3 ab]
    have alt : d = a ∨ d = b := by simpa [ee] using hd
    rcases alt with e | e
    · rw [e]; linarith [yCheap b (Finset.mem_of_mem_erase bb)]
    · rw [e]; linarith [yCheap a (Finset.mem_of_mem_erase aa)]
  have dZ : v 3 z + v 3 p ≤ value v 3 Z := by
    rw [← value_physical_pair v 3 pz.symm]
    exact value_subset_monotone ctx.nonnegative 3 (Finset.subset_insert _ _)
  obtain ⟨first,second⟩ := shifted_hall_strong_D_unmarked_stock ctx h bad (t := t) ht
  by_cases bCap : ∀ g ∈ Z, value v 1 (Z.erase g) ≤ value v 1 U
  · exact shifted_hall_strong_D_fixed_owners ctx U P Z first pc.le
      (atom_le_whole_of_member ctx.nonnegative 1 U (Finset.mem_insert_self _ _))
      cf (by linarith [ctx.nonnegative 3 p]) (fun d hd => ctx.pure_ceiling d (pl hd))
      (aGuard y K kR kc yK (Or.inl rfl))
      (by rw [zeq]; exact aGuard z H hR hc zH (Or.inr rfl))
      (cGuard y K kR kc yK) (by rw [zeq]; exact cGuard z H hR hc zH)
      (fun g hg => (dHeadU g hg).trans (Kz.trans dZ)) bCap
  have tKB : v 1 t ≤ value v 1 K := by
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (by rw [kc]; decide : 0 < K.card)
    exact (min a (Finset.mem_of_mem_erase ha)).trans (atom_le_whole_of_member ctx.nonnegative 1 K ha)
  have uB : value v 1 U = v 1 y + value v 1 K := value_insert _ _ _ _ yK
  have pB : value v 1 K < v 1 p := by
    by_contra! pp
    apply bCap
    rw [zeq]
    have pure : value v 1 H ≤ value v 1 U := by
      rw [value_physical_pair v 1 tp.symm,uB]
      linarith [ctx.pure_ceiling p pL]
    refine literal_insert_pair_heads 1 H z _ hc zH pure ?_
    intro d hd
    rcases Finset.mem_insert.mp hd with e | e
    · rw [e,uB]; linarith [ctx.anchor_order]
    · rw [Finset.mem_singleton.mp e,uB]; linarith [ctx.anchor_order]
  have upB : value v 1 U' = v 1 y + v 1 p + v 1 t := by
    rw [value_insert v 1 y H yH,value_physical_pair v 1 tp.symm]
    ring
  have bZ' : ∀ g ∈ Z', value v 1 (Z'.erase g) ≤ value v 1 U' := by
    have pure : value v 1 K ≤ value v 1 U' := by
      rw [upB]; linarith [ctx.nonnegative 1 y,ctx.nonnegative 1 t]
    refine literal_insert_pair_heads 1 K z _ kc zK pure ?_
    intro d hd
    have db := atom_le_whole_of_member ctx.nonnegative 1 K hd
    rw [upB]; linarith [ctx.anchor_order,ctx.nonnegative 1 t]
  have dZ' : value v 3 Z' = v 3 z + value v 3 K := value_insert _ _ _ _ zK
  have dFee : v 3 p + v 3 t ≤ value v 3 Z' := by
    have fee' : v 3 z + v 3 p < value v 3 J := fee
    have eq := value_erase v 3 t J ht
    change value v 3 J = v 3 t + value v 3 K at eq
    linarith [dFav t]
  have dU' : ∀ g ∈ U', value v 3 (U'.erase g) ≤ value v 3 Z' := by
    have pure : value v 3 H ≤ value v 3 Z' := by
      rw [value_physical_pair v 3 tp.symm]; exact dFee
    refine literal_insert_pair_heads 3 H y _ hc yH pure ?_
    intro d hd
    rcases Finset.mem_insert.mp hd with e | e
    · rw [e]; linarith [yCheap t ht]
    · rw [Finset.mem_singleton.mp e]; linarith [yCheap t ht,pGreat t ht]
  exact shifted_hall_strong_D_fixed_owners ctx U' P Z' second pc.le
    (atom_le_whole_of_member ctx.nonnegative 1 U' (Finset.mem_insert_self _ _))
    cf (atom_le_whole_of_member ctx.nonnegative 3 Z' (Finset.mem_insert_self _ _))
    (fun d hd => ctx.pure_ceiling d (pl hd))
    (aGuard y H hR hc yH (Or.inl rfl)) (aGuard z K kR kc zK (Or.inr rfl))
    (cGuard y H hR hc yH) (cGuard z K kR kc zK) dU' bZ'

end EFXFourThird
