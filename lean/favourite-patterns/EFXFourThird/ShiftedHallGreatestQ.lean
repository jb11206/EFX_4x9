import EFXFourThird.ShiftedHallVeto

/-! Literal fixed guards for the symmetric active triples and the
greatest original q branch of the pinned shifted-Hall proof. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem shifted_hall_guarded_active_same_width
    {v : Valuation} {x y z q : Good} (ctx : OrientedThreeAnchors v x y z)
    (hq : q ∈ threeTails x y z) (B C : Finset Good)
    (stock : ScalarStock (insert y ((threeTails x y z).erase q)) B C)
    (afB : ∀ g ∈ B, value v 0 (B.erase g) ≤ v 0 x)
    (afC : ∀ g ∈ C, value v 0 (C.erase g) ≤ v 0 x)
    (dfB : ∀ g ∈ B, value v 3 (B.erase g) ≤ v 3 z + v 3 q)
    (dfC : ∀ g ∈ C, value v 3 (C.erase g) ≤ v 3 z + v 3 q)
    (bFloor : v 1 y ≤ value v 1 B) (cFloor : v 2 y ≤ value v 2 C)
    (bc : ∀ g ∈ C, value v 1 (C.erase g) ≤ value v 1 B)
    (cb : ∀ g ∈ B, value v 2 (B.erase g) ≤ value v 2 C) :
    HasCompleteEFX v := by
  let D : Finset Good := {z,q}
  let X : Agent → Finset Good := ![{x},B,C,D]
  have hzq : z ≠ q := (threeTails_avoids hq).2.2.symm
  have dTot : value v 3 D = v 3 z + v 3 q := value_physical_pair v 3 hzq
  have dCard : D.card = 2 := by simp [D,Finset.card_insert_of_notMem,hzq]
  have dAtoms : ∀ g ∈ D, v 1 g ≤ v 1 y := by
    intro g hg
    rcases Finset.mem_insert.mp hg with he | he
    · rw [he]; exact ctx.anchor_order
    · rw [Finset.mem_singleton.mp he]; exact ctx.pure_ceiling q hq
  refine ⟨X,complete_padded_native_cut ctx.xy ctx.xz ctx.yz hq stock,?_⟩
  intro i j g hg
  fin_cases j
  · have he : g = x := by simpa [X] using hg
    subst g
    simpa [X,value] using value_nonnegative v ctx.nonnegative i (X i)
  · change g ∈ B at hg
    fin_cases i
    · simpa [X,value] using afB g hg
    · exact value_erase_le v ctx.nonnegative 1 B g hg
    · exact cb g hg
    · change value v 3 (B.erase g) ≤ value v 3 D
      rw [dTot]; exact dfB g hg
  · change g ∈ C at hg
    fin_cases i
    · simpa [X,value] using afC g hg
    · exact bc g hg
    · exact value_erase_le v ctx.nonnegative 2 C g hg
    · change value v 3 (C.erase g) ≤ value v 3 D
      rw [dTot]; exact dfC g hg
  · change g ∈ D at hg
    fin_cases i
    · simpa [X,value] using small_bundle_head_le_favorite v ctx.nonnegative 0 x (ctx.favorites 0) D dCard.le g hg
    · exact literal_small_packet_head_from_atom_caps ctx.nonnegative 1 D _ dCard.le
        (value_nonnegative v ctx.nonnegative 1 B) (fun t ht => (dAtoms t ht).trans bFloor) g hg
    · exact (small_bundle_head_le_favorite v ctx.nonnegative 2 y (ctx.favorites 2) D dCard.le g hg).trans cFloor
    · exact value_erase_le v ctx.nonnegative 3 D g hg

set_option maxHeartbeats 1200000 in
private theorem shifted_hall_pad_orientation
    {v : Valuation} {x y z p q r s t u : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (hu : u ∈ shiftedHallTails x y z p q)
    (huP : u ∉ shiftedHallPair x y z p q r s)
    (htP : t ∉ shiftedHallPair x y z p q r s)
    (_ht : t ∈ shiftedHallTails x y z p q)
    (crop : (shiftedHallTails x y z p q).erase u = insert t (shiftedHallPair x y z p q r s))
    (order : v 2 u ≤ v 2 t)
    (pD : v 3 p ≤ v 3 q) (uD : v 3 u ≤ v 3 q) : HasCompleteEFX v := by
  let T := shiftedHallTails x y z p q
  let P := shiftedHallPair x y z p q r s
  let E : Finset Good := {p,u}
  let B := insert y E
  let C := T.erase u
  have pL := Finset.mem_of_mem_erase h.p_mem
  have hT : T ⊆ threeTails x y z := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have uL := hT hu
  have huy := (threeTails_avoids uL).2.1
  have hpy := (threeTails_avoids pL).2.1
  have hup : u ≠ p := (Finset.mem_erase.mp hu).1
  have hpT : p ∉ T := Finset.notMem_erase _ _
  have hEc : E.card = 2 := by simp [E,Finset.card_insert_of_notMem,hup.symm]
  have hyE : y ∉ E := by simp [E,hpy.symm,huy.symm]
  have hCpa : C ⊆ threeTails x y z := (Finset.erase_subset _ _).trans hT
  obtain ⟨stock,tc,_⟩ := shifted_hall_physical_bank ctx h
  obtain ⟨pc,pl,noMarket,_,_⟩ := shifted_hall_paid_P_guard ctx h bad
  have hPT : P ⊆ T := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hpP : p ∉ P := fun hp => hpT (hPT hp)
  have newStock : ScalarStock (insert y ((threeTails x y z).erase q)) B C := by
    have hh := stock.transfer hu
    have eq : B = insert u ({y,p} : Finset Good) := by ext g; simp [B,E]; tauto
    rw [eq]; exact hh
  have ay : ∀ a ∈ E, v 0 y + v 0 a ≤ v 0 x := by
    intro a ha
    rcases Finset.mem_insert.mp ha with h | h
    · rw [h]; exact (noMarket 0 (Or.inl rfl) p pL hpP).le
    · rw [Finset.mem_singleton.mp h]; exact (noMarket 0 (Or.inl rfl) u uL huP).le
  have ex : value v 0 E ≤ v 0 x :=
    (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz ctx.no_seed 0
      (Or.inl rfl) E (Finset.insert_subset_iff.mpr ⟨pL,Finset.singleton_subset_iff.mpr uL⟩) hEc).le
  have cValue : value v 2 C = v 2 t + value v 2 P := by
    change value v 2 (T.erase u) = _
    rw [crop,value_insert v 2 t P htP]
  have cp : v 2 y + v 2 p + v 2 t < value v 2 C := by
    linarith [bad.c_expensive]
  have cf : v 2 y ≤ value v 2 C := by linarith [ctx.nonnegative 2 p,ctx.nonnegative 2 t]
  have bf : v 1 y ≤ value v 1 B := atom_le_whole_of_member ctx.nonnegative 1 B (by simp [B])
  have bOld : v 1 y + v 1 p ≤ value v 1 B := by
    rw [← value_physical_pair v 1 hpy.symm]
    apply value_subset_monotone ctx.nonnegative 1
    intro a ha
    simp only [B,E,Finset.mem_insert,Finset.mem_singleton] at ha ⊢
    tauto
  have dfav : Favorite v 3 z := ctx.favorites 3
  have cfav : Favorite v 2 y := ctx.favorites 2
  have dE : value v 3 E ≤ v 3 z + v 3 q := by
    rw [value_physical_pair v 3 hup.symm]
    linarith [dfav p]
  have dY : ∀ a ∈ E, v 3 y + v 3 a ≤ v 3 z + v 3 q := by
    intro a ha
    rcases Finset.mem_insert.mp ha with he | he
    · rw [he]; linarith [dfav y]
    · rw [Finset.mem_singleton.mp he]; linarith [dfav y]
  have cE : value v 2 E ≤ value v 2 C := by
    rw [value_physical_pair v 2 hup.symm]
    linarith [cfav p,ctx.nonnegative 2 p]
  have cY : ∀ a ∈ E, v 2 y + v 2 a ≤ value v 2 C := by
    intro a ha
    rcases Finset.mem_insert.mp ha with he | he
    · rw [he]; linarith [ctx.nonnegative 2 t]
    · rw [Finset.mem_singleton.mp he]; linarith [ctx.nonnegative 2 p]
  refine shifted_hall_guarded_active_same_width ctx h.q_mem B C newStock
    (literal_insert_pair_heads 0 E y _ hEc hyE ex ay) ?_
    (literal_insert_pair_heads 3 E y _ hEc hyE dE dY) ?_ bf cf ?_
    (literal_insert_pair_heads 2 E y _ hEc hyE cE cY)
  · intro a ha
    have cc : C.card = 3 := by
      change (T.erase u).card = 3
      rw [Finset.card_erase_of_mem hu]
      rw [show (shiftedHallTails x y z p q).card = 4 from tc]
    have c2 : (C.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha,cc]
    exact (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz ctx.no_seed
      0 (Or.inl rfl) (C.erase a) ((Finset.erase_subset _ _).trans hCpa) c2).le
  · intro a ha
    exact (value_erase_le v ctx.nonnegative 3 C a ha).trans (h.d_heads u hu)
  · intro a ha
    exact (value_erase_le v ctx.nonnegative 1 C a ha).trans ((h.b_heads u hu).trans bOld)

theorem shifted_hall_greatest_old_q_complete
    {v : Valuation} {x y z p q r s : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (pq : v 3 p ≤ v 3 q) (rq : v 3 r ≤ v 3 q) (sq : v 3 s ≤ v 3 q) :
    HasCompleteEFX v := by
  let T := shiftedHallTails x y z p q
  let P := shiftedHallPair x y z p q r s
  have hr : r ∈ T := bad.r_mem
  have hs : s ∈ T := Finset.mem_of_mem_erase bad.s_mem
  have hsr : s ≠ r := (Finset.mem_erase.mp bad.s_mem).1
  have hrP : r ∉ P := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
  have hsP : s ∉ P := Finset.notMem_erase _ _
  have rCrop : T.erase r = insert s P :=
    (Finset.insert_erase bad.s_mem).symm
  have sCrop : T.erase s = insert r P := by
    have hr' : r ∈ T.erase s := Finset.mem_erase.mpr ⟨hsr.symm,hr⟩
    have comm : (T.erase s).erase r = P := by
      change (T.erase s).erase r = (T.erase r).erase s
      ext g
      simp only [Finset.mem_erase]
      tauto
    exact (Finset.insert_erase hr').symm.trans (congrArg (insert r) comm)
  rcases le_total (v 2 s) (v 2 r) with hn | hn
  · exact shifted_hall_pad_orientation ctx h bad hs hsP hrP hr sCrop hn pq sq
  · exact shifted_hall_pad_orientation ctx h bad hr hrP hsP hs rCrop hn pq rq

end EFXFourThird
