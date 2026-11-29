import EFXFourThird.ShiftedHallRemainderQuartetBudgets

/-! In the last remainder-pad port, the two active roles are the
original common scalar P+p | y+q+a. We use B on the pure side. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 2400000 in
theorem shifted_hall_remainder_last_scalar
    {v : Valuation} {x y z p q r s a b : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (geo : ShiftedHallRemainderGeometry x y z p q r s a b)
    (pb : v 3 p ≤ v 3 b) (qb : v 3 q ≤ v 3 b) (ab : v 3 a ≤ v 3 b)
    (cAlert : value v 2 (shiftedHallPair x y z p q r s) - v 2 y + v 2 a < v 2 q)
    (qbgt : v 1 p + v 1 a < v 1 q)
    (bFee : v 1 y + v 1 q < value v 1 (insert p (shiftedHallPair x y z p q r s))) :
    HasCompleteEFX v := by
  let L := threeTails x y z
  let T := shiftedHallTails x y z p q
  let P := shiftedHallPair x y z p q r s
  let W := insert p (insert a P)
  let K : Finset Good := {q,a}
  let F := insert p P
  let G := insert y K
  have tl : T ⊆ L := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have aL := tl geo.a_mem
  have bL := tl geo.b_mem
  have pL := Finset.mem_of_mem_erase h.p_mem
  have hya := (threeTails_avoids aL).2.1.symm
  have hyq := (threeTails_avoids h.q_mem).2.1.symm
  have hqa := ((Finset.mem_erase.mp (Finset.mem_of_mem_erase geo.a_mem)).1).symm
  have hpa := ((Finset.mem_erase.mp geo.a_mem).1).symm
  have hpt : P ⊆ T := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have hqP : q ∉ P := fun hm => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hpt hm))).1 rfl
  have hpP : p ∉ P := fun hm => (Finset.mem_erase.mp (hpt hm)).1 rfl
  obtain ⟨pc,pl,mark,_,_⟩ := shifted_hall_paid_P_guard ctx h bad
  have kCard : K.card = 2 := by simp [K,Finset.card_insert_of_notMem,hqa]
  have hyK : y ∉ K := by simp [K,hyq,hya]
  have stock0 := shifted_hall_remainder_quartet_stock ctx h geo
  have ss : ScalarStock (insert y (L.erase b)) F G := by
    have moved := stock0.transfer (show a ∈ W by simp [W])
    have eqF : W.erase a = F := by
      rw [show W = insert p (insert a P) by rfl,Finset.erase_insert_of_ne hpa,Finset.erase_insert geo.a_not_P]
    have eqG : insert a ({y,q} : Finset Good) = G := by
      ext t
      simp only [G,K,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro (hh | hh | hh)
        · exact Or.inr (Or.inr hh)
        · exact Or.inl hh
        · exact Or.inr (Or.inl hh)
      · rintro (hh | hh | hh)
        · exact Or.inr (Or.inl hh)
        · exact Or.inr (Or.inr hh)
        · exact Or.inl hh
    have moved' : ScalarStock (insert y (L.erase b)) (insert a ({y,q} : Finset Good)) (W.erase a) := moved
    rw [eqF,eqG] at moved'
    exact moved'.symm
  have afpure (E : Finset Good) (he : E ⊆ L) (hc : E.card = 2) : value v 0 E ≤ v 0 x :=
    (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz ctx.no_seed 0 (Or.inl rfl) E he hc).le
  have Fpure : F ⊆ L := Finset.insert_subset_iff.mpr ⟨pL,pl⟩
  have Fc : F.card = 3 := by rw [Finset.card_insert_of_notMem hpP,pc]
  have dP : value v 3 P ≤ v 3 z + v 3 b := by
    have hsub : P ⊆ T.erase r := Finset.erase_subset _ _
    exact (value_subset_monotone ctx.nonnegative 3 hsub).trans
      ((h.d_heads r bad.r_mem).trans (by linarith))
  have dFav : Favorite v 3 z := ctx.favorites 3
  have cyFav : Favorite v 2 y := ctx.favorites 2
  have dk : value v 3 K ≤ v 3 z + v 3 b := by
    rw [value_physical_pair v 3 hqa]
    linarith [dFav a]
  have dy : ∀ t ∈ K, v 3 y + v 3 t ≤ v 3 z + v 3 b := by
    intro t ht
    rcases Finset.mem_insert.mp ht with he | he
    · rw [he]; linarith [dFav y]
    · rw [Finset.mem_singleton.mp he]; linarith [dFav y]
  have ay : ∀ t ∈ K, v 0 y + v 0 t ≤ v 0 x := by
    intro t ht
    rcases Finset.mem_insert.mp ht with he | he
    · rw [he]; exact (mark 0 (Or.inl rfl) q h.q_mem hqP).le
    · rw [Finset.mem_singleton.mp he]; exact (mark 0 (Or.inl rfl) a aL geo.a_not_P).le
  have ak : value v 0 K ≤ v 0 x :=
    afpure K (Finset.insert_subset_iff.mpr ⟨h.q_mem,Finset.singleton_subset_iff.mpr aL⟩) kCard
  have cq : v 2 y + v 2 q ≤ value v 2 G := by
    rw [← value_physical_pair v 2 hyq]
    apply value_subset_monotone ctx.nonnegative 2
    intro d hd
    rcases Finset.mem_insert.mp hd with he | he
    · rw [he]
      exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp he)))
  have bFloor : v 1 y ≤ value v 1 F := by linarith [ctx.nonnegative 1 q]
  have cFloor : v 2 y ≤ value v 2 G := by linarith [ctx.nonnegative 2 q]
  have fB : v 1 y + v 1 q < value v 1 F := bFee
  have bK : value v 1 K ≤ value v 1 F := by
    rw [value_physical_pair v 1 hqa]
    linarith [ctx.pure_ceiling a aL]
  have bY : ∀ t ∈ K, v 1 y + v 1 t ≤ value v 1 F := by
    intro t ht
    rcases Finset.mem_insert.mp ht with he | he
    · rw [he]; exact fB.le
    · rw [Finset.mem_singleton.mp he]; linarith [ctx.nonnegative 1 p]
  have cAlert' : value v 2 P - v 2 y + v 2 a < v 2 q := cAlert
  have cNative : v 2 y + v 2 p < value v 2 P := bad.c_expensive
  have cRaw : value v 2 P ≤ value v 2 G := by linarith [ctx.nonnegative 2 a]
  refine shifted_hall_guarded_active_same_width ctx bL F G ss
    ?_ (literal_insert_pair_heads 0 K y _ kCard hyK ak ay)
    (literal_insert_pair_heads 3 P p _ pc hpP dP (fun t ht => by linarith [dFav t]))
    (literal_insert_pair_heads 3 K y _ kCard hyK dk dy) bFloor cFloor
    (literal_insert_pair_heads 1 K y _ kCard hyK bK bY)
    (literal_insert_pair_heads 2 P p _ pc hpP cRaw (fun t ht => by linarith [cyFav t,ctx.nonnegative 2 a]))
  intro t ht
  exact afpure (F.erase t) ((Finset.erase_subset _ _).trans Fpure)
    (by rw [Finset.card_erase_of_mem ht,Fc])

end EFXFourThird
