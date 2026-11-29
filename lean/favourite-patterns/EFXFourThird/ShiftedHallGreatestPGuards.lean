import EFXFourThird.ShiftedHallGreatestPStock

/-! The fixed literal A and D guards on the two active triples of
the greatest-original-p shifted Hall branch. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 1800000 in
theorem shifted_hall_greatest_p_triple_guards
    {v : Valuation} {x y z p q r s t : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (ht : t ∈ shiftedHallJ q r s)
    (pGreat : ∀ d ∈ shiftedHallJ q r s, v 3 d ≤ v 3 p) :
    let F := insert t (shiftedHallPair x y z p q r s)
    let G := insert y ((shiftedHallJ q r s).erase t)
    ScalarStock (insert y ((threeTails x y z).erase p)) F G ∧
    (∀ d ∈ F, value v 0 (F.erase d) ≤ v 0 x) ∧
    (∀ d ∈ G, value v 0 (G.erase d) ≤ v 0 x) ∧
    (∀ d ∈ F, value v 3 (F.erase d) ≤ v 3 z + v 3 p) ∧
    (∀ d ∈ G, value v 3 (G.erase d) ≤ v 3 z + v 3 p) := by
  dsimp
  let L := threeTails x y z
  let J := shiftedHallJ q r s
  let P := shiftedHallPair x y z p q r s
  let K := J.erase t
  let F := insert t P
  let G := insert y K
  obtain ⟨s0,jc,jsub⟩ := shifted_hall_greatest_p_stock ctx h bad
  obtain ⟨pc,pl,noMarket,_,_⟩ := shifted_hall_paid_P_guard ctx h bad
  have jL : J ⊆ L := jsub.trans (Finset.erase_subset _ _)
  have tL := jL ht
  have ty := (threeTails_avoids tL).2.1
  have tP : t ∉ P := fun hp => Finset.disjoint_left.mp s0.disjoint hp (Finset.mem_insert_of_mem ht)
  have kc : K.card = 2 := by
    change ((shiftedHallJ q r s).erase t).card = 2
    rw [Finset.card_erase_of_mem ht,jc]
  have kL : K ⊆ L := (Finset.erase_subset _ _).trans jL
  have hyK : y ∉ K := fun hk => (threeTails_avoids (kL hk)).2.1 rfl
  have fL : F ⊆ L := Finset.insert_subset_iff.mpr ⟨tL,pl⟩
  have fc : F.card = 3 := by rw [Finset.card_insert_of_notMem tP,pc]
  have st : ScalarStock (insert y (L.erase p)) F G := by
    have tIn : t ∈ insert y J := Finset.mem_insert_of_mem ht
    have shift := s0.transfer tIn
    rw [Finset.erase_insert_of_ne ty.symm] at shift
    exact shift
  have aK : value v 0 K ≤ v 0 x :=
    (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz ctx.no_seed
      0 (Or.inl rfl) K kL kc).le
  have ay : ∀ d ∈ K, v 0 y + v 0 d ≤ v 0 x := by
    intro d hd
    have notP : d ∉ P := fun hh =>
      Finset.disjoint_left.mp s0.disjoint hh (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hd))
    exact (noMarket 0 (Or.inl rfl) d (kL hd) notP).le
  have dFav : Favorite v 3 z := ctx.favorites 3
  have dp : value v 3 P ≤ v 3 z + v 3 p := by
    have sub : P ⊆ (shiftedHallTails x y z p q).erase r := Finset.erase_subset _ _
    have old := h.d_heads r bad.r_mem
    have base := value_subset_monotone ctx.nonnegative 3 sub
    change value v 3 ((shiftedHallTails x y z p q).erase r) ≤ _ at old
    have hpq := pGreat q (by simp [shiftedHallJ])
    linarith
  have dy : ∀ d ∈ K, v 3 y + v 3 d ≤ v 3 z + v 3 p := by
    intro d hd
    linarith [dFav y,pGreat d (Finset.mem_of_mem_erase hd)]
  have dk : value v 3 K ≤ v 3 z + v 3 p := by
    obtain ⟨j,hj⟩ := Finset.card_pos.mp (by rw [kc]; decide : 0 < K.card)
    have k' : (K.erase j).card = 1 := by rw [Finset.card_erase_of_mem hj,kc]
    obtain ⟨u,hu⟩ := Finset.card_eq_one.mp k'
    have eq := value_erase v 3 j K hj
    rw [hu] at eq
    change value v 3 K = v 3 j + value v 3 ({u} : Finset Good) at eq
    rw [show value v 3 ({u} : Finset Good) = v 3 u by simp [value]] at eq
    linarith [dFav u,pGreat j (Finset.mem_of_mem_erase hj)]
  refine ⟨st,?_,literal_insert_pair_heads 0 K y _ kc hyK aK ay,
    literal_insert_pair_heads 3 P t _ pc tP dp (fun d hd => by linarith [dFav d,pGreat t ht]),
    literal_insert_pair_heads 3 K y _ kc hyK dk dy⟩
  intro d hd
  exact (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz ctx.no_seed
    0 (Or.inl rfl) (F.erase d) ((Finset.erase_subset _ _).trans fL)
    (by rw [Finset.card_erase_of_mem hd,fc])).le

end EFXFourThird
