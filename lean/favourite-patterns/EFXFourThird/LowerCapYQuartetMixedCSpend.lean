import EFXFourThird.LowerCapYQuartetMixedPrice

/-! The original expensive C crop of the second mixed-A quartet:
C is the scalar cutter, B selects an actual whole, and both candidate
y-pads are excluded from A's paid-pad market by the spent C pure pair. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem lower_cap_scalar_C_guarded
    {v : Valuation} {x y z q : Good} (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z) (U V : Finset Good)
    (stock : ScalarStock (insert y ((threeTails x y z).erase q)) U V)
    (scalar : ScalarIsEFX v 2 U V)
    (cU : v 2 y ≤ value v 2 U) (cV : v 2 y ≤ value v 2 V)
    (aU : ∀ t ∈ U, value v 0 (U.erase t) ≤ v 0 x)
    (aV : ∀ t ∈ V, value v 0 (V.erase t) ≤ v 0 x)
    (dU : ∀ t ∈ U, value v 3 (U.erase t) ≤ v 3 z + v 3 q)
    (dV : ∀ t ∈ V, value v 3 (V.erase t) ≤ v 3 z + v 3 q) :
    HasCompleteEFX v := by
  have yBoth : y ∈ U ∪ V := by rw [stock.union_eq]; exact Finset.mem_insert_self _ _
  have bEither : v 1 y ≤ value v 1 U ∨ v 1 y ≤ value v 1 V := by
    rcases Finset.mem_union.mp yBoth with he | he
    · exact Or.inl (atom_le_whole_of_member ctx.nonnegative 1 U he)
    · exact Or.inr (atom_le_whole_of_member ctx.nonnegative 1 V he)
  rcases le_total (value v 1 U) (value v 1 V) with he | he
  · refine shifted_hall_guarded_active_same_width ctx qL V U stock.symm aV aU dV dU ?_ cU
      (fun t ht => (value_erase_le v ctx.nonnegative 1 U t ht).trans he) scalar.2
    rcases bEither with fee | fee
    · exact fee.trans he
    · exact fee
  · refine shifted_hall_guarded_active_same_width ctx qL U V stock aU aV dU dV ?_ cV
      (fun t ht => (value_erase_le v ctx.nonnegative 1 V t ht).trans he) scalar.1
    rcases bEither with fee | fee
    · exact fee
    · exact fee.trans he

set_option maxHeartbeats 3100000 in
theorem lower_cap_y_quartet_mixed_A_paid_C_head
    {v : Valuation} {x y z q d l : Good} {P K : Finset Good}
    (ctx : OrientedThreeAnchors v x y z) (cut : LowerCapYQuartet v x y z q P K)
    (qL : q ∈ threeTails x y z) (qMax : ∀ g ∈ threeTails x y z, v 3 g ≤ v 3 q)
    (dCap : NativePurePairCap v 3 z (threeTails x y z))
    (hd : d ∈ K) (dMax : ∀ g ∈ K, v 2 g ≤ v 2 d)
    (high : value v 2 P < v 2 y + v 2 d)
    (hl : l ∈ ((threeTails x y z).erase q).erase d)
    (lMin : ∀ g ∈ ((threeTails x y z).erase q).erase d, v 2 l ≤ v 2 g)
    (cExp : v 2 y + v 2 d < value v 2 (((threeTails x y z).erase q).erase d |>.erase l)) :
    HasCompleteEFX v := by
  let L := threeTails x y z
  let M := L.erase q
  let W := M.erase d
  let V := W.erase l
  let O := ({d,l} : Finset Good)
  let S := insert y O
  have dM := cut.kPure hd
  have dl := Finset.mem_of_mem_erase dM
  have lL := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl)
  have lnd := (Finset.mem_erase.mp hl).1
  have Wc : W.card = 4 := by
    change ((threeTails x y z).erase q |>.erase d).card = 4
    rw [Finset.card_erase_of_mem dM,Finset.card_erase_of_mem qL,
      threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  have Vc : V.card = 3 := by change (W.erase l).card = 3; rw [Finset.card_erase_of_mem hl,Wc]
  have Oc : O.card = 2 := by simp [O,Finset.card_insert_of_notMem,lnd.symm]
  have nY : y ∉ O := by simp [O,(threeTails_avoids dl).2.1.symm,(threeTails_avoids lL).2.1.symm]
  have Sc : S.card = 3 := by change (insert y O).card = 3; rw [Finset.card_insert_of_notMem nY,Oc]
  have Wsub : W ⊆ M := Finset.erase_subset _ _
  have VM : V ⊆ M := (Finset.erase_subset _ _).trans Wsub
  have VL : V ⊆ L := VM.trans (Finset.erase_subset _ _)
  have OL : O ⊆ L := Finset.insert_subset dl (Finset.singleton_subset_iff.mpr lL)
  have py : y ∉ M := fun h => (threeTails_avoids (Finset.mem_of_mem_erase h)).2.1 rfl
  have stock0 : ScalarStock (insert y M) ({y} : Finset Good) M :=
    ⟨Finset.disjoint_singleton_left.mpr py,by simp⟩
  have stock1 := (stock0.transfer dM).transfer hl
  have bEq : (insert l (insert d ({y} : Finset Good))) = S := by
    ext a
    simp [S,O,or_comm,or_left_comm,or_assoc]
  rw [bEq] at stock1
  have aPure : NativePurePairCap v 0 x L := fun H hs hc =>
    (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz ctx.no_seed
      0 (Or.inl rfl) H hs hc).le
  have pv : ¬ V ⊆ P := by
    intro h
    have hcard := Finset.card_le_card h
    rw [Vc,cut.pCard] at hcard
    omega
  obtain ⟨r,hr,rP⟩ := Finset.not_subset.mp pv
  have r0 := VM hr
  have rBank : r ∈ P ∪ insert y K := by
    rw [cut.stock.union_eq]
    exact Finset.mem_insert_of_mem r0
  have rK := (Finset.mem_insert.mp ((Finset.mem_union.mp rBank).resolve_left rP)).resolve_left
    (threeTails_avoids (VL hr)).2.1
  let Q := V.erase r
  have Qc : Q.card = 2 := by change (V.erase r).card = 2; rw [Finset.card_erase_of_mem hr,Vc]
  have QL : Q ⊆ L := (Finset.erase_subset _ _).trans VL
  have cExp' : v 2 y + v 2 d < value v 2 V := cExp
  have cPaid : v 2 y ≤ value v 2 Q := by
    have hv := value_erase v 2 r V hr
    change value v 2 V = v 2 r + value v 2 Q at hv
    linarith [dMax r rK]
  have tariff (a : Good) (ha : a ∈ O) : v 0 y + v 0 a ≤ v 0 x := by
    by_contra! aPay
    have request := three_anchors_paid_pair_contains_paid_pad ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz
      ctx.no_seed (i := 0) (j := 2) (Or.inl rfl) (Or.inl rfl) (OL ha) aPay.le Q QL Qc cPaid
    have inV := Finset.mem_of_mem_erase request
    rcases Finset.mem_insert.mp ha with he | he
    · subst a
      exact (Finset.notMem_erase _ _ (Finset.mem_of_mem_erase inV))
    · have heq := Finset.mem_singleton.mp he
      subst a
      exact (Finset.notMem_erase _ _ inV)
  have fee := lower_cap_y_quartet_C_omitted_is_below_greatest cut hd dMax lMin
  have cPad : v 2 y + v 2 d ≤ value v 2 S := by
    rw [← value_physical_pair v 2 (threeTails_avoids dl).2.1.symm]
    apply value_subset_monotone ctx.nonnegative 2
    intro a ha
    rcases Finset.mem_insert.mp ha with he | he
    · subst a; exact Finset.mem_insert_self _ _
    · rw [Finset.mem_singleton.mp he]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have aV : ∀ g ∈ V, value v 0 (V.erase g) ≤ v 0 x := by
    intro g hg
    exact aPure _ ((Finset.erase_subset _ _).trans VL) (by rw [Finset.card_erase_of_mem hg,Vc])
  have aS := literal_insert_pair_heads 0 O y _ Oc nY (aPure O OL Oc) tariff
  have cS : ∀ g ∈ S, value v 2 (S.erase g) ≤ value v 2 V := by
    have oV : value v 2 O ≤ value v 2 V := by
      rw [show O = ({d,l} : Finset Good) from rfl,value_physical_pair v 2 lnd.symm]
      have hy : v 2 l ≤ v 2 y := ctx.favorites 2 l
      linarith
    refine literal_insert_pair_heads 2 O y _ Oc nY oV ?_
    intro a ha
    rcases Finset.mem_insert.mp ha with he | he
    · subst a; exact cExp'.le
    · rw [Finset.mem_singleton.mp he]
      linarith
  have cV : ∀ g ∈ V, value v 2 (V.erase g) ≤ value v 2 S := by
    intro g hg
    have he := lower_cap_y_quartet_C_greatest_pad_pair_guard ctx cut dMax high _
      ((Finset.erase_subset _ _).trans (Finset.erase_subset l W)) (by rw [Finset.card_erase_of_mem hg,Vc])
    exact he.trans cPad
  have dV : ∀ g ∈ V, value v 3 (V.erase g) ≤ v 3 z + v 3 q := by
    intro g hg
    exact (dCap _ ((Finset.erase_subset _ _).trans VL) (by rw [Finset.card_erase_of_mem hg,Vc])).trans
      (le_add_of_nonneg_right (ctx.nonnegative 3 q))
  have dS : ∀ g ∈ S, value v 3 (S.erase g) ≤ v 3 z + v 3 q := by
    intro g hg
    exact lower_cap_D_guard_small_active_head ctx qL qMax dCap _
      ((Finset.erase_subset _ _).trans (Finset.insert_subset_insert _ OL)) (by rw [Finset.card_erase_of_mem hg,Sc])
  have cv : v 2 y ≤ value v 2 V :=
    (le_add_of_nonneg_right (ctx.nonnegative 2 d)).trans cExp'.le
  have cs : v 2 y ≤ value v 2 S :=
    (le_add_of_nonneg_right (ctx.nonnegative 2 d)).trans cPad
  exact lower_cap_scalar_C_guarded ctx qL S V stock1 ⟨cS,cV⟩ cs cv aS aV dS dV

end EFXFourThird
