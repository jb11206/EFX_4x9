import EFXFourThird.LowerCapYQuartetDASpend

/-! Completion of the only-D-refuses wing of the original lower-cap scalar
y-quartet, including the physical A spend and C's charged old D pair. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 3600000 in
theorem lower_cap_y_quartet_only_D_refuses
    {v : Valuation} {x y z q : Good} {P K : Finset Good}
    (ctx : OrientedThreeAnchors v x y z) (cut : LowerCapYQuartet v x y z q P K)
    (qL : q ∈ threeTails x y z) (qMax : ∀ g ∈ threeTails x y z, v 3 g ≤ v 3 q)
    (dCap : NativePurePairCap v 3 z (threeTails x y z))
    (pureD : ∀ H : Finset Good, H ⊆ (threeTails x y z).erase q →
      H.card = 3 → value v 3 H ≤ v 3 z + v 3 q)
    (aOld : ∀ g ∈ insert y K, value v 0 ((insert y K).erase g) ≤ v 0 x)
    (dDebt : ∃ g ∈ insert y K, v 3 z + v 3 q < value v 3 ((insert y K).erase g)) :
    HasCompleteEFX v := by
  rcases lower_cap_y_quartet_all_C_heads_after_failed_crop ctx cut qL qMax dCap aOld with
    yes | ⟨cFloor,cOld⟩
  · exact yes
  obtain ⟨t,ht,bank,dPay,ds,dfz⟩ :=
    lower_cap_y_quartet_D_scalar_after_refusal ctx cut qL qMax dCap pureD dDebt
  let L := threeTails x y z
  let Y := insert y (K.erase t)
  let old := ({z,q} : Finset Good)
  let Z := insert t old
  have tL := Finset.mem_of_mem_erase (cut.kPure ht)
  have pL : P ⊆ L := cut.pPure.trans (Finset.erase_subset _ _)
  obtain ⟨_,ty,tz⟩ := threeTails_avoids tL
  obtain ⟨_,_,qz⟩ := threeTails_avoids qL
  have ntq := (Finset.mem_erase.mp (cut.kPure ht)).1
  have yEq : Y = (insert y K).erase t := (Finset.erase_insert_of_ne ty.symm).symm
  have tOld : t ∈ insert y K := Finset.mem_insert_of_mem ht
  have dfy : v 3 z ≤ value v 3 Y :=
    (le_add_of_nonneg_right (ctx.nonnegative 3 q)).trans dPay.le
  have oldc : old.card = 2 := by simp [old,Finset.card_insert_of_notMem,qz.symm]
  have tn : t ∉ old := by simp [old,tz,ntq]
  have cMixed : v 2 y + v 2 t < value v 2 P := by
    obtain ⟨r,hr⟩ := Finset.card_pos.mp (show 0 < (K.erase t).card by
      rw [Finset.card_erase_of_mem ht,cut.kCard]; decide)
    have tnr := (Finset.mem_erase.mp hr).1.symm
    have rK := Finset.mem_of_mem_erase hr
    have rny : r ≠ y := fun he => cut.k_ne_y (he ▸ rK)
    have hs : ({y,t} : Finset Good) ⊆ (insert y K).erase r := by
      intro a ha
      rcases Finset.mem_insert.mp ha with he | he
      · subst a; exact Finset.mem_erase.mpr ⟨rny.symm,Finset.mem_insert_self _ _⟩
      · rw [Finset.mem_singleton.mp he]
        exact Finset.mem_erase.mpr ⟨tnr,tOld⟩
    rw [← value_physical_pair v 2 ty.symm]
    exact (value_subset_monotone ctx.nonnegative 2 hs).trans_lt
      (cOld r (Finset.mem_insert_of_mem rK))
  by_cases cAccept : value v 2 old ≤ value v 2 P
  · have cZY : ∀ g ∈ Z, value v 2 (Z.erase g) ≤ value v 2 P := by
      refine literal_insert_pair_heads 2 old t _ oldc tn cAccept ?_
      intro g hg
      have hgY : v 2 g ≤ v 2 y := ctx.favorites 2 g
      linarith
    by_cases aQ : v 0 x < v 0 z + v 0 q
    · exact lower_cap_y_quartet_D_actual_A_spend ctx cut qL ht
        (Or.inl ⟨rfl,rfl⟩) bank aQ aOld (fun g hg => (cOld g hg).le) cFloor.le dfy
    by_cases aT : v 0 x < v 0 z + v 0 t
    · exact lower_cap_y_quartet_D_actual_A_spend ctx cut qL ht
        (Or.inr ⟨rfl,rfl⟩) bank aT aOld (fun g hg => (cOld g hg).le) cFloor.le dfy
    have aZ : ∀ g ∈ Z, value v 0 (Z.erase g) ≤ v 0 x := by
      have aqv := value_physical_pair v 0 qz.symm
      refine literal_insert_pair_heads 0 old t _ oldc tn (by simpa [old,aqv] using le_of_not_gt aQ) ?_
      intro g hg
      rcases Finset.mem_insert.mp hg with he | he
      · subst g
        linarith [le_of_not_gt aT]
      · rw [Finset.mem_singleton.mp he]
        have sub : ({t,q} : Finset Good) ⊆ L :=
          Finset.insert_subset tL (Finset.singleton_subset_iff.mpr qL)
        have hc : ({t,q} : Finset Good).card = 2 := by simp [Finset.card_insert_of_notMem,ntq]
        have hA := three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz
          ctx.no_seed 0 (Or.inl rfl) _ sub hc
        rw [value_physical_pair v 0 ntq] at hA
        exact hA.le
    exact shifted_hall_strong_D_fixed_choice ctx Y P Z bank cut.pCard.le cFloor.le
      (fun g hg => ctx.pure_ceiling g (pL hg))
      (fun g hg => (value_erase_le v ctx.nonnegative 0 Y g hg).trans (by rw [yEq]; exact aOld t tOld))
      aZ
      (fun g hg => (value_erase_le v ctx.nonnegative 2 Y g hg).trans (by rw [yEq]; exact (cOld t tOld).le))
      cZY ds.1 ds.2 dfy dfz
      (Or.inl (atom_le_whole_of_member ctx.nonnegative 1 Y (Finset.mem_insert_self _ _)))
  have cHigh : value v 2 P < value v 2 old := lt_of_not_ge cAccept
  have cNative := cFloor.le.trans cHigh.le
  have dLong : v 3 z ≤ value v 3 (insert y K) :=
    dfy.trans (by rw [yEq]; exact value_erase_le v ctx.nonnegative 3 _ t tOld)
  have base := complete_padded_native_cut ctx.xy ctx.xz ctx.yz qL cut.stock
  have turned : Complete (![({x} : Finset Good),P,old,insert y K] : Agent → Finset Good) := by
    refine shifted_hall_strong_D_permute base (Equiv.swap (2 : Agent) 3) ?_
    intro i
    fin_cases i <;> rfl
  refine shifted_hall_strong_D_fixed_owners ctx P old (insert y K) turned oldc.le
    cut.bFloor cNative dLong ?_
    (small_bundle_head_le_favorite v ctx.nonnegative 0 x (ctx.favorites 0) P cut.pCard.le)
    aOld
    (fun g hg => (small_bundle_head_le_favorite v ctx.nonnegative 2 y (ctx.favorites 2) P cut.pCard.le g hg).trans cNative)
    (fun g hg => (cOld g hg).le.trans cHigh.le)
    (fun g hg => (small_bundle_head_le_favorite v ctx.nonnegative 3 z (ctx.favorites 3) P cut.pCard.le g hg).trans dLong)
    cut.bPay
  intro g hg
  rcases Finset.mem_insert.mp hg with h | h
  · subst g; exact ctx.anchor_order
  · rw [Finset.mem_singleton.mp h]; exact ctx.pure_ceiling q qL

end EFXFourThird
