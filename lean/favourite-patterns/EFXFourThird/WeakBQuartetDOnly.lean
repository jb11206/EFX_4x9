import EFXFourThird.WeakBRankRouter

/-! The original weak-B y-quartet's D-only branch. D pays only the
actual K mixed heads, and every pure head is checked from the native
pure-two/three cap. No y-plus-protected-atom guard is inferred. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 2400000 in
theorem weak_B_quartet_C_cheapest_crop
    {v : Valuation} {x y z q : Good} {P K : Finset Good}
    (ctx : OrientedThreeAnchors v x y z) (cut : LowerCapYQuartet v x y z q P K)
    (qL : q ∈ threeTails x y z) (qMax : ∀ g ∈ K, v 3 g ≤ v 3 q)
    (dCap : NativePurePairCap v 3 z (threeTails x y z))
    (aPay : ∀ g ∈ insert y K, value v 0 ((insert y K).erase g) ≤ v 0 x) :
    HasCompleteEFX v ∨ ∃ t ∈ K, (∀ g ∈ K, v 2 t ≤ v 2 g) ∧
      value v 2 (insert y (K.erase t)) < value v 2 P := by
  let L := threeTails x y z
  have pL : P ⊆ L := cut.pPure.trans (Finset.erase_subset _ _)
  have kL : K ⊆ L := cut.kPure.trans (Finset.erase_subset _ _)
  have dis : Disjoint P K := cut.stock.disjoint.mono_right (Finset.subset_insert _ _)
  obtain ⟨t,ht,tMin⟩ := Finset.exists_min_image K (v 2) (Finset.card_pos.mp
    (by rw [cut.kCard]; decide : 0 < K.card))
  let B := insert t P
  let C := insert y (K.erase t)
  by_cases strong : value v 2 C < value v 2 P
  · exact Or.inr ⟨t,ht,tMin,strong⟩
  left
  have nPt := Finset.disjoint_left.mp dis.symm ht
  have nty : t ≠ y := fun h => cut.k_ne_y (h ▸ ht)
  have Bc : B.card = 3 := by
    change (insert t P).card = 3
    rw [Finset.card_insert_of_notMem nPt,cut.pCard]
  have kc : (K.erase t).card = 2 := by rw [Finset.card_erase_of_mem ht,cut.kCard]
  have nyE : y ∉ K.erase t := fun h => cut.k_ne_y (Finset.mem_of_mem_erase h)
  have Cc : C.card = 3 := by
    change (insert y (K.erase t)).card = 3
    rw [Finset.card_insert_of_notMem nyE,kc]
  have Bsub : B ⊆ L := Finset.insert_subset (kL ht) pL
  have Csub : C ⊆ insert y L := Finset.insert_subset_insert _ ((Finset.erase_subset _ _).trans kL)
  have full : C = (insert y K).erase t := by
    exact (Finset.erase_insert_of_ne nty.symm).symm
  have inv : ScalarStock (insert y (L.erase q)) B C := by
    rw [full]
    exact cut.stock.transfer (Finset.mem_insert_of_mem ht)
  have bf : v 1 y ≤ value v 1 B :=
    cut.bFloor.trans (value_subset_monotone ctx.nonnegative 1 (Finset.subset_insert _ _))
  have cf : v 2 y ≤ value v 2 C :=
    atom_le_whole_of_member ctx.nonnegative 2 C (Finset.mem_insert_self _ _)
  have aB : ∀ g ∈ B, value v 0 (B.erase g) ≤ v 0 x := by
    intro g hg
    exact (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz
      ctx.no_seed 0 (Or.inl rfl) _ ((Finset.erase_subset _ _).trans Bsub)
      (by rw [Finset.card_erase_of_mem hg,Bc])).le
  have aC : ∀ g ∈ C, value v 0 (C.erase g) ≤ v 0 x := by
    intro g hg
    exact (value_erase_le v ctx.nonnegative 0 C g hg).trans
      (by rw [full]; exact aPay t (Finset.mem_insert_of_mem ht))
  have dB : ∀ g ∈ B, value v 3 (B.erase g) ≤ v 3 z + v 3 q := by
    intro g hg
    exact (dCap _ ((Finset.erase_subset _ _).trans Bsub)
      (by rw [Finset.card_erase_of_mem hg,Bc])).trans
      (le_add_of_nonneg_right (ctx.nonnegative 3 q))
  have dC : ∀ g ∈ C, value v 3 (C.erase g) ≤ v 3 z + v 3 q := by
    intro g hg
    exact weak_B_D_guard_y_head ctx qL dCap K kL qMax _
      ((Finset.erase_subset _ _).trans (Finset.insert_subset_insert _ (Finset.erase_subset _ _)))
      (by rw [Finset.card_erase_of_mem hg,Cc])
  have bC : ∀ g ∈ C, value v 1 (C.erase g) ≤ value v 1 B := by
    intro g hg
    refine (value_erase_le v ctx.nonnegative 1 C g hg).trans ?_
    rw [full]
    exact (cut.bPay t (Finset.mem_insert_of_mem ht)).trans
      (value_subset_monotone ctx.nonnegative 1 (Finset.subset_insert _ _))
  have tRoom : ∃ r ∈ K.erase t, v 2 t ≤ v 2 r := by
    obtain ⟨r,hr⟩ := Finset.card_pos.mp (by rw [kc]; decide : 0 < (K.erase t).card)
    exact ⟨r,hr,tMin r (Finset.mem_of_mem_erase hr)⟩
  obtain ⟨r,hr,hrv⟩ := tRoom
  have nyr : y ≠ r := fun h => nyE (h.symm ▸ hr)
  have hYr : ({y,r} : Finset Good) ⊆ C := by
    intro a ha
    rcases Finset.mem_insert.mp ha with e | e
    · subst a; exact Finset.mem_insert_self _ _
    · rw [Finset.mem_singleton.mp e]; exact Finset.mem_insert_of_mem hr
  have room : v 2 y + v 2 r ≤ value v 2 C := by
    rw [← value_physical_pair v 2 nyr]
    exact value_subset_monotone ctx.nonnegative 2 hYr
  have cB : ∀ g ∈ B, value v 2 (B.erase g) ≤ value v 2 C :=
    literal_insert_pair_heads 2 P t _ cut.pCard nPt (le_of_not_gt strong)
      (fun a _ => by
        have h : v 2 a ≤ v 2 y := ctx.favorites 2 a
        linarith)
  exact shifted_hall_guarded_active_same_width ctx qL B C inv aB aC dB dC bf cf bC cB


theorem weak_B_quartet_all_C_heads_after_failed_crop
    {v : Valuation} {x y z q : Good} {P K : Finset Good}
    (ctx : OrientedThreeAnchors v x y z) (cut : LowerCapYQuartet v x y z q P K)
    (qL : q ∈ threeTails x y z) (qMax : ∀ g ∈ K, v 3 g ≤ v 3 q)
    (dCap : NativePurePairCap v 3 z (threeTails x y z))
    (aPay : ∀ g ∈ insert y K, value v 0 ((insert y K).erase g) ≤ v 0 x) :
    HasCompleteEFX v ∨
      (v 2 y < value v 2 P ∧
        ∀ g ∈ insert y K, value v 2 ((insert y K).erase g) < value v 2 P) := by
  rcases weak_B_quartet_C_cheapest_crop ctx cut qL qMax dCap aPay with yes | debt
  · exact Or.inl yes
  · right
    obtain ⟨t,ht,hMin,co⟩ := debt
    constructor
    · exact (atom_le_whole_of_member ctx.nonnegative 2 _ (Finset.mem_insert_self _ _)).trans_lt co
    · intro g hg
      exact (lower_cap_y_quartet_C_max_literal_head ctx cut ht hMin hg).trans_lt co


set_option maxHeartbeats 2400000 in
theorem weak_B_quartet_D_scalar_after_refusal
    {v : Valuation} {x y z q : Good} {P K : Finset Good}
    (ctx : OrientedThreeAnchors v x y z) (cut : LowerCapYQuartet v x y z q P K)
    (qL : q ∈ threeTails x y z) (qMax : ∀ g ∈ K, v 3 g ≤ v 3 q)
    (dCap : NativePurePairCap v 3 z (threeTails x y z))
    (pureD : ∀ H : Finset Good, H ⊆ (threeTails x y z).erase q →
      H.card = 3 → value v 3 H ≤ v 3 z + v 3 q)
    (debt : ∃ g ∈ insert y K, v 3 z + v 3 q < value v 3 ((insert y K).erase g)) :
    ∃ t ∈ K,
      let Y := insert y (K.erase t)
      let Z := insert t ({z,q} : Finset Good)
      Complete (![({x} : Finset Good),P,Y,Z] : Agent → Finset Good) ∧
      v 3 z + v 3 q < value v 3 Y ∧
      ScalarIsEFX v 3 Y Z ∧ v 3 z ≤ value v 3 Z := by
  let L := threeTails x y z
  have kL := cut.kPure.trans (Finset.erase_subset q L)
  obtain ⟨t,ht,debt⟩ := debt
  rcases Finset.mem_insert.mp ht with he | ht
  · subst t
    rw [Finset.erase_insert cut.k_ne_y] at debt
    exact (not_lt_of_ge (pureD K cut.kPure cut.kCard) debt).elim
  let Y := insert y (K.erase t)
  let old := ({z,q} : Finset Good)
  let Z := insert t old
  have tnY : t ≠ y := fun h => cut.k_ne_y (h ▸ ht)
  have ee : (insert y K).erase t = Y := Finset.erase_insert_of_ne tnY.symm
  have nq := (Finset.mem_erase.mp (cut.kPure ht)).1
  obtain ⟨_,_,qz⟩ := threeTails_avoids qL
  obtain ⟨_,_,tz⟩ := threeTails_avoids (kL ht)
  have oldc : old.card = 2 := by simp [old,Finset.card_insert_of_notMem,qz.symm]
  have tn : t ∉ old := by simp [old,tz,nq]
  have tv := qMax t ht
  have zt : v 3 t ≤ v 3 z := ctx.favorites 3 t
  have zv : v 3 q ≤ v 3 z := ctx.favorites 3 q
  have oldv : value v 3 old = v 3 z + v 3 q := value_physical_pair v 3 qz.symm
  have nZ : ∀ g ∈ Z, value v 3 (Z.erase g) ≤ v 3 z + v 3 q := by
    refine literal_insert_pair_heads 3 old t _ oldc tn (le_of_eq oldv) ?_
    intro g hg
    rcases Finset.mem_insert.mp hg with h | h
    · subst g; linarith
    · rw [Finset.mem_singleton.mp h]; linarith
  have noYE : y ∉ K.erase t := fun h => cut.k_ne_y (Finset.mem_of_mem_erase h)
  have yc : Y.card = 3 := by
    change (insert y (K.erase t)).card = 3
    rw [Finset.card_insert_of_notMem noYE,Finset.card_erase_of_mem ht,cut.kCard]
  have ySub : Y ⊆ insert y L :=
    Finset.insert_subset_insert _ ((Finset.erase_subset _ _).trans kL)
  have bg : v 3 z + v 3 q ≤ value v 3 Z := by
    rw [← oldv]
    exact value_subset_monotone ctx.nonnegative 3 (Finset.subset_insert _ _)
  have hScalar : ScalarIsEFX v 3 Y Z := by
    constructor
    · intro g hg
      apply le_trans _ bg
      exact weak_B_D_guard_y_head ctx qL dCap K kL qMax _
        ((Finset.erase_subset _ _).trans (Finset.insert_subset_insert _ (Finset.erase_subset _ _)))
        (by rw [Finset.card_erase_of_mem hg,yc])
    · intro g hg
      exact (nZ g hg).trans (by rw [ee] at debt; exact debt.le)
  have bank0 := complete_padded_native_cut ctx.xy ctx.xz ctx.yz qL cut.stock
  have oy : y ∉ old := by
    have qny := (threeTails_avoids qL).2.1
    simp [old,ctx.yz,qny.symm]
  have dif : Disjoint old (insert y K) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    rcases Finset.mem_insert.mp hb with eq | h
    · exact oy (eq ▸ ha)
    · rcases Finset.mem_insert.mp ha with eq | eq
      · subst a
        exact (threeTails_avoids (kL h)).2.2 rfl
      · have eq' := Finset.mem_singleton.mp eq
        subst a
        exact (Finset.mem_erase.mp (cut.kPure h)).1 rfl
  let S := old ∪ (insert y K)
  have s0 : ScalarStock S old (insert y K) := ⟨dif,rfl⟩
  have s1 := s0.transfer (Finset.mem_insert_of_mem ht)
  rw [ee] at s1
  have done : Complete (![({x} : Finset Good),P,Y,Z] : Agent → Finset Good) :=
    complete_recut_last_two bank0 s0.symm s1.symm
  refine ⟨t,ht,done,?_,hScalar,?_⟩
  · rwa [ee] at debt
  · exact (le_add_of_nonneg_right (ctx.nonnegative 3 q)).trans bg


set_option maxHeartbeats 3600000 in
theorem weak_B_quartet_only_D_refuses
    {v : Valuation} {x y z q : Good} {P K : Finset Good}
    (ctx : OrientedThreeAnchors v x y z) (cut : LowerCapYQuartet v x y z q P K)
    (qL : q ∈ threeTails x y z) (qMax : ∀ g ∈ K, v 3 g ≤ v 3 q)
    (dCap : NativePurePairCap v 3 z (threeTails x y z))
    (pureD : ∀ H : Finset Good, H ⊆ (threeTails x y z).erase q →
      H.card = 3 → value v 3 H ≤ v 3 z + v 3 q)
    (aOld : ∀ g ∈ insert y K, value v 0 ((insert y K).erase g) ≤ v 0 x)
    (dDebt : ∃ g ∈ insert y K, v 3 z + v 3 q < value v 3 ((insert y K).erase g)) :
    HasCompleteEFX v := by
  rcases weak_B_quartet_all_C_heads_after_failed_crop ctx cut qL qMax dCap aOld with
    yes | ⟨cFloor,cOld⟩
  · exact yes
  obtain ⟨t,ht,bank,dPay,ds,dfz⟩ :=
    weak_B_quartet_D_scalar_after_refusal ctx cut qL qMax dCap pureD dDebt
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
