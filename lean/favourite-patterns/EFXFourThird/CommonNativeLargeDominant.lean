import EFXFourThird.CommonNativeLargeMixed

/-! The no-balanced-split common dominant tail h in the large-C envelope. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

private theorem complete_swap_CD (A B C D : Finset Good)
    (h : Complete (![A,B,C,D] : Agent → Finset Good)) :
    Complete (![A,B,D,C] : Agent → Finset Good) := by
  have he : (fun i => (![A,B,C,D] : Agent → Finset Good) (Equiv.swap (2 : Agent) 3 i)) =
      (![A,B,D,C] : Agent → Finset Good) := by
    funext i
    fin_cases i
    · change (![A,B,C,D] : Agent → Finset Good) (Equiv.swap (2 : Agent) 3 0) = A
      rw [show Equiv.swap (2 : Agent) 3 0 = 0 by decide]; rfl
    · change (![A,B,C,D] : Agent → Finset Good) (Equiv.swap (2 : Agent) 3 1) = B
      rw [show Equiv.swap (2 : Agent) 3 1 = 1 by decide]; rfl
    · change (![A,B,C,D] : Agent → Finset Good) (Equiv.swap (2 : Agent) 3 2) = D
      rw [show Equiv.swap (2 : Agent) 3 2 = 3 by decide]; rfl
    · change (![A,B,C,D] : Agent → Finset Good) (Equiv.swap (2 : Agent) 3 3) = C
      rw [show Equiv.swap (2 : Agent) 3 3 = 2 by decide]; rfl
  rw [← he]
  exact Complete.permute_agents h _

private theorem complete_rotate_AB_C (A B C D : Finset Good)
    (h : Complete (![A,B,C,D] : Agent → Finset Good)) :
    Complete (![C,A,B,D] : Agent → Finset Good) := by
  let e : Equiv.Perm Agent := (Equiv.swap (0 : Agent) 2).trans (Equiv.swap (0 : Agent) 1)
  have he : (fun i => (![A,B,C,D] : Agent → Finset Good) (e i)) =
      (![C,A,B,D] : Agent → Finset Good) := by
    funext i
    fin_cases i
    · change (![A,B,C,D] : Agent → Finset Good) (e 0) = C
      rw [show e 0 = 2 by decide]; rfl
    · change (![A,B,C,D] : Agent → Finset Good) (e 1) = A
      rw [show e 1 = 0 by decide]; rfl
    · change (![A,B,C,D] : Agent → Finset Good) (e 2) = B
      rw [show e 2 = 1 by decide]; rfl
    · change (![A,B,C,D] : Agent → Finset Good) (e 3) = D
      rw [show e 3 = 3 by decide]; rfl
  rw [← he]
  exact Complete.permute_agents h _

/-- The initial B receipt y+h buys all actual Z three-heads, including
the pure R triple when the deleted label is z. -/
theorem dominant_B_pays_wide
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : Good) (R : Finset Good) (hR : R ⊆ threeTails x y z) (hRc : R.card = 3)
    (hd : ∀ Q : Finset Good, Q ⊆ R → Q.card = 2 → value v 1 Q < v 1 h) :
    LiteralHeadCap v 1 (insert z R) (v 1 y + v 1 h) := by
  have hz : z ∉ R := fun ht => (threeTails_avoids (hR ht)).2.2 rfl
  intro t ht
  by_cases he : t = z
  · subst t
    rw [Finset.erase_insert hz]
    obtain ⟨g,hg⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    have hc : (R.erase g).card = 2 := by rw [Finset.card_erase_of_mem hg,hRc]
    linarith [value_erase v 1 g R hg,ctx.pure_ceiling g (hR hg),hd (R.erase g) (Finset.erase_subset _ _) hc]
  · have hg : t ∈ R := (Finset.mem_insert.mp ht).resolve_left he
    have hc : (R.erase t).card = 2 := by rw [Finset.card_erase_of_mem hg,hRc]
    rw [Finset.erase_insert_of_ne (Ne.symm he),value_insert]
    · linarith [ctx.anchor_order,hd (R.erase t) (Finset.erase_subset _ _) hc]
    · exact fun h => hz (Finset.mem_of_mem_erase h)

/-- The pure A-veto requires no C mixed-head check, because the actual
z deletion leaves the triple R and the surviving packets are pairs. -/
theorem native_large_pure_A_spend
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    {P : Finset Good} (hPc : P.card = 2) (hDf : v 3 z ≤ value v 3 P)
    (caps : CommonNativeCaps v x y z (threeTails x y z) P)
    (h : Good) (hh : h ∈ threeTails x y z \ P)
    (R : Finset Good) (hR : R ⊆ threeTails x y z \ P) (hRc : R.card = 3)
    (init : Complete (![({x} : Finset Good),{y,h},P,insert z R] : Agent → Finset Good))
    (hPaid : v 0 x ≤ value v 0 R) : HasCompleteEFX v := by
  let Z := insert z R
  let Y : Finset Good := {y,h}
  let B : Finset Good := {x,z}
  let X : Agent → Finset Good := ![R,B,Y,P]
  have hxZ : x ∉ Z := by
    intro hg
    rcases Finset.mem_insert.mp hg with hg | hg
    · exact ctx.xz hg
    · exact (threeTails_avoids (Finset.mem_sdiff.mp (hR hg)).1).1 rfl
  have hzR : z ∉ R := fun hg => (threeTails_avoids (Finset.mem_sdiff.mp (hR hg)).1).2.2 rfl
  have oldCut : ScalarStock (insert x Z) ({x} : Finset Good) Z :=
    ⟨Finset.disjoint_singleton_left.mpr hxZ,by simp⟩
  have newCut := oldCut.transfer (Finset.mem_insert_self z R)
  have hCut : ScalarStock (insert x Z) R B := by
    have hSwap := newCut.symm
    simpa [Z,B,Finset.erase_insert hzR,Finset.pair_comm] using hSwap
  have stock : Complete X := complete_recut_first_two
    (complete_Y_mount_swap {x} Y Z P (complete_swap_CD {x} Y P Z init)) oldCut hCut
  have hB : B.card = 2 := by simp [B,Finset.card_insert_of_notMem,ctx.xz]
  have hyh : y ≠ h := (threeTails_avoids (Finset.mem_sdiff.mp hh).1).2.1.symm
  have hY : Y.card = 2 := by simp [Y,Finset.card_insert_of_notMem,hyh]
  have bFloor : v 1 x ≤ value v 1 B := by rw [value_physical_pair v 1 ctx.xz]; exact le_add_of_nonneg_right (ctx.nonnegative 1 z)
  have cFloor : v 2 y ≤ value v 2 Y := by rw [value_physical_pair v 2 hyh]; exact le_add_of_nonneg_right (ctx.nonnegative 2 h)
  refine complete_of_floors_and_one_wide ctx.nonnegative _ ctx.favorites X stock ?_ 0 ?_ ?_
  · intro i
    fin_cases i
    · exact hPaid
    · exact bFloor
    · exact cFloor
    · exact hDf
  · intro i hi
    fin_cases i
    · exact False.elim (hi rfl)
    · exact hB.le
    · exact hY.le
    · exact hPc.le
  · intro i hi g hg
    change g ∈ R at hg
    have hTwo : (R.erase g).card = 2 := by rw [Finset.card_erase_of_mem hg,hRc]
    have hSub : R.erase g ⊆ threeTails x y z \ P := (Finset.erase_subset _ _).trans hR
    have hSubl : R.erase g ⊆ threeTails x y z := fun _ h => (Finset.mem_sdiff.mp (hSub h)).1
    fin_cases i
    · exact False.elim (hi rfl)
    · exact (caps.shared_pure 1 (Or.inr rfl) _ hSubl hTwo).trans bFloor
    · exact (caps.c_ordinary_pair _ hSubl hTwo (proper_pair_of_complement hSub hTwo)).le.trans cFloor
    · exact caps.d_pure_pair _ hSubl hTwo

/-- All exact price comparisons in the common dominant tail branch of
large-C surplus. The failed N mixed head is actually spent by C in M. -/
theorem common_native_large_c_dominant_finish
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    {P : Finset Good} (hPL : P ⊆ threeTails x y z) (hPc : P.card = 2)
    (hDf : v 3 z ≤ value v 3 P)
    (caps : CommonNativeCaps v x y z (threeTails x y z) P)
    (cLarge : ∀ t ∈ threeTails x y z \ P, v 2 y + v 2 t < value v 2 P)
    (h : Good) (hPeak : TailPeak v (threeTails x y z \ P) 1 h)
    (hDom : ∀ Q : Finset Good, Q ⊆ (threeTails x y z \ P).erase h →
      Q.card = 2 → value v 1 Q < v 1 h) : HasCompleteEFX v := by
  classical
  let L := threeTails x y z
  let S := L \ P
  let R := S.erase h
  let Y : Finset Good := {y,h}
  let Z := insert z R
  have hS : S.card = 4 := by rw [Finset.card_sdiff_of_subset hPL,threeTails_card x y z ctx.xy ctx.xz ctx.yz,hPc]
  have hRc : R.card = 3 := by rw [Finset.card_erase_of_mem hPeak.1,hS]
  have hRS : R ⊆ S := Finset.erase_subset _ _
  have hRL : R ⊆ L := fun _ hg => (Finset.mem_sdiff.mp (hRS hg)).1
  have hhL : h ∈ L := (Finset.mem_sdiff.mp hPeak.1).1
  have hyh : y ≠ h := (threeTails_avoids hhL).2.1.symm
  have hzR : z ∉ R := fun hr => (threeTails_avoids (hRL hr)).2.2 rfl
  have hPR : Disjoint P R := Finset.disjoint_left.mpr (fun {_} hp hr => (Finset.mem_sdiff.mp (hRS hr)).2 hp)
  have hPh : Disjoint P ({h} : Finset Good) := by simpa using (Finset.mem_sdiff.mp hPeak.1).2
  have hhR : Disjoint ({h} : Finset Good) R := by simp [R]
  have init : Complete (![({x} : Finset Good),Y,P,Z] : Agent → Finset Good) :=
    complete_Y_mount_swap {x} P Y Z
      (complete_three_anchor_layout ctx.xy ctx.xz ctx.yz P {h} R hPL
        (Finset.singleton_subset_iff.mpr hhL) hRL hPh hPR hhR (by simp [hPc,hRc]))
  have hYc : Y.card = 2 := by simp [Y,Finset.card_insert_of_notMem,hyh]
  have yprice : value v 1 Y = v 1 y + v 1 h := value_physical_pair v 1 hyh
  have bY : v 1 y ≤ value v 1 Y := by
    rw [yprice]; exact le_add_of_nonneg_right (ctx.nonnegative 1 h)
  have bZ : LiteralHeadCap v 1 Z (value v 1 Y) := by
    rw [yprice]
    exact dominant_B_pays_wide ctx h R hRL hRc hDom
  have pureC : value v 2 R < value v 2 P := by
    obtain ⟨g,hg⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    have hTwo : (R.erase g).card = 2 := by rw [Finset.card_erase_of_mem hg,hRc]
    have hSub : R.erase g ⊆ S := (Finset.erase_subset _ _).trans hRS
    have hOrd := caps.c_ordinary_pair (R.erase g) ((Finset.erase_subset _ _).trans hRL) hTwo
      (proper_pair_of_complement hSub hTwo)
    linarith [value_erase v 2 g R hg,cLarge g (hRS hg)]
  have mixed (t : Good) (ht : t ∈ R) :
      let U := Z.erase t
      let W := insert t Y
      ((∀ a ∈ ({h,t} : Finset Good), v 2 y + v 2 a ≤ value v 2 U) ∨
        (v 0 x ≤ value v 0 U ∧
          ∀ a ∈ R.erase t, v 2 z + v 2 a ≤ value v 2 W)) →
      HasCompleteEFX v := by
    intro U W ports
    let Q := R.erase t
    let K : Finset Good := {h,t}
    have htZ : t ∈ Z := Finset.mem_insert_of_mem ht
    have htz : t ≠ z := fun hg => hzR (hg ▸ ht)
    have hth : h ≠ t := fun hg => (Finset.notMem_erase _ _) (hg.symm ▸ ht)
    have hzQ : z ∉ Q := fun hg => hzR (Finset.mem_of_mem_erase hg)
    have hQc : Q.card = 2 := by rw [Finset.card_erase_of_mem ht,hRc]
    have hKc : K.card = 2 := by simp [K,Finset.card_insert_of_notMem,hth]
    have hQS : Q ⊆ S := (Finset.erase_subset _ _).trans hRS
    have hKS : K ⊆ S := Finset.insert_subset_iff.mpr ⟨hPeak.1,Finset.singleton_subset_iff.mpr (hRS ht)⟩
    have hQL : Q ⊆ L := (Finset.erase_subset _ _).trans hRL
    have hKL : K ⊆ L := fun _ hg => (Finset.mem_sdiff.mp (hKS hg)).1
    have hyK : y ∉ K := fun h => (threeTails_avoids (hKL h)).2.1 rfl
    have hU : U = insert z Q := Finset.erase_insert_of_ne htz.symm
    have hW : W = insert y K := by ext g; simp [W,Y,K,or_comm,or_left_comm]
    have own : Complete (![({x} : Finset Good),Y,Z,P] : Agent → Finset Good) :=
      complete_swap_CD {x} Y P Z init
    have dis : Disjoint Y Z := by
      apply Finset.disjoint_left.mpr
      intro g hg ht
      exact (by decide : (1 : Agent) ≠ 2) ((own g).unique
        (show g ∈ (![({x} : Finset Good),Y,Z,P] : Agent → Finset Good) 1 from hg)
        (show g ∈ (![({x} : Finset Good),Y,Z,P] : Agent → Finset Good) 2 from ht))
    have cut0 : ScalarStock (Y ∪ Z) Y Z := ⟨dis,rfl⟩
    have shapeM : Complete (![({x} : Finset Good),W,U,P] : Agent → Finset Good) :=
      complete_recut_middle_two own cut0 (cut0.transfer htZ)
    have outerU : NativeOuterTripleCaps v x P U := by
      rw [hU]; exact native_outer_triple_caps caps Q hQS hQc z (Or.inr rfl)
    have outerW : NativeOuterTripleCaps v x P W := by
      rw [hW]; exact native_outer_triple_caps caps K hKS hKc y (Or.inl rfl)
    have floorW (i : Agent) : v i y ≤ value v i W := by
      rw [hW]
      exact atom_le_whole_of_member ctx.nonnegative i _ (Finset.mem_insert_self y K)
    have hToW : v 1 y + v 1 h ≤ value v 1 W := by
      rw [← yprice]
      exact value_subset_monotone ctx.nonnegative 1 (Finset.subset_insert _ _)
    rcases ports with cM | ⟨aPay,cN⟩
    · have bPay : LiteralHeadCap v 1 U (value v 1 W) := by
        rw [hU]
        apply literal_insert_pair_heads 1 Q z _ hQc hzQ
        · linarith [hDom Q (Finset.erase_subset _ _) hQc,hToW,ctx.nonnegative 1 y]
        · intro g hg
          linarith [ctx.anchor_order,hPeak.2 g (hQS hg),hToW]
      have hCf : v 2 y ≤ value v 2 U := by
        linarith [cM h (Finset.mem_insert_self h {t}),ctx.nonnegative 2 h]
      have cPay : LiteralHeadCap v 2 W (value v 2 U) := by
        rw [hW]
        apply literal_insert_pair_heads 2 K y _ hKc hyK
        · exact (caps.c_ordinary_pair K hKL hKc (proper_pair_of_complement hKS hKc)).le.trans hCf
        · exact cM
      exact common_native_mixed_M ctx hPL hPc W U shapeM outerW outerU (floorW 1) hCf bPay cPay
    · have cPay : LiteralHeadCap v 2 U (value v 2 W) := by
        rw [hU]
        apply literal_insert_pair_heads 2 Q z _ hQc hzQ
        · exact (caps.c_ordinary_pair Q hQL hQc (proper_pair_of_complement hQS hQc)).le.trans (floorW 2)
        · exact cN
      exact common_native_mixed_N ctx hPc W U (complete_rotate_AB_C {x} W U P shapeM)
        outerW outerU aPay (floorW 2) cPay
  by_cases Cguard : LiteralHeadCap v 2 Z (value v 2 P)
  · by_cases Aguard : LiteralHeadCap v 0 Z (v 0 x)
    · let X : Agent → Finset Good := ![{x},Y,P,Z]
      refine ⟨X,init,?_⟩
      intro i j g hg
      fin_cases j
      · have he : g = x := by simpa [X] using hg
        subst g
        simpa [X,value] using value_nonnegative v ctx.nonnegative i (X i)
      · fin_cases i
        · simpa [X,value] using small_bundle_head_le_favorite v ctx.nonnegative 0 x
            (ctx.favorites 0) Y hYc.le g hg
        · exact value_erase_le v ctx.nonnegative 1 Y g hg
        · exact (small_bundle_head_le_favorite v ctx.nonnegative 2 y
            (ctx.favorites 2) Y hYc.le g hg).trans caps.c_native_strict.le
        · exact (small_bundle_head_le_favorite v ctx.nonnegative 3 z
            (ctx.favorites 3) Y hYc.le g hg).trans
            (atom_le_whole_of_member ctx.nonnegative 3 Z (Finset.mem_insert_self z R))
      · fin_cases i
        · simpa [X,value] using small_bundle_head_le_favorite v ctx.nonnegative 0 x
            (ctx.favorites 0) P hPc.le g hg
        · exact (pair_head_cap_from_atom_cap 1 P hPc (v 1 y)
            (fun a ha => ctx.pure_ceiling a (hPL ha)) g hg).trans bY
        · exact value_erase_le v ctx.nonnegative 2 P g hg
        · exact (small_bundle_head_le_favorite v ctx.nonnegative 3 z
            (ctx.favorites 3) P hPc.le g hg).trans
            (atom_le_whole_of_member ctx.nonnegative 3 Z (Finset.mem_insert_self z R))
      · fin_cases i
        · simpa [X,value] using Aguard g hg
        · exact bZ g hg
        · exact Cguard g hg
        · exact value_erase_le v ctx.nonnegative 3 Z g hg
    · unfold LiteralHeadCap at Aguard
      push Not at Aguard
      obtain ⟨t,ht,hSpend⟩ := Aguard
      by_cases he : t = z
      · subst t
        change v 0 x < value v 0 ((insert z R).erase z) at hSpend
        rw [Finset.erase_insert hzR] at hSpend
        exact native_large_pure_A_spend ctx hPc hDf caps h hPeak.1 R hRS hRc init hSpend.le
      have htR := (Finset.mem_insert.mp ht).resolve_left he
      let W := insert t Y
      by_cases hPay : ∀ a ∈ R.erase t, v 2 z + v 2 a ≤ value v 2 W
      · exact mixed t htR (Or.inr ⟨hSpend.le,hPay⟩)
      · push Not at hPay
        obtain ⟨u,hu,hGap⟩ := hPay
        have hU : Z.erase t = insert z (R.erase t) := Finset.erase_insert_of_ne (Ne.symm he)
        have hbuy : v 2 z + v 2 u ≤ value v 2 (Z.erase t) := by
          rw [hU,value_insert]
          · have hm := atom_le_whole_of_member ctx.nonnegative 2 _ hu
            linarith
          · exact fun h => hzR (Finset.mem_of_mem_erase h)
        have all (a : Good) (ha : a ∈ ({h,t} : Finset Good)) :
            v 2 y + v 2 a ≤ value v 2 (Z.erase t) := by
          have hy : y ≠ a := by
            rcases Finset.mem_insert.mp ha with hh | hh
            · exact hh.symm ▸ hyh
            · have htL := hRL htR
              exact (Finset.mem_singleton.mp hh).symm ▸ (threeTails_avoids htL).2.1.symm
          have hSub : ({y,a} : Finset Good) ⊆ W := by
            apply Finset.insert_subset_iff.mpr
            refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self y {h}),Finset.singleton_subset_iff.mpr ?_⟩
            rcases Finset.mem_insert.mp ha with hh | hh
            · rw [hh]; exact Finset.mem_insert_of_mem (by simp [Y])
            · rw [Finset.mem_singleton.mp hh]; exact Finset.mem_insert_self t Y
          have hm := value_subset_monotone ctx.nonnegative 2 hSub
          rw [value_physical_pair v 2 hy] at hm
          linarith
        exact mixed t htR (Or.inl all)
  · unfold LiteralHeadCap at Cguard
    push Not at Cguard
    obtain ⟨t,ht,hSpend⟩ := Cguard
    have he : t ≠ z := by
      intro h
      subst t
      change value v 2 P < value v 2 ((insert z R).erase z) at hSpend
      rw [Finset.erase_insert hzR] at hSpend
      linarith
    have htR := (Finset.mem_insert.mp ht).resolve_left he
    apply mixed t htR
    apply Or.inl
    intro a ha
    have hAS : a ∈ S := by
      rcases Finset.mem_insert.mp ha with h | h
      · rw [h]; exact hPeak.1
      · rw [Finset.mem_singleton.mp h]; exact hRS htR
    exact (cLarge a hAS).le.trans hSpend.le

end EFXFourThird
