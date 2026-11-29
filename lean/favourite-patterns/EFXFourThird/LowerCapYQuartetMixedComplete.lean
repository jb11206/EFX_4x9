import EFXFourThird.LowerCapYQuartetMixedCSpend

/-! Completion of the second original mixed-A crop. A physical W
refusal is spent first; a C-only refusal buys the guarded C scalar cut. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 3000000 in
theorem lower_cap_y_quartet_second_mixed_A_crop
    {v : Valuation} {x y z q d : Good} {P K : Finset Good}
    (ctx : OrientedThreeAnchors v x y z) (cut : LowerCapYQuartet v x y z q P K)
    (qL : q ∈ threeTails x y z) (qMax : ∀ g ∈ threeTails x y z, v 3 g ≤ v 3 q)
    (dCap : NativePurePairCap v 3 z (threeTails x y z))
    (pureD : ∀ H : Finset Good, H ⊆ (threeTails x y z).erase q →
      H.card = 3 → value v 3 H ≤ v 3 z + v 3 q)
    (hd : d ∈ K) (dMax : ∀ g ∈ K, v 2 g ≤ v 2 d)
    (high : value v 2 P < v 2 y + v 2 d) :
    HasCompleteEFX v := by
  let L := threeTails x y z
  let M := L.erase q
  let W := M.erase d
  let C := ({y,d} : Finset Good)
  let D := ({z,q} : Finset Good)
  have dM := cut.kPure hd
  have dl := Finset.mem_of_mem_erase dM
  have pm := cut.pPure
  have pW : P ⊆ W := by
    intro a ha
    exact Finset.mem_erase.mpr
      ⟨fun eq => Finset.disjoint_left.mp cut.stock.disjoint ha
        (Finset.mem_insert_of_mem (eq.symm ▸ hd)),pm ha⟩
  have Wc : W.card = 4 := by
    change ((threeTails x y z).erase q |>.erase d).card = 4
    rw [Finset.card_erase_of_mem dM,Finset.card_erase_of_mem qL,
      threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  have dny := (threeTails_avoids dl).2.1.symm
  have qnz := (threeTails_avoids qL).2.2.symm
  have cc : C.card = 2 := by simp [C,Finset.card_insert_of_notMem,dny]
  have dc : D.card = 2 := by simp [D,Finset.card_insert_of_notMem,qnz]
  have cV : value v 2 C = v 2 y + v 2 d := value_physical_pair v 2 dny
  have dV : value v 3 D = v 3 z + v 3 q := value_physical_pair v 3 qnz
  have cF : v 2 y ≤ value v 2 C := by rw [cV]; exact le_add_of_nonneg_right (ctx.nonnegative 2 d)
  have dF : v 3 z ≤ value v 3 D := by rw [dV]; exact le_add_of_nonneg_right (ctx.nonnegative 3 q)
  have bF : v 1 y ≤ value v 1 W :=
    cut.bFloor.trans (value_subset_monotone ctx.nonnegative 1 pW)
  have py : y ∉ M := fun h => (threeTails_avoids (Finset.mem_of_mem_erase h)).2.1 rfl
  have h0 : ScalarStock (insert y M) ({y} : Finset Good) M :=
    ⟨Finset.disjoint_singleton_left.mpr py,by simp⟩
  have inv : ScalarStock (insert y M) C W := by
    simpa [C,W,Finset.pair_comm d y] using h0.transfer dM
  have wM : W ⊆ M := Finset.erase_subset _ _
  have dp : ∀ g ∈ W, value v 3 (W.erase g) ≤ v 3 z + v 3 q := by
    intro g hg
    exact pureD _ ((Finset.erase_subset _ _).trans wM) (by rw [Finset.card_erase_of_mem hg,Wc])
  by_cases aPay : ∀ g ∈ W, value v 0 (W.erase g) ≤ v 0 x
  · by_cases cPay : ∀ g ∈ W, value v 2 (W.erase g) ≤ value v 2 C
    · have done := complete_padded_native_cut ctx.xy ctx.xz ctx.yz qL inv.symm
      have BAtoms : ∀ g ∈ D, v 1 g ≤ value v 1 W := by
        intro g hg
        rcases Finset.mem_insert.mp hg with he | he
        · subst g; exact ctx.anchor_order.trans bF
        · rw [Finset.mem_singleton.mp he]; exact (ctx.pure_ceiling q qL).trans bF
      refine shifted_hall_strong_D_fixed_owners ctx W C D done cc.le bF cF dF ?_
        aPay (small_bundle_head_le_favorite v ctx.nonnegative 0 x (ctx.favorites 0) D dc.le)
        cPay (fun g hg => (small_bundle_head_le_favorite v ctx.nonnegative 2 y (ctx.favorites 2) D dc.le g hg).trans cF)
        (fun g hg => (dp g hg).trans (le_of_eq dV.symm))
        (literal_small_packet_head_from_atom_caps ctx.nonnegative 1 D _ dc.le
          (value_nonnegative v ctx.nonnegative 1 W) BAtoms)
      intro g hg
      rcases Finset.mem_insert.mp hg with he | he
      · rw [he]
      · rw [Finset.mem_singleton.mp he]; exact ctx.pure_ceiling d dl
    push Not at cPay
    obtain ⟨g,hg,debt⟩ := cPay
    obtain ⟨l,hl,lMin⟩ := Finset.exists_min_image W (v 2) (Finset.card_pos.mp
      (by rw [Wc]; decide : 0 < W.card))
    have hd' : value v 2 C < value v 2 (W.erase l) := by
      have hvG := value_erase v 2 g W hg
      have hvL := value_erase v 2 l W hl
      linarith [lMin g hg]
    exact lower_cap_y_quartet_mixed_A_paid_C_head ctx cut qL qMax dCap hd dMax high hl lMin
      (by rw [cV] at hd'; exact hd')
  push Not at aPay
  obtain ⟨g,hg,debt⟩ := aPay
  have done := complete_padded_native_cut ctx.xy ctx.xz ctx.yz qL inv
  apply shifted_hall_A_spend_from_stock (p := d) (q := q) ctx W Wc
    (wM.trans (Finset.erase_subset _ _)) dl qL done dp hg debt
  intro t ht
  exact lower_cap_y_quartet_C_greatest_pad_pair_guard ctx cut dMax high _
    ((Finset.erase_subset _ _).trans (Finset.erase_subset g W))
    (by rw [Finset.card_erase_of_mem ht,Finset.card_erase_of_mem hg,Wc])

theorem lower_cap_y_quartet_mixed_A_refusal
    {v : Valuation} {x y z q t : Good} {P K : Finset Good}
    (ctx : OrientedThreeAnchors v x y z) (cut : LowerCapYQuartet v x y z q P K)
    (qL : q ∈ threeTails x y z) (qMax : ∀ g ∈ threeTails x y z, v 3 g ≤ v 3 q)
    (dCap : NativePurePairCap v 3 z (threeTails x y z))
    (pureD : ∀ H : Finset Good, H ⊆ (threeTails x y z).erase q →
      H.card = 3 → value v 3 H ≤ v 3 z + v 3 q)
    (ht : t ∈ K) (aDebt : v 0 x < value v 0 (insert y (K.erase t))) :
    HasCompleteEFX v := by
  rcases lower_cap_y_quartet_first_mixed_A_crop ctx cut qL qMax dCap ht aDebt with h | h
  · exact h
  · obtain ⟨d,hd,dMax,high⟩ := h
    exact lower_cap_y_quartet_second_mixed_A_crop ctx cut qL qMax dCap pureD hd dMax high

end EFXFourThird
