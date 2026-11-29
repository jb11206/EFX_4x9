import EFXFourThird.WeakBQuartetPureA

/-! The first two exact mixed A crops of a weak-B y-quartet. They use
native pad prices only on K; the final sole C refusal records its
actual physical deleted atom and true head price. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 2700000 in
theorem weak_B_quartet_first_mixed_A_crop
    {v : Valuation} {x y z q t : Good} {P K : Finset Good}
    (ctx : OrientedThreeAnchors v x y z) (cut : LowerCapYQuartet v x y z q P K)
    (qL : q ∈ threeTails x y z) (qMax : ∀ g ∈ K, v 3 g ≤ v 3 q)
    (dCap : NativePurePairCap v 3 z (threeTails x y z))
    (ht : t ∈ K) (aDebt : v 0 x < value v 0 (insert y (K.erase t))) :
    HasCompleteEFX v ∨ ∃ d ∈ K, (∀ g ∈ K, v 2 g ≤ v 2 d) ∧
      value v 2 P < v 2 y + v 2 d := by
  let L := threeTails x y z
  let R := K.erase t
  let Y := insert y R
  let W := insert t P
  let Z : Finset Good := {z,q}
  have pL : P ⊆ L := cut.pPure.trans (Finset.erase_subset _ _)
  have kL : K ⊆ L := cut.kPure.trans (Finset.erase_subset _ _)
  have rSub : R ⊆ K := Finset.erase_subset _ _
  have rL := rSub.trans kL
  have dis : Disjoint P K := cut.stock.disjoint.mono_right (Finset.subset_insert _ _)
  have rc : R.card = 2 := by change (K.erase t).card = 2; rw [Finset.card_erase_of_mem ht,cut.kCard]
  have rn : R.Nonempty := Finset.card_pos.mp (by rw [rc]; decide : 0 < R.card)
  by_cases cPay : ∀ g ∈ R, v 2 y + v 2 g ≤ value v 2 W
  · left
    have tn := Finset.disjoint_left.mp dis.symm ht
    have ntY := (threeTails_avoids (kL ht)).2.1
    have en : y ∉ R := fun hy => cut.k_ne_y (rSub hy)
    have yc : Y.card = 3 := by change (insert y R).card = 3; rw [Finset.card_insert_of_notMem en,rc]
    have wc : W.card = 3 := by change (insert t P).card = 3; rw [Finset.card_insert_of_notMem tn,cut.pCard]
    have nZ := (threeTails_avoids qL).2.2.symm
    have zc : Z.card = 2 := by simp [Z,Finset.card_insert_of_notMem,nZ]
    have zv : value v 3 Z = v 3 z + v 3 q := value_physical_pair v 3 nZ
    have wL : W ⊆ L := Finset.insert_subset (kL ht) pL
    have cF : v 2 y ≤ value v 2 W := by
      obtain ⟨a,ha⟩ := rn
      exact (le_add_of_nonneg_right (ctx.nonnegative 2 a)).trans (cPay a ha)
    have cPure : value v 2 R ≤ value v 2 W := by
      obtain ⟨a,b,nab,eq⟩ := Finset.card_eq_two.mp rc
      have hb : b ∈ R := by simp [eq]
      rw [eq,value_physical_pair v 2 nab]
      exact (add_le_add (show v 2 a ≤ v 2 y from ctx.favorites 2 a) le_rfl).trans (cPay b hb)
    have cY := literal_insert_pair_heads 2 R y (value v 2 W) rc en cPure cPay
    have inv0 := cut.stock.transfer (Finset.mem_insert_of_mem ht)
    rw [Finset.erase_insert_of_ne ntY.symm] at inv0
    have st0 := complete_padded_native_cut ctx.xy ctx.xz ctx.yz qL inv0
    let X : Agent → Finset Good := ![Y,{x},W,Z]
    let e := (Equiv.swap (0 : Agent) 2).trans (Equiv.swap (0 : Agent) 1)
    have stk : Complete X := by
      refine shifted_hall_strong_D_permute st0 e ?_
      intro j
      fin_cases j <;> rfl
    have pureA : NativePurePairCap v 0 x L := fun S hs sc =>
      (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz ctx.no_seed
        0 (Or.inl rfl) S hs sc).le
    have pureB : NativePurePairCap v 1 x L := fun S hs sc =>
      (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz ctx.no_seed
        1 (Or.inr rfl) S hs sc).le
    have bY := literal_insert_pair_heads 1 R y (v 1 x) rc en (pureB R rL rc)
      (fun a ha => (cut.b_single_tariff ctx (rSub ha)).trans (pureB P pL cut.pCard))
    refine finish_native_with_wide_tests ctx.nonnegative ctx.favorites X stk ?_ ?_
    · intro i
      fin_cases i
      · exact aDebt.le
      · simp [X,value]
      · exact cF
      · change v 3 z ≤ value v 3 Z
        rw [zv]
        exact le_add_of_nonneg_right (ctx.nonnegative 3 q)
    · intro i j ne big g hg
      fin_cases j
      · change g ∈ Y at hg
        fin_cases i
        · exact (ne rfl).elim
        · simpa [X,value] using bY g hg
        · exact cY g hg
        · change value v 3 (Y.erase g) ≤ value v 3 Z
          rw [zv]
          exact weak_B_D_guard_y_head ctx qL dCap K kL qMax _
            ((Finset.erase_subset _ _).trans (Finset.insert_subset_insert _ rSub))
            (by rw [Finset.card_erase_of_mem hg,yc])
      · change 2 < ({x} : Finset Good).card at big
        simp at big
      · change g ∈ W at hg
        have hs := (Finset.erase_subset g W).trans wL
        have hc : (W.erase g).card = 2 := by rw [Finset.card_erase_of_mem hg,wc]
        fin_cases i
        · exact (pureA _ hs hc).trans aDebt.le
        · simpa [X,value] using pureB _ hs hc
        · exact (ne rfl).elim
        · change value v 3 (W.erase g) ≤ value v 3 Z
          rw [zv]
          exact (dCap _ hs hc).trans (le_add_of_nonneg_right (ctx.nonnegative 3 q))
      · change 2 < Z.card at big
        rw [zc] at big
        omega
  right
  push Not at cPay
  obtain ⟨g,hg,hDebt⟩ := cPay
  obtain ⟨d,hd,dmax⟩ := Finset.exists_max_image K (v 2) (Finset.card_pos.mp
    (by rw [cut.kCard]; decide : 0 < K.card))
  refine ⟨d,hd,dmax,?_⟩
  exact (value_subset_monotone ctx.nonnegative 2 (Finset.subset_insert t P)).trans_lt
    (hDebt.trans_le (add_le_add le_rfl (dmax g (rSub hg))))


set_option maxHeartbeats 3000000 in
theorem weak_B_quartet_second_mixed_A_crop
    {v : Valuation} {x y z q d : Good} {P K : Finset Good}
    (ctx : OrientedThreeAnchors v x y z) (cut : LowerCapYQuartet v x y z q P K)
    (qL : q ∈ threeTails x y z)
    (pureD : ∀ H : Finset Good, H ⊆ (threeTails x y z).erase q →
      H.card = 3 → value v 3 H ≤ v 3 z + v 3 q)
    (hd : d ∈ K) (dMax : ∀ g ∈ K, v 2 g ≤ v 2 d)
    (high : value v 2 P < v 2 y + v 2 d) :
    HasCompleteEFX v ∨ ∃ l ∈ ((threeTails x y z).erase q).erase d,
      (∀ g ∈ ((threeTails x y z).erase q).erase d, v 2 l ≤ v 2 g) ∧
      v 2 y + v 2 d < value v 2 (((threeTails x y z).erase q).erase d |>.erase l) := by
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
    · left
      have done := complete_padded_native_cut ctx.xy ctx.xz ctx.yz qL inv.symm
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
    exact Or.inr ⟨l,hl,lMin,by rw [cV] at hd'; exact hd'⟩
  push Not at aPay
  obtain ⟨g,hg,debt⟩ := aPay
  left
  have done := complete_padded_native_cut ctx.xy ctx.xz ctx.yz qL inv
  apply shifted_hall_A_spend_from_stock (p := d) (q := q) ctx W Wc
    (wM.trans (Finset.erase_subset _ _)) dl qL done dp hg debt
  intro t ht
  exact lower_cap_y_quartet_C_greatest_pad_pair_guard ctx cut dMax high _
    ((Finset.erase_subset _ _).trans (Finset.erase_subset g W))
    (by rw [Finset.card_erase_of_mem ht,Finset.card_erase_of_mem hg,Wc])


end EFXFourThird
