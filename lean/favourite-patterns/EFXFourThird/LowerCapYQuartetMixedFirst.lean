import EFXFourThird.LowerCapYQuartetCore

/-! The first original mixed A crop. Its failure yields the exact
C-greatest coupon and strict raw-P comparison for the next quartet. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem finish_native_with_wide_tests
    {v : Valuation} {f : Agent → Good}
    (hn : Nonnegative v) (hf : ∀ i, Favorite v i (f i))
    (X : Agent → Finset Good) (stock : Complete X)
    (floors : ∀ i, v i (f i) ≤ value v i (X i))
    (guards : ∀ i j, i ≠ j → 2 < (X j).card →
      ∀ g ∈ X j, value v i ((X j).erase g) ≤ value v i (X i)) :
    HasCompleteEFX v := by
  refine ⟨X,stock,?_⟩
  intro i j g hg
  by_cases small : (X j).card ≤ 2
  · exact (small_bundle_head_le_favorite v hn i (f i) (hf i) (X j) small g hg).trans (floors i)
  by_cases same : i = j
  · subst j
    exact value_erase_le v hn i _ g hg
  exact guards i j same (by omega) g hg

set_option maxHeartbeats 2700000 in
theorem lower_cap_y_quartet_first_mixed_A_crop
    {v : Valuation} {x y z q t : Good} {P K : Finset Good}
    (ctx : OrientedThreeAnchors v x y z) (cut : LowerCapYQuartet v x y z q P K)
    (qL : q ∈ threeTails x y z) (qMax : ∀ g ∈ threeTails x y z, v 3 g ≤ v 3 q)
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
          exact lower_cap_D_guard_small_active_head ctx qL qMax dCap _
            ((Finset.erase_subset _ _).trans (Finset.insert_subset_insert _ rL))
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

end EFXFourThird
