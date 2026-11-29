import EFXFourThird.ShiftedHallDualQuartet

/-! The exact balanced scalar lower-detached cap exit, including the
physical mixed A refusal and both outcomes of the C-paid literal crop. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem lower_cap_D_guard_small_active_head
    {v : Valuation} {x y z q : Good} (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z)
    (maxQ : ∀ t ∈ threeTails x y z, v 3 t ≤ v 3 q)
    (capD : NativePurePairCap v 3 z (threeTails x y z))
    (H : Finset Good) (hh : H ⊆ insert y (threeTails x y z))
    (hc : H.card ≤ 2) : value v 3 H ≤ v 3 z + v 3 q := by
  by_cases n : H.card = 2
  · by_cases yy : y ∈ H
    · have sz : (H.erase y).card = 1 := by rw [Finset.card_erase_of_mem yy,n]
      obtain ⟨d,he⟩ := Finset.card_eq_one.mp sz
      have dm : d ∈ H.erase y := by simp [he]
      have dl : d ∈ threeTails x y z :=
        (Finset.mem_insert.mp (hh (Finset.mem_of_mem_erase dm))).resolve_left (Finset.mem_erase.mp dm).1
      have hv := value_erase v 3 y H yy
      rw [he] at hv
      have hv' : value v 3 H = v 3 y + v 3 d := by simpa [value] using hv
      rw [hv']
      exact add_le_add (show v 3 y ≤ v 3 z from ctx.favorites 3 y) (maxQ d dl)
    · have hs : H ⊆ threeTails x y z := by
        intro t ht
        exact (Finset.mem_insert.mp (hh ht)).resolve_left (fun e => yy (e ▸ ht))
      exact (capD H hs n).trans (le_add_of_nonneg_right (ctx.nonnegative 3 q))
  · exact (whole_at_most_one_le_favorite ctx.nonnegative (ctx.favorites 3) H (by omega)).trans
      (le_add_of_nonneg_right (ctx.nonnegative 3 q))

/-- Native floors pay all literal heads of the small packets. Only the
specified owner's wide bundle has additional actual head tests. -/
theorem finish_native_one_wide
    {v : Valuation} {f : Agent → Good}
    (hn : Nonnegative v) (hf : ∀ i, Favorite v i (f i))
    (X : Agent → Finset Good) (stock : Complete X) (wide : Agent)
    (small : ∀ j, j ≠ wide → (X j).card ≤ 2)
    (floors : ∀ i, v i (f i) ≤ value v i (X i))
    (guards : ∀ i, i ≠ wide → ∀ g ∈ X wide, value v i ((X wide).erase g) ≤ value v i (X i)) :
    HasCompleteEFX v := by
  refine ⟨X,stock,?_⟩
  intro i j g hg
  by_cases he : j = wide
  · subst j
    by_cases hi : i = wide
    · subst i
      exact value_erase_le v hn wide (X wide) g hg
    · exact guards i hi g hg
  · exact (small_bundle_head_le_favorite v hn i (f i) (hf i) (X j) (small j he) g hg).trans (floors i)

set_option maxHeartbeats 2400000 in
/-- The original paid pure triple versus the charged A pair, with
the physical fourth tail moved onto B's favorite. -/
theorem lower_cap_balanced_paid_C_spend
    {v : Valuation} {x y z q u : Good} (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z) (uM : u ∈ (threeTails x y z).erase q)
    (qMax : ∀ t ∈ threeTails x y z, v 3 t ≤ v 3 q)
    (capD : NativePurePairCap v 3 z (threeTails x y z))
    (T : Finset Good) (tSub : T ⊆ ((threeTails x y z).erase q).erase u) (tc : T.card = 3)
    (aPaid : v 0 x < v 0 y + v 0 u) (cPaid : v 2 y ≤ value v 2 T) :
    HasCompleteEFX v := by
  let L := threeTails x y z
  let M := L.erase q
  let W := M.erase u
  have wCard : W.card = 4 := by
    change (((threeTails x y z).erase q).erase u).card = 4
    rw [Finset.card_erase_of_mem uM,Finset.card_erase_of_mem qL,threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  have notAll : ¬ W ⊆ T := by
    intro h
    have hc := Finset.card_le_card h
    omega
  obtain ⟨w,wW,wt⟩ := Finset.not_subset.mp notAll
  have tEq : W.erase w = T := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro t ht
      exact Finset.mem_erase.mpr ⟨fun he => wt (he ▸ ht),tSub ht⟩
    · rw [Finset.card_erase_of_mem wW,wCard,tc]
  have noY : y ∉ M := fun hm => (threeTails_avoids (Finset.mem_of_mem_erase hm)).2.1 rfl
  have uL := Finset.mem_of_mem_erase uM
  have wL := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase wW)
  have nyu := (threeTails_avoids uL).2.1.symm
  have nxw := (threeTails_avoids wL).1.symm
  have nzq := (threeTails_avoids qL).2.2.symm
  have ACard : ({y,u} : Finset Good).card = 2 := by simp [Finset.card_insert_of_notMem,nyu]
  have BCard : ({x,w} : Finset Good).card = 2 := by simp [Finset.card_insert_of_notMem,nxw]
  have DCard : ({z,q} : Finset Good).card = 2 := by simp [Finset.card_insert_of_notMem,nzq]
  have stk0 : ScalarStock (insert y M) ({y} : Finset Good) M :=
    ⟨Finset.disjoint_singleton_left.mpr noY,by simp⟩
  have stk : ScalarStock (insert y M) ({y,u} : Finset Good) W := by
    simpa [W,Finset.pair_comm u y] using stk0.transfer uM
  have start := complete_padded_native_cut ctx.xy ctx.xz ctx.yz qL stk.symm
  have xNot : x ∉ W :=
    fun h => (threeTails_avoids (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h))).1 rfl
  have two0 : ScalarStock (insert x W) ({x} : Finset Good) W :=
    ⟨Finset.disjoint_singleton_left.mpr xNot,by simp⟩
  have two : ScalarStock (insert x W) ({x,w} : Finset Good) T := by
    simpa [tEq,Finset.pair_comm w x] using two0.transfer wW
  have mid := complete_recut_first_two start two0 two
  let X : Agent → Finset Good := ![{y,u},{x,w},T,{z,q}]
  have stock : Complete X := by
    refine shifted_hall_strong_D_permute mid
      ((Equiv.swap (0 : Agent) 2).trans (Equiv.swap (0 : Agent) 1)) ?_
    intro j
    fin_cases j <;> rfl
  have aV : value v 0 ({y,u} : Finset Good) = v 0 y + v 0 u := value_physical_pair v 0 nyu
  have bV : value v 1 ({x,w} : Finset Good) = v 1 x + v 1 w := value_physical_pair v 1 nxw
  have dV : value v 3 ({z,q} : Finset Good) = v 3 z + v 3 q := value_physical_pair v 3 nzq
  have tL : T ⊆ L := tSub.trans ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
  have aFloor : v 0 x ≤ value v 0 ({y,u} : Finset Good) := by linarith
  have bFloor : v 1 x ≤ value v 1 ({x,w} : Finset Good) := by linarith [ctx.nonnegative 1 w]
  refine finish_native_one_wide ctx.nonnegative ctx.favorites X stock 2 ?_ ?_ ?_
  · intro j hj
    fin_cases j
    · exact ACard.le
    · exact BCard.le
    · exact (hj rfl).elim
    · exact DCard.le
  · intro i
    fin_cases i
    · exact aFloor
    · exact bFloor
    · exact cPaid
    · change v 3 z ≤ value v 3 ({z,q} : Finset Good)
      linarith [ctx.nonnegative 3 q]
  · intro i hi g hg
    change g ∈ T at hg
    have hc2 : (T.erase g).card = 2 := by rw [Finset.card_erase_of_mem hg,tc]
    have hsub := (Finset.erase_subset g T).trans tL
    fin_cases i
    · exact (((three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz ctx.no_seed 0 (Or.inl rfl))) _ hsub hc2).le.trans aFloor
    · exact (((three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz ctx.no_seed 1 (Or.inr rfl))) _ hsub hc2).le.trans bFloor
    · exact (hi rfl).elim
    · change value v 3 (T.erase g) ≤ value v 3 ({z,q} : Finset Good)
      rw [dV]
      exact lower_cap_D_guard_small_active_head ctx qL qMax capD _
        (hsub.trans (Finset.subset_insert _ _)) hc2.le

set_option maxHeartbeats 2500000 in
theorem lower_cap_balanced_scalar_complete
    {v : Valuation} {x y z q : Good} (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z) (qMax : ∀ t ∈ threeTails x y z, v 3 t ≤ v 3 q)
    (capD : NativePurePairCap v 3 z (threeTails x y z))
    (pureD : ∀ W : Finset Good, W ⊆ (threeTails x y z).erase q →
      W.card = 3 → value v 3 W ≤ v 3 z + v 3 q)
    (F U : Finset Good)
    (fCard : F.card = 3) (uCard : U.card = 2)
    (fM : F ⊆ (threeTails x y z).erase q) (uM : U ⊆ (threeTails x y z).erase q)
    (stock : ScalarStock (insert y ((threeTails x y z).erase q)) F (insert y U))
    (scalar : ScalarIsEFX v 1 F (insert y U))
    (bf : v 1 y ≤ value v 1 F) :
    HasCompleteEFX v := by
  let L := threeTails x y z
  let M := L.erase q
  have fL : F ⊆ L := fM.trans (Finset.erase_subset _ _)
  have uL : U ⊆ L := uM.trans (Finset.erase_subset _ _)
  have ny : y ∉ U := fun h => (threeTails_avoids (uL h)).2.1 rfl
  have yuCard : (insert y U).card = 3 := by rw [Finset.card_insert_of_notMem ny,uCard]
  have bigU : v 1 y ≤ value v 1 (insert y U) :=
    atom_le_whole_of_member ctx.nonnegative 1 _ (Finset.mem_insert_self _ _)
  have aF : ∀ g ∈ F, value v 0 (F.erase g) ≤ v 0 x := by
    intro g hg
    exact ((three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz ctx.no_seed 0 (Or.inl rfl)) _
      ((Finset.erase_subset _ _).trans fL) (by rw [Finset.card_erase_of_mem hg,fCard])).le
  by_cases aMixed : ∀ u ∈ U, v 0 y + v 0 u ≤ v 0 x
  · have aU := literal_insert_pair_heads (v := v) 0 U y (v 0 x) uCard ny
      (((three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz ctx.no_seed 0 (Or.inl rfl)) U uL uCard).le) aMixed
    refine shifted_hall_lower_scalar_B_guarded ctx qL F (insert y U) stock scalar bf bigU aF aU ?_ ?_
    · intro g hg
      exact lower_cap_D_guard_small_active_head ctx qL qMax capD _
        ((Finset.erase_subset _ _).trans (fL.trans (Finset.subset_insert _ _)))
        (by rw [Finset.card_erase_of_mem hg,fCard])
    · intro g hg
      exact lower_cap_D_guard_small_active_head ctx qL qMax capD _
        ((Finset.erase_subset _ _).trans (Finset.insert_subset_insert _ uL))
        (by rw [Finset.card_erase_of_mem hg,yuCard])
  push Not at aMixed
  obtain ⟨u,hu,paidA⟩ := aMixed
  have huM := uM hu
  let W := M.erase u
  by_cases paidC : ∃ T : Finset Good, T ⊆ W ∧ T.card = 3 ∧ v 2 y ≤ value v 2 T
  · obtain ⟨T,tW,tc,ct⟩ := paidC
    exact lower_cap_balanced_paid_C_spend ctx qL huM qMax capD T tW tc paidA ct
  have wCard : W.card = 4 := by
    change (((threeTails x y z).erase q).erase u).card = 4
    rw [Finset.card_erase_of_mem huM,Finset.card_erase_of_mem qL,threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  have fW : F ⊆ W := by
    intro g hg
    exact Finset.mem_erase.mpr
      ⟨fun he => Finset.disjoint_left.mp stock.disjoint hg
        (Finset.mem_insert_of_mem (he.symm ▸ hu)),fM hg⟩
  have wp : v 1 y ≤ value v 1 W := bf.trans (value_subset_monotone ctx.nonnegative 1 fW)
  -- In this wing only the actual C three-heads, not the whole quartet,
  -- must be under the old y budget; retain its full original guard.
  let C : Finset Good := {y,u}
  let D : Finset Good := {z,q}
  have nyu := (threeTails_avoids (uL hu)).2.1.symm
  have nzq := (threeTails_avoids qL).2.2.symm
  have cc : C.card = 2 := by simp [C,Finset.card_insert_of_notMem,nyu]
  have dc : D.card = 2 := by simp [D,Finset.card_insert_of_notMem,nzq]
  have cv : value v 2 C = v 2 y + v 2 u := value_physical_pair v 2 nyu
  have dv : value v 3 D = v 3 z + v 3 q := value_physical_pair v 3 nzq
  have cf : v 2 y ≤ value v 2 C := by linarith [ctx.nonnegative 2 u]
  have df : v 3 z ≤ value v 3 D := by linarith [ctx.nonnegative 3 q]
  have ws : W ⊆ M := Finset.erase_subset _ _
  have cPay : ∀ g ∈ W, value v 2 (W.erase g) ≤ value v 2 C := by
    intro g hg
    have n : ¬ v 2 y ≤ value v 2 (W.erase g) := fun e =>
      paidC ⟨_,Finset.erase_subset _ _,by rw [Finset.card_erase_of_mem hg,wCard],e⟩
    exact (le_of_lt (lt_of_not_ge n)).trans cf
  have dPay : ∀ g ∈ W, value v 3 (W.erase g) ≤ v 3 z + v 3 q := by
    intro g hg
    exact pureD _ ((Finset.erase_subset _ _).trans ws)
      (by rw [Finset.card_erase_of_mem hg,wCard])
  have yyM : y ∉ M := fun hy => (threeTails_avoids (Finset.mem_of_mem_erase hy)).2.1 rfl
  have bank0 : ScalarStock (insert y M) ({y} : Finset Good) M :=
    ⟨Finset.disjoint_singleton_left.mpr yyM,by simp⟩
  have bank : ScalarStock (insert y M) C W := by
    simpa [C,W,Finset.pair_comm u y] using bank0.transfer huM
  by_cases aPay : ∀ g ∈ W, value v 0 (W.erase g) ≤ v 0 x
  · have complete := complete_padded_native_cut ctx.xy ctx.xz ctx.yz qL bank.symm
    have dAtoms : ∀ g ∈ D, v 1 g ≤ value v 1 W := by
      intro g hg
      rcases Finset.mem_insert.mp hg with e | e
      · rw [e]; exact ctx.anchor_order.trans wp
      · rw [Finset.mem_singleton.mp e]; exact (ctx.pure_ceiling q qL).trans wp
    refine shifted_hall_strong_D_fixed_owners ctx W C D complete cc.le wp cf df ?_
      aPay (small_bundle_head_le_favorite v ctx.nonnegative 0 x (ctx.favorites 0) D dc.le)
      cPay (fun g hg => (small_bundle_head_le_favorite v ctx.nonnegative 2 y (ctx.favorites 2) D dc.le g hg).trans cf)
      (fun g hg => (dPay g hg).trans (le_of_eq dv.symm))
      (literal_small_packet_head_from_atom_caps ctx.nonnegative 1 D _ dc.le
        (value_nonnegative v ctx.nonnegative 1 W) dAtoms)
    intro g hg
    rcases Finset.mem_insert.mp hg with e | e
    · rw [e]
    · rw [Finset.mem_singleton.mp e]; exact ctx.pure_ceiling u (uL hu)
  push Not at aPay
  obtain ⟨g,hg,debt⟩ := aPay
  have physical := complete_padded_native_cut ctx.xy ctx.xz ctx.yz qL bank
  apply shifted_hall_A_spend_from_stock (p := u) (q := q) ctx W wCard
    (ws.trans (Finset.erase_subset _ _)) (uL hu) qL physical dPay hg debt
  intro t ht
  exact (value_erase_le v ctx.nonnegative 2 (W.erase g) t ht).trans
    ((cPay g hg).trans (le_of_eq cv))

end EFXFourThird
