import Pro211HigherCap.CommonNoFundedNoTriple

/-! C-paid triple forks of the corrected common-maximum proof. The paid-A
mixed crop is taken first, so its shifted native z-charge recuts later in
the manuscript are covered without assuming an omission is non-native. -/

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

theorem nf_paid_three_A_entrance
    {v : Valuation} {x y z p q a t e : Good}
    (h : NoFundedData v x y z p q a) (W : Finset Good)
    (stock : ScalarStock (nfF x y z a) W ({t,e} : Finset Good))
    (te : t ≠ e) (wc : W.card = 3) (paid : v 2 y ≤ value v 2 W) :
    HasCompleteEFX v ∨ ∀ u ∈ ({t,e} : Finset Good), v 0 y + v 0 u ≤ v 0 x := by
  classical
  by_cases guard : ∀ u ∈ ({t,e} : Finset Good), v 0 y + v 0 u ≤ v 0 x
  · exact Or.inr guard
  · left
    push Not at guard
    obtain ⟨u,hu,debt⟩ := guard
    rcases Finset.mem_insert.mp hu with he | he
    · subst u
      exact nf_mixed_A_crop h W stock te wc paid debt.le
    · have ue : u = e := Finset.mem_singleton.mp he
      subst u
      have swapped : ScalarStock (nfF x y z a) W ({e,t} : Finset Good) := by
        simpa only [Finset.pair_comm e t] using stock
      exact nf_mixed_A_crop h W swapped te.symm wc paid debt.le

theorem nf_paid_three_first_fork
    {v : Valuation} {x y z p q a m n : Good}
    (h : NoFundedData v x y z p q a) (W : Finset Good)
    (stock : ScalarStock (nfF x y z a) W ({m,n} : Finset Good))
    (mn : m ≠ n) (wc : W.card = 3) (paid : v 2 y ≤ value v 2 W)
    (order : v 2 n ≤ v 2 m) (under : value v 2 W < v 2 y + v 2 m) :
    HasCompleteEFX v := by
  classical
  let V := insert n W
  let C : Finset Good := {y,m}
  have mF : m ∈ nfF x y z a := stock.right_subset (by simp)
  have nF : n ∈ nfF x y z a := stock.right_subset (by simp)
  have ws : W ⊆ nfF x y z a := stock.left_subset
  have nNoW : n ∉ W := Finset.disjoint_left.mp stock.disjoint.symm (by simp)
  have ym : y ≠ m := (threeTails_avoids (h.f_sub mF)).2.1.symm
  have cc : C.card = 2 := by simp [C,Finset.card_insert_of_notMem,ym]
  have vc : V.card = 4 := by rw [Finset.card_insert_of_notMem nNoW,wc]
  have vs : V ⊆ nfF x y z a := by
    intro t ht
    rcases Finset.mem_insert.mp ht with he | he
    · rw [he]; exact nF
    · exact ws he
  have stockV : ScalarStock (nfF x y z a) V ({m} : Finset Good) := by
    simpa [V,Finset.erase_insert_of_ne mn] using stock.transfer (show n ∈ ({m,n} : Finset Good) by simp)
  have physical : Complete (![{x},V,C,nfK z a] : Agent → Finset Good) := h.complete_cut stockV
  have cValue (i : Agent) : value v i C = v i y + v i m := value_physical_pair v i ym
  have floor (i : Agent) : v i y ≤ value v i C := by
    rw [cValue]
    exact le_add_of_nonneg_right (h.native.ctx.nonnegative i m)
  have vPaid : v 2 y ≤ value v 2 V := paid.trans
    (nf_value_mono h.native.ctx.nonnegative 2 (Finset.subset_insert _ _))
  have scalar : ScalarIsEFX v 2 V C := by
    constructor
    · apply nf_insert_heads 2 W n (value v 2 C) nNoW
        (by rw [cValue]; exact under.le)
      intro t ht
      have cap := h.c_three_heads (ws.trans h.f_sub) wc t ht
      rw [cValue]
      linarith
    · intro t ht
      exact (small_bundle_head_le_favorite v h.native.ctx.nonnegative 2 y
        (h.native.ctx.favorites 2) C cc.le t ht).trans vPaid
  by_cases aHeads : ∀ t ∈ V, value v 0 (V.erase t) ≤ v 0 x
  · apply nf_scalar_choose h V C physical aHeads
      (small_bundle_head_le_favorite v h.native.ctx.nonnegative 0 x
        (h.native.ctx.favorites 0) C cc.le) scalar vPaid (floor 2) ?_ ?_ (floor 1)
    · intro t ht
      apply h.d_three ((Finset.erase_subset _ _).trans vs)
      rw [Finset.card_erase_of_mem ht,vc]
    · intro t ht
      exact (small_bundle_head_le_favorite v h.native.ctx.nonnegative 3 z
        (h.native.ctx.favorites 3) C cc.le t ht).trans h.d_floor
  · push Not at aHeads
    obtain ⟨t,ht,debt⟩ := aHeads
    exact higher_cap_pure_three_A_crop h.native V C (nfK z a) physical
      (vs.trans h.f_sub) vc cc.le h.k_card.le (floor 2) h.p_lt_k.le ht debt

theorem nf_paid_three_no_D_veto
    {v : Valuation} {x y z p q a t e : Good}
    (h : NoFundedData v x y z p q a) (W : Finset Good)
    (stock : ScalarStock (nfF x y z a) W ({t,e} : Finset Good))
    (te : t ≠ e) (wc : W.card = 3) (paid : v 2 y ≤ value v 2 W)
    (threshold : ∀ u ∈ ({t,e} : Finset Good), v 2 y + v 2 u ≤ value v 2 W)
    (aGuard : ∀ u ∈ ({t,e} : Finset Good), v 0 y + v 0 u ≤ v 0 x)
    (dGuard : ∀ u ∈ ({t,e} : Finset Good), v 3 y + v 3 u ≤ value v 3 (nfK z a)) :
    HasCompleteEFX v := by
  let O : Finset Good := {t,e}
  let M := insert y O
  have os : O ⊆ threeTails x y z := stock.right_subset.trans h.f_sub
  have ws : W ⊆ threeTails x y z := stock.left_subset.trans h.f_sub
  have oc : O.card = 2 := by simp [O,Finset.card_insert_of_notMem,te]
  have yNo : y ∉ O := fun hy => (threeTails_avoids (os hy)).2.1 rfl
  have floor (i : Agent) : v i y ≤ value v i M := by
    rw [value_insert v i y O yNo]
    exact le_add_of_nonneg_right (value_nonnegative v h.native.ctx.nonnegative i O)
  have aM : ∀ u ∈ M, value v 0 (M.erase u) ≤ v 0 x :=
    literal_insert_pair_heads 0 O y _ oc yNo
      (h.native.shared_pure 0 (Or.inl rfl) O os oc).le aGuard
  have dM : ∀ u ∈ M, value v 3 (M.erase u) ≤ value v 3 (nfK z a) :=
    literal_insert_pair_heads 3 O y _ oc yNo (h.d_pair os oc) dGuard
  have scalar : ScalarIsEFX v 2 W M := by
    constructor
    · intro u hu
      exact (h.c_three_heads ws wc u hu).trans (floor 2)
    · exact literal_insert_pair_heads 2 O y _ oc yNo
        ((h.native.capC O os oc).trans paid) threshold
  exact nf_scalar_choose h W M (h.complete_cut stock)
    (h.shared_three_heads 0 (Or.inl rfl) ws wc) aM scalar paid (floor 2)
    (fun u hu => (h.d_three_heads ws wc u hu).trans h.p_lt_k.le) dM (floor 1)

theorem nf_paid_three_below_K
    {v : Valuation} {x y z p q a t e : Good}
    (h : NoFundedData v x y z p q a) (W : Finset Good)
    (stock : ScalarStock (nfF x y z a) W ({t,e} : Finset Good))
    (te : t ≠ e) (wc : W.card = 3) (paid : v 2 y ≤ value v 2 W)
    (maximal : ∀ Q : Finset Good, Q ⊆ nfF x y z a → Q.card = 3 → value v 2 Q ≤ value v 2 W)
    (veto : value v 3 (nfK z a) < v 3 y + v 3 t)
    (under : value v 2 W < value v 2 (nfK z a)) : HasCompleteEFX v := by
  classical
  let V := insert e W
  let Y : Finset Good := {y,t}
  let K := nfK z a
  have tF : t ∈ nfF x y z a := stock.right_subset (by simp)
  have eF : e ∈ nfF x y z a := stock.right_subset (by simp)
  have yt : y ≠ t := (threeTails_avoids (h.f_sub tF)).2.1.symm
  have yc : Y.card = 2 := by simp [Y,Finset.card_insert_of_notMem,yt]
  have eNo : e ∉ W := Finset.disjoint_left.mp stock.disjoint.symm (by simp)
  have vc : V.card = 4 := by rw [Finset.card_insert_of_notMem eNo,wc]
  have vs : V ⊆ nfF x y z a := by
    intro u hu
    rcases Finset.mem_insert.mp hu with he | he
    · rw [he]; exact eF
    · exact stock.left_subset he
  have stockV : ScalarStock (nfF x y z a) V ({t} : Finset Good) := by
    simpa [V,Finset.erase_insert_of_ne te] using stock.transfer (show e ∈ ({t,e} : Finset Good) by simp)
  have physical0 : Complete (![{x},V,Y,K] : Agent → Finset Good) := h.complete_cut stockV
  have yValue (i : Agent) : value v i Y = v i y + v i t := value_physical_pair v i yt
  have floor (i : Agent) : v i y ≤ value v i Y := by
    rw [yValue]
    exact le_add_of_nonneg_right (h.native.ctx.nonnegative i t)
  have yD : value v 3 K < value v 3 Y := by rwa [yValue]
  have dPaid : value v 3 ({p,q} : Finset Good) ≤ value v 3 Y := h.p_lt_k.le.trans yD.le
  have dFloor : v 3 z ≤ value v 3 Y := h.d_floor.trans yD.le
  have vFloor : v 2 y ≤ value v 2 V := paid.trans
    (nf_value_mono h.native.ctx.nonnegative 2 (Finset.subset_insert _ _))
  by_cases bLow : value v 1 V < v 1 y
  · by_cases aHeads : ∀ u ∈ V, value v 0 (V.erase u) ≤ v 0 x
    · have physical : Complete (![{x},Y,V,K] : Agent → Finset Good) := by
        apply complete_permute_packets physical0 (Equiv.swap (1 : Agent) 2)
        intro i
        fin_cases i <;> rfl
      apply finish_three_packets h.native.ctx.nonnegative Y V K physical
        (small_bundle_head_le_favorite v h.native.ctx.nonnegative 0 x
          (h.native.ctx.favorites 0) Y yc.le) aHeads h.a_k_heads
        (fun u hu => (value_erase_le v h.native.ctx.nonnegative 1 V u hu).trans
          (bLow.le.trans (floor 1)))
        (fun u hu => (h.b_k_heads u hu).trans (floor 1)) ?_ ?_ ?_ ?_
      · intro u hu
        exact (small_bundle_head_le_favorite v h.native.ctx.nonnegative 2 y
          (h.native.ctx.favorites 2) Y yc.le u hu).trans vFloor
      · intro u hu
        exact (small_bundle_head_le_favorite v h.native.ctx.nonnegative 2 y
          (h.native.ctx.favorites 2) K h.k_card.le u hu).trans vFloor
      · intro u hu
        exact (small_bundle_head_le_favorite v h.native.ctx.nonnegative 3 z
          (h.native.ctx.favorites 3) Y yc.le u hu).trans h.d_floor
      · intro u hu
        apply h.d_three ((Finset.erase_subset _ _).trans vs)
        rw [Finset.card_erase_of_mem hu,vc]
    · push Not at aHeads
      obtain ⟨u,hu,debt⟩ := aHeads
      exact higher_cap_pure_three_A_crop h.native V Y K physical0 (vs.trans h.f_sub)
        vc yc.le h.k_card.le (floor 2) h.p_lt_k.le hu debt
  · have bPaid : v 1 y ≤ value v 1 V := le_of_not_gt bLow
    have physical : Complete (![{x},V,K,Y] : Agent → Finset Good) := by
      apply complete_permute_packets physical0 (Equiv.swap (2 : Agent) 3)
      intro i
      fin_cases i <;> rfl
    by_cases aHeads : ∀ u ∈ V, value v 0 (V.erase u) ≤ v 0 x
    · have bY : ∀ u ∈ Y, value v 1 (Y.erase u) ≤ value v 1 V := by
        apply literal_small_packet_head_from_atom_caps h.native.ctx.nonnegative 1 Y _
          yc.le (value_nonnegative v h.native.ctx.nonnegative 1 V)
        intro u hu
        rcases Finset.mem_insert.mp hu with he | he
        · rw [he]; exact bPaid
        · rw [Finset.mem_singleton.mp he]
          exact (h.native.ctx.pure_ceiling t (h.f_sub tF)).trans bPaid
      apply finish_three_packets h.native.ctx.nonnegative V K Y physical aHeads h.a_k_heads
        (small_bundle_head_le_favorite v h.native.ctx.nonnegative 0 x
          (h.native.ctx.favorites 0) Y yc.le)
        (fun u hu => (h.b_k_heads u hu).trans bPaid) bY ?_ ?_ ?_ ?_
      · intro u hu
        apply (maximal _ ((Finset.erase_subset _ _).trans vs) ?_).trans under.le
        rw [Finset.card_erase_of_mem hu,vc]
      · intro u hu
        exact (small_bundle_head_le_favorite v h.native.ctx.nonnegative 2 y
          (h.native.ctx.favorites 2) Y yc.le u hu).trans h.c_floor
      · intro u hu
        apply (h.d_three ((Finset.erase_subset _ _).trans vs) ?_).trans yD.le
        rw [Finset.card_erase_of_mem hu,vc]
      · intro u hu
        exact (small_bundle_head_le_favorite v h.native.ctx.nonnegative 3 z
          (h.native.ctx.favorites 3) K h.k_card.le u hu).trans dFloor
    · push Not at aHeads
      obtain ⟨u,hu,debt⟩ := aHeads
      exact higher_cap_pure_three_A_crop h.native V K Y physical (vs.trans h.f_sub)
        vc h.k_card.le yc.le h.c_floor dPaid hu debt

end Pro211HigherCap
