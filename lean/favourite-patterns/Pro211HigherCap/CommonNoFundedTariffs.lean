import Pro211HigherCap.CommonNoFundedPaidThree

/-! The corrected C-paid-triple tariff router. Both omitted goods may be
native. The W-dearer recut uses its actual C mixed-head test and, if that
test fails, the C-dearer physical omission. -/

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

theorem nf_paid_three_above_K
    {v : Valuation} {x y z p q a t e : Good}
    (h : NoFundedData v x y z p q a) (W : Finset Good)
    (stock : ScalarStock (nfF x y z a) W ({t,e} : Finset Good))
    (te : t ≠ e) (wc : W.card = 3) (paid : v 2 y ≤ value v 2 W)
    (threshold : ∀ u ∈ ({t,e} : Finset Good), v 2 y + v 2 u ≤ value v 2 W)
    (aGuard : ∀ u ∈ ({t,e} : Finset Good), v 0 y + v 0 u ≤ v 0 x)
    (veto : value v 3 (nfK z a) < v 3 y + v 3 t)
    (high : value v 2 (nfK z a) ≤ value v 2 W) : HasCompleteEFX v := by
  classical
  let O : Finset Good := {t,e}
  let M := insert y O
  let K := nfK z a
  have osF : O ⊆ nfF x y z a := stock.right_subset
  have os : O ⊆ threeTails x y z := osF.trans h.f_sub
  have ws : W ⊆ threeTails x y z := stock.left_subset.trans h.f_sub
  have oc : O.card = 2 := by simp [O,Finset.card_insert_of_notMem,te]
  have yNo : y ∉ O := fun hy => (threeTails_avoids (os hy)).2.1 rfl
  have mValue (i : Agent) : value v i M = v i y + (v i t + v i e) := by
    rw [value_insert v i y O yNo,value_physical_pair v i te]
  have dPM : value v 3 ({p,q} : Finset Good) ≤ value v 3 M := by
    rw [mValue]
    linarith [h.p_lt_k,h.native.ctx.nonnegative 3 e]
  have dFloorM : v 3 z ≤ value v 3 M := h.native.paidD.le.trans dPM
  have aW := h.shared_three_heads 0 (Or.inl rfl) ws wc
  have aM : ∀ u ∈ M, value v 0 (M.erase u) ≤ v 0 x :=
    literal_insert_pair_heads 0 O y _ oc yNo
      (h.native.shared_pure 0 (Or.inl rfl) O os oc).le aGuard
  have cM : ∀ u ∈ M, value v 2 (M.erase u) ≤ value v 2 W :=
    literal_insert_pair_heads 2 O y _ oc yNo
      ((h.native.capC O os oc).trans paid) threshold
  have bM (b : ℝ) (mixed : ∀ u ∈ O, v 1 y + v 1 u ≤ b) :
      ∀ u ∈ M, value v 1 (M.erase u) ≤ b := by
    apply literal_insert_pair_heads 1 O y b oc yNo ?_ mixed
    rw [value_physical_pair v 1 te]
    have tCeil := h.native.ctx.pure_ceiling t (os (by simp [O]))
    have ePaid := mixed e (by simp [O])
    linarith
  have physical0 : Complete (![{x},W,M,K] : Agent → Finset Good) := h.complete_cut stock
  have pureAN (n : Good) (hn : n ∈ O) :
      ({a,n} : Finset Good) ⊆ threeTails x y z := by
    intro u hu
    rcases Finset.mem_insert.mp hu with he | he
    · rw [he]; exact h.a_pure
    · rw [Finset.mem_singleton.mp he]; exact os hn
  have cardAN (n : Good) (hn : n ∈ O) : ({a,n} : Finset Good).card = 2 := by
    have an : a ≠ n := (Finset.mem_erase.mp (osF hn)).1.symm
    simp [Finset.card_insert_of_notMem,an]
  have aAug (n : Good) (hn : n ∈ O) :
      ∀ u ∈ insert z ({a,n} : Finset Good),
        value v 0 ((insert z ({a,n} : Finset Good)).erase u) ≤ v 0 x := by
    apply nf_augmented_heads h 0 (osF hn) (v 0 x)
      (h.native.shared_pure 0 (Or.inl rfl) _ (pureAN n hn) (cardAN n hn)).le ?_ ?_
    · rw [h.k_value]
      exact (h.native.shared_outside_z 0 (Or.inl rfl) a h.a_mem).le
    · linarith [aGuard n hn,h.native.a_order]
  obtain ⟨j,d,orderEq,jd,jmax⟩ := nf_order_pair v 1 t e te
  have jO : j ∈ O := by rw [show O = {j,d} from orderEq]; simp
  have dO : d ∈ O := by rw [show O = {j,d} from orderEq]; simp
  let J := v 1 y + v 1 j
  have jFloor : v 1 y ≤ J := le_add_of_nonneg_right (h.native.ctx.nonnegative 1 j)
  have jMixed : ∀ u ∈ O, v 1 y + v 1 u ≤ J := by
    intro u hu
    exact add_le_add_right (jmax u hu) (v 1 y)
  by_cases budget : J ≤ max (value v 1 K) (value v 1 W)
  · rcases le_total (value v 1 W) (value v 1 K) with wk | kw
    · have jk : J ≤ value v 1 K := by simpa only [max_eq_left wk] using budget
      have physical : Complete (![{x},K,W,M] : Agent → Finset Good) := by
        apply complete_permute_packets physical0
          ((Equiv.swap (1 : Agent) 3).trans (Equiv.swap (1 : Agent) 2))
        intro i
        fin_cases i <;> rfl
      exact finish_three_packets h.native.ctx.nonnegative K W M physical h.a_k_heads aW aM
        (fun u hu => (value_erase_le v h.native.ctx.nonnegative 1 W u hu).trans wk)
        (bM _ (fun u hu => (jMixed u hu).trans jk))
        (fun u hu => (small_bundle_head_le_favorite v h.native.ctx.nonnegative 2 y
          (h.native.ctx.favorites 2) K h.k_card.le u hu).trans paid) cM
        (fun u hu => (small_bundle_head_le_favorite v h.native.ctx.nonnegative 3 z
          (h.native.ctx.favorites 3) K h.k_card.le u hu).trans dFloorM)
        (fun u hu => (h.d_three_heads ws wc u hu).trans dPM)
    · have jw : J ≤ value v 1 W := by simpa only [max_eq_right kw] using budget
      have bFloor : v 1 y ≤ value v 1 W := jFloor.trans jw
      have bMixed : ∀ u ∈ O, v 1 y + v 1 u ≤ value v 1 W :=
        fun u hu => (jMixed u hu).trans jw
      by_cases cCap : ∀ u ∈ O, v 2 y + v 2 u ≤ value v 2 K
      · have cMK : ∀ u ∈ M, value v 2 (M.erase u) ≤ value v 2 K :=
          literal_insert_pair_heads 2 O y _ oc yNo
            ((h.native.capC O os oc).trans h.c_floor) cCap
        have physical : Complete (![{x},W,K,M] : Agent → Finset Good) := by
          apply complete_permute_packets physical0 (Equiv.swap (2 : Agent) 3)
          intro i
          fin_cases i <;> rfl
        exact finish_three_packets h.native.ctx.nonnegative W K M physical aW h.a_k_heads aM
          (fun u hu => (h.b_k_heads u hu).trans bFloor) (bM _ bMixed)
          (fun u hu => (h.c_three_heads ws wc u hu).trans h.c_floor) cMK
          (fun u hu => (h.d_three_heads ws wc u hu).trans dPM)
          (fun u hu => (small_bundle_head_le_favorite v h.native.ctx.nonnegative 3 z
            (h.native.ctx.favorites 3) K h.k_card.le u hu).trans dFloorM)
      · obtain ⟨m,n,cEq,mn,cmax⟩ := nf_order_pair v 2 t e te
        have mO : m ∈ O := by rw [show O = {m,n} from cEq]; simp
        have nO : n ∈ O := by rw [show O = {m,n} from cEq]; simp
        have stockMN : ScalarStock (nfF x y z a) W ({m,n} : Finset Good) := by
          simpa only [cEq] using stock
        let C : Finset Good := {y,m}
        let D := insert z ({a,n} : Finset Good)
        have ym : y ≠ m := (threeTails_avoids (os mO)).2.1.symm
        have cc : C.card = 2 := by simp [C,Finset.card_insert_of_notMem,ym]
        have cValue (i : Agent) : value v i C = v i y + v i m := value_physical_pair v i ym
        have cFloor : v 2 y ≤ value v 2 C := by
          rw [cValue]
          exact le_add_of_nonneg_right (h.native.ctx.nonnegative 2 m)
        have cK : value v 2 K ≤ value v 2 C := by
          rw [cValue]
          by_contra! under
          apply cCap
          intro u hu
          exact (add_le_add_right (cmax u hu) (v 2 y)).trans under.le
        have dK : value v 3 K ≤ value v 3 D := nf_augmented_ge h 3
        have dFloor : v 3 z ≤ value v 3 D := h.d_floor.trans dK
        have physical : Complete (![{x},W,C,D] : Agent → Finset Good) :=
          nf_complete_augmented h W stockMN wc mn
        have bC : ∀ u ∈ C, value v 1 (C.erase u) ≤ value v 1 W := by
          apply literal_small_packet_head_from_atom_caps h.native.ctx.nonnegative 1 C _
            cc.le (value_nonnegative v h.native.ctx.nonnegative 1 W)
          intro u hu
          rcases Finset.mem_insert.mp hu with he | he
          · rw [he]; exact bFloor
          · rw [Finset.mem_singleton.mp he]
            exact (h.native.ctx.pure_ceiling m (os mO)).trans bFloor
        have bD : ∀ u ∈ D, value v 1 (D.erase u) ≤ value v 1 W := by
          apply nf_augmented_heads h 1 (osF nO) _ ?_ kw ?_
          · rw [value_physical_pair v 1 ((Finset.mem_erase.mp (osF nO)).1.symm)]
            linarith [h.native.ctx.pure_ceiling a h.a_pure,bMixed n nO]
          · linarith [h.native.ctx.anchor_order,bMixed n nO]
        have cD : ∀ u ∈ D, value v 2 (D.erase u) ≤ value v 2 C := by
          apply nf_augmented_heads h 2 (osF nO) _
            ((h.native.capC _ (pureAN n nO) (cardAN n nO)).trans cFloor) cK ?_
          rw [cValue]
          exact add_le_add (h.native.ctx.favorites 2 z) (cmax n nO)
        exact finish_three_packets h.native.ctx.nonnegative W C D physical aW
          (small_bundle_head_le_favorite v h.native.ctx.nonnegative 0 x
            (h.native.ctx.favorites 0) C cc.le) (aAug n nO) bC bD
          (fun u hu => (h.c_three_heads ws wc u hu).trans cFloor) cD
          (fun u hu => (h.d_three_heads ws wc u hu).trans (h.p_lt_k.le.trans dK))
          (fun u hu => (small_bundle_head_le_favorite v h.native.ctx.nonnegative 3 z
            (h.native.ctx.favorites 3) C cc.le u hu).trans dFloor)
  · have below : max (value v 1 K) (value v 1 W) < J := lt_of_not_ge budget
    have kLow : value v 1 K ≤ J := (le_max_left _ _).trans below.le
    have wLow : value v 1 W ≤ J := (le_max_right _ _).trans below.le
    have stockJD : ScalarStock (nfF x y z a) W ({j,d} : Finset Good) := by
      simpa only [orderEq] using stock
    let B : Finset Good := {y,j}
    let D := insert z ({a,d} : Finset Good)
    have yj : y ≠ j := (threeTails_avoids (os jO)).2.1.symm
    have bc : B.card = 2 := by simp [B,Finset.card_insert_of_notMem,yj]
    have bValue : value v 1 B = J := value_physical_pair v 1 yj
    have dK : value v 3 K ≤ value v 3 D := nf_augmented_ge h 3
    have dFloor : v 3 z ≤ value v 3 D := h.d_floor.trans dK
    have physical0' : Complete (![{x},W,B,D] : Agent → Finset Good) :=
      nf_complete_augmented h W stockJD wc jd
    have physical : Complete (![{x},B,W,D] : Agent → Finset Good) := by
      apply complete_permute_packets physical0' (Equiv.swap (1 : Agent) 2)
      intro i
      fin_cases i <;> rfl
    have bD : ∀ u ∈ D, value v 1 (D.erase u) ≤ value v 1 B := by
      apply nf_augmented_heads h 1 (osF dO) _ ?_ ?_ ?_
      · rw [value_physical_pair v 1 ((Finset.mem_erase.mp (osF dO)).1.symm),bValue]
        exact add_le_add (h.native.ctx.pure_ceiling a h.a_pure) (jmax d dO)
      · rwa [bValue]
      · rw [bValue]
        exact add_le_add h.native.ctx.anchor_order (jmax d dO)
    have cD : ∀ u ∈ D, value v 2 (D.erase u) ≤ value v 2 W := by
      apply nf_augmented_heads h 2 (osF dO) _
        ((h.native.capC _ (pureAN d dO) (cardAN d dO)).trans paid) high ?_
      have zy : v 2 z ≤ v 2 y := h.native.ctx.favorites 2 z
      exact (add_le_add_left zy (v 2 d)).trans (threshold d dO)
    exact finish_three_packets h.native.ctx.nonnegative B W D physical
      (small_bundle_head_le_favorite v h.native.ctx.nonnegative 0 x
        (h.native.ctx.favorites 0) B bc.le) aW (aAug d dO)
      (fun u hu => (value_erase_le v h.native.ctx.nonnegative 1 W u hu).trans
        (by rwa [bValue])) bD
      (fun u hu => (small_bundle_head_le_favorite v h.native.ctx.nonnegative 2 y
        (h.native.ctx.favorites 2) B bc.le u hu).trans paid) cD
      (fun u hu => (small_bundle_head_le_favorite v h.native.ctx.nonnegative 3 z
        (h.native.ctx.favorites 3) B bc.le u hu).trans dFloor)
      (fun u hu => (h.d_three_heads ws wc u hu).trans (h.p_lt_k.le.trans dK))

end Pro211HigherCap
