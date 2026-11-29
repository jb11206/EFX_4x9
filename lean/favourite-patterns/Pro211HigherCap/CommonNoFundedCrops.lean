import Pro211HigherCap.CommonNoFundedCore

/-! Physical crops for the common-maxima no-funded proof. All source
uses literal deletions and the checkpoint's original valuation types. -/

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

theorem nf_mixed_A_crop
    {v : Valuation} {x y z p q a t e : Good}
    (h : NoFundedData v x y z p q a) (W : Finset Good)
    (stock : ScalarStock (nfF x y z a) W ({t,e} : Finset Good))
    (te : t ≠ e) (wc : W.card = 3) (paid : v 2 y ≤ value v 2 W)
    (debt : v 0 x ≤ v 0 y + v 0 t) : HasCompleteEFX v := by
  classical
  let M := insert y ({t,e} : Finset Good)
  have tF : t ∈ nfF x y z a := stock.right_subset (by simp)
  have eF : e ∈ nfF x y z a := stock.right_subset (by simp)
  have tL := h.f_sub tF
  have eL := h.f_sub eF
  have yt : y ≠ t := (threeTails_avoids tL).2.1.symm
  have ye : y ≠ e := (threeTails_avoids eL).2.1.symm
  have tx : t ≠ x := (threeTails_avoids tL).1
  have xe : x ≠ e := (threeTails_avoids eL).1.symm
  have xNoM : x ∉ M := by
    simp [M,h.native.ctx.xy,tx.symm,xe]
  have old : Complete (![{x},M,W,nfK z a] : Agent → Finset Good) := by
    apply complete_permute_packets (h.complete_cut stock) (Equiv.swap (1 : Agent) 2)
    intro i
    fin_cases i <;> rfl
  have oldStock : ScalarStock (insert x M) ({x} : Finset Good) M :=
    ⟨Finset.disjoint_singleton_left.mpr xNoM,by simp⟩
  have newStock : ScalarStock (insert x M) ({y,t} : Finset Good) ({x,e} : Finset Good) := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro u hu hv
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl
      · exact hv.elim h.native.ctx.xy.symm ye
      · exact hv.elim tx te
    · ext u
      simp only [M,Finset.mem_insert,Finset.mem_singleton,Finset.mem_union]
      tauto
  have physical : Complete (![{y,t},{x,e},W,nfK z a] : Agent → Finset Good) :=
    complete_recut_first_two old oldStock newStock
  apply nf_finish_pure_three h.native
    (![{y,t},{x,e},W,nfK z a] : Agent → Finset Good) physical 2
  · intro j hj
    fin_cases j
    · simp [Finset.card_insert_of_notMem,yt]
    · simp [Finset.card_insert_of_notMem,xe]
    · exact (hj rfl).elim
    · exact h.k_card.le
  · intro i
    fin_cases i
    · change v 0 x ≤ value v 0 {y,t}
      simpa only [value_physical_pair v 0 yt] using debt
    · change v 1 x ≤ value v 1 {x,e}
      rw [value_physical_pair v 1 xe]
      exact le_add_of_nonneg_right (h.native.ctx.nonnegative 1 e)
    · exact paid
    · exact h.d_floor
  · exact stock.left_subset.trans h.f_sub
  · exact wc
  · exact h.p_lt_k.le

theorem nf_B_pure_three_crop
    {v : Valuation} {x y z p q t : Good}
    (h : HigherCapNative v x y z p q) (Q C D : Finset Good)
    (physical : Complete (![{x},Q,C,D] : Agent → Finset Good))
    (qSub : Q ⊆ threeTails x y z) (qCard : Q.card = 4)
    (cSmall : C.card ≤ 2) (dSmall : D.card ≤ 2)
    (cFloor : v 2 y ≤ value v 2 C)
    (dPaid : value v 3 ({p,q} : Finset Good) ≤ value v 3 D)
    (ht : t ∈ Q) (paid : v 1 x ≤ value v 1 (Q.erase t)) :
    HasCompleteEFX v := by
  classical
  let A : Finset Good := {x,t}
  let B := Q.erase t
  have xNo : x ∉ Q := fun hx => (threeTails_avoids (qSub hx)).1 rfl
  have xt : x ≠ t := (threeTails_avoids (qSub ht)).1.symm
  have old : ScalarStock (insert x Q) ({x} : Finset Good) Q :=
    ⟨Finset.disjoint_singleton_left.mpr xNo,by simp⟩
  have recut : ScalarStock (insert x Q) A B := by
    simpa only [Finset.pair_comm t x] using old.transfer ht
  have complete : Complete (![A,B,C,D] : Agent → Finset Good) :=
    complete_recut_first_two physical old recut
  apply nf_finish_pure_three h (![A,B,C,D] : Agent → Finset Good) complete 1
  · intro j hj
    fin_cases j
    · simp [A,Finset.card_insert_of_notMem,xt]
    · exact (hj rfl).elim
    · exact cSmall
    · exact dSmall
  · intro i
    fin_cases i
    · change v 0 x ≤ value v 0 {x,t}
      rw [value_physical_pair v 0 xt]
      exact le_add_of_nonneg_right (h.ctx.nonnegative 0 t)
    · exact paid
    · exact cFloor
    · exact h.paidD.le.trans dPaid
  · exact (Finset.erase_subset _ _).trans qSub
  · change (Q.erase t).card = 3
    rw [Finset.card_erase_of_mem ht,qCard]
  · exact dPaid

theorem nf_complete_augmented
    {v : Valuation} {x y z p q a m n : Good}
    (h : NoFundedData v x y z p q a) (W : Finset Good)
    (stock : ScalarStock (nfF x y z a) W ({m,n} : Finset Good))
    (wc : W.card = 3) (mn : m ≠ n) :
    Complete (![{x},W,{y,m},insert z ({a,n} : Finset Good)] : Agent → Finset Good) := by
  classical
  have mF : m ∈ nfF x y z a := stock.right_subset (by simp)
  have nF : n ∈ nfF x y z a := stock.right_subset (by simp)
  have mL := h.f_sub mF
  have nL := h.f_sub nF
  have ma : m ≠ a := (Finset.mem_erase.mp mF).1
  have na : n ≠ a := (Finset.mem_erase.mp nF).1
  have wSub : W ⊆ threeTails x y z := stock.left_subset.trans h.f_sub
  have mNoW : m ∉ W := Finset.disjoint_left.mp stock.disjoint.symm (by simp)
  have nNoW : n ∉ W := Finset.disjoint_left.mp stock.disjoint.symm (by simp)
  have aNoW : a ∉ W := fun ha => h.a_not_f (stock.left_subset ha)
  have subAN : ({a,n} : Finset Good) ⊆ threeTails x y z := by
    intro t ht
    rcases Finset.mem_insert.mp ht with he | he
    · rw [he]; exact h.a_pure
    · rw [Finset.mem_singleton.mp he]; exact nL
  have disWM : Disjoint W ({m} : Finset Good) :=
    (Finset.disjoint_singleton_left.mpr mNoW).symm
  have disWAN : Disjoint W ({a,n} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro t ht hu
    rcases Finset.mem_insert.mp hu with he | he
    · exact aNoW (he ▸ ht)
    · exact nNoW ((Finset.mem_singleton.mp he) ▸ ht)
  have disMAN : Disjoint ({m} : Finset Good) ({a,n} : Finset Good) := by
    simp [ma,mn]
  apply complete_three_anchor_layout h.native.ctx.xy h.native.ctx.xz h.native.ctx.yz
    W ({m} : Finset Good) ({a,n} : Finset Good) wSub
    (Finset.singleton_subset_iff.mpr mL) subAN disWM disWAN disMAN
  rw [wc]
  simp [Finset.card_insert_of_notMem,na.symm]

theorem nf_augmented_ge
    {v : Valuation} {x y z p q a n : Good}
    (h : NoFundedData v x y z p q a) (i : Agent) :
    value v i (nfK z a) ≤ value v i (insert z ({a,n} : Finset Good)) := by
  apply nf_value_mono h.native.ctx.nonnegative i
  intro t ht
  rcases Finset.mem_insert.mp ht with he | he
  · rw [he]; simp
  · rw [Finset.mem_singleton.mp he]; simp

theorem nf_augmented_heads
    {v : Valuation} {x y z p q a n : Good}
    (h : NoFundedData v x y z p q a) (i : Agent) (hn : n ∈ nfF x y z a)
    (b : ℝ) (pure : value v i ({a,n} : Finset Good) ≤ b)
    (old : value v i (nfK z a) ≤ b) (mixed : v i z + v i n ≤ b) :
    ∀ t ∈ insert z ({a,n} : Finset Good),
      value v i ((insert z ({a,n} : Finset Good)).erase t) ≤ b := by
  have an : a ≠ n := (Finset.mem_erase.mp hn).1.symm
  have zn : z ≠ n := (threeTails_avoids (h.f_sub hn)).2.2.symm
  apply literal_insert_pair_heads i ({a,n} : Finset Good) z b
    (by simp [Finset.card_insert_of_notMem,an]) (by simp [h.za,zn]) pure
  intro t ht
  rcases Finset.mem_insert.mp ht with he | he
  · rw [he]
    rwa [h.k_value] at old
  · rw [Finset.mem_singleton.mp he]
    exact mixed

end Pro211HigherCap
