import Pro211HigherCap.CommonNoFundedCrops

/-! Complete no-paid-C-triple sectors: a paid quartet, or no paid quartet.
The five-good branch retains actual zero-valued physical deletions. -/

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

theorem nf_paid_quartet_without_triple
    {v : Valuation} {x y z p q a : Good}
    (h : NoFundedData v x y z p q a)
    (noThree : ∀ T : Finset Good, T ⊆ nfF x y z a → T.card = 3 → value v 2 T < v 2 y)
    (V : Finset Good) (sub : V ⊆ nfF x y z a) (vc : V.card = 4)
    (paid : v 2 y ≤ value v 2 V) : HasCompleteEFX v := by
  classical
  have rc : ((nfF x y z a) \ V).card = 1 := by
    rw [Finset.card_sdiff_of_subset sub,h.f_card,vc]
  obtain ⟨e,he⟩ := Finset.card_eq_one.mp rc
  have eF : e ∈ nfF x y z a :=
    (Finset.mem_sdiff.mp (show e ∈ (nfF x y z a) \ V by rw [he]; simp)).1
  have ye : y ≠ e := (threeTails_avoids (h.f_sub eF)).2.1.symm
  have stock : ScalarStock (nfF x y z a) V ({e} : Finset Good) := by
    simpa only [he] using nf_remainder_stock (nfF x y z a) V sub
  let C : Finset Good := {y,e}
  have cCard : C.card = 2 := by simp [C,Finset.card_insert_of_notMem,ye]
  have floor (i : Agent) : v i y ≤ value v i C := by
    rw [value_physical_pair v i ye]
    exact le_add_of_nonneg_right (h.native.ctx.nonnegative i e)
  have physical : Complete (![{x},V,C,nfK z a] : Agent → Finset Good) := h.complete_cut stock
  by_cases aHeads : ∀ t ∈ V, value v 0 (V.erase t) ≤ v 0 x
  · apply nf_scalar_choose h V C physical aHeads
      (small_bundle_head_le_favorite v h.native.ctx.nonnegative 0 x
        (h.native.ctx.favorites 0) C cCard.le) ?_ paid (floor 2) ?_ ?_ (floor 1)
    · constructor
      · intro t ht
        have three : (V.erase t).card = 3 := by rw [Finset.card_erase_of_mem ht,vc]
        exact (noThree _ ((Finset.erase_subset _ _).trans sub) three).le.trans (floor 2)
      · intro t ht
        exact (small_bundle_head_le_favorite v h.native.ctx.nonnegative 2 y
          (h.native.ctx.favorites 2) C cCard.le t ht).trans paid
    · intro t ht
      apply h.d_three ((Finset.erase_subset _ _).trans sub)
      rw [Finset.card_erase_of_mem ht,vc]
    · intro t ht
      exact (small_bundle_head_le_favorite v h.native.ctx.nonnegative 3 z
        (h.native.ctx.favorites 3) C cCard.le t ht).trans h.d_floor
  · push Not at aHeads
    obtain ⟨t,ht,debt⟩ := aHeads
    exact higher_cap_pure_three_A_crop h.native V C (nfK z a) physical
      (sub.trans h.f_sub) vc cCard.le h.k_card.le (floor 2) h.p_lt_k.le ht debt

/-- Spend A's actual four-head of the five-good stock; a remaining B
three-head veto is spent as a paid pure B triple. -/
theorem nf_five_A_crop
    {v : Valuation} {x y z p q a t : Good}
    (h : NoFundedData v x y z p q a)
    (noThree : ∀ T : Finset Good, T ⊆ nfF x y z a → T.card = 3 → value v 2 T < v 2 y)
    (ht : t ∈ nfF x y z a)
    (debt : v 0 x < value v 0 ((nfF x y z a).erase t)) :
    HasCompleteEFX v := by
  classical
  let F := nfF x y z a
  let U := F.erase t
  let B : Finset Good := {x,t}
  let C : Finset Good := {y,t}
  have tL : t ∈ threeTails x y z := h.f_sub ht
  have xt : x ≠ t := (threeTails_avoids tL).1.symm
  have yt : y ≠ t := (threeTails_avoids tL).2.1.symm
  have uc : U.card = 4 := by rw [Finset.card_erase_of_mem ht,h.f_card]
  have uF : U ⊆ F := Finset.erase_subset _ _
  have uL : U ⊆ threeTails x y z := uF.trans h.f_sub
  have bc : B.card = 2 := by simp [B,Finset.card_insert_of_notMem,xt]
  have cc : C.card = 2 := by simp [C,Finset.card_insert_of_notMem,yt]
  have bValue : value v 1 B = v 1 x + v 1 t := value_physical_pair v 1 xt
  have cFloor : v 2 y ≤ value v 2 C := by
    rw [value_physical_pair v 2 yt]
    exact le_add_of_nonneg_right (h.native.ctx.nonnegative 2 t)
  by_cases bHeads : ∀ u ∈ U, value v 1 (U.erase u) ≤ value v 1 B
  · have xNoF : x ∉ F := fun hx => (threeTails_avoids (h.f_sub hx)).1 rfl
    have oldStock : ScalarStock (insert x F) ({x} : Finset Good) F :=
      ⟨Finset.disjoint_singleton_left.mpr xNoF,by simp⟩
    have newStock : ScalarStock (insert x F) B U := by
      simpa only [Finset.pair_comm t x] using oldStock.transfer ht
    have stock0 : Complete (![B,U,{y},nfK z a] : Agent → Finset Good) :=
      complete_recut_first_two h.complete_bare_y oldStock newStock
    have physical : Complete (![U,B,{y},nfK z a] : Agent → Finset Good) := by
      apply complete_permute_packets stock0 (Equiv.swap (0 : Agent) 1)
      intro i
      fin_cases i <;> rfl
    apply higher_cap_finish_one_wide h.native.ctx
      (![U,B,{y},nfK z a] : Agent → Finset Good) physical 0
    · intro j hj
      fin_cases j
      · exact (hj rfl).elim
      · exact bc.le
      · simp
      · exact h.k_card.le
    · intro i
      fin_cases i
      · exact debt.le
      · change v 1 x ≤ value v 1 B
        rw [bValue]
        exact le_add_of_nonneg_right (h.native.ctx.nonnegative 1 t)
      · simp [value]
      · exact h.d_floor
    · intro i hi u hu
      change u ∈ U at hu
      have sub : U.erase u ⊆ F := (Finset.erase_subset _ _).trans uF
      have three : (U.erase u).card = 3 := by rw [Finset.card_erase_of_mem hu,uc]
      fin_cases i
      · exact (hi rfl).elim
      · exact bHeads u hu
      · simpa [value] using (noThree _ sub three).le
      · exact h.d_three sub three
  · push Not at bHeads
    obtain ⟨u,hu,expensive⟩ := bHeads
    have physical : Complete (![{x},U,C,nfK z a] : Agent → Finset Good) :=
      h.complete_cut (nf_erase_stock F ht)
    have paid : v 1 x ≤ value v 1 (U.erase u) := by
      rw [bValue] at expensive
      linarith [h.native.ctx.nonnegative 1 t]
    exact nf_B_pure_three_crop h.native U C (nfK z a) physical uL uc
      cc.le h.k_card.le cFloor h.p_lt_k.le hu paid

theorem nf_no_paid_quartet
    {v : Valuation} {x y z p q a : Good}
    (h : NoFundedData v x y z p q a)
    (noThree : ∀ T : Finset Good, T ⊆ nfF x y z a → T.card = 3 → value v 2 T < v 2 y)
    (noFour : ∀ T : Finset Good, T ⊆ nfF x y z a → T.card = 4 → value v 2 T < v 2 y) :
    HasCompleteEFX v := by
  classical
  let F := nfF x y z a
  let K := nfK z a
  have fFloor : v 3 z ≤ value v 3 F := h.native.paidD.le.trans
    (nf_value_mono h.native.ctx.nonnegative 3 h.p_sub_f)
  have cF : ∀ t ∈ F, value v 2 (F.erase t) ≤ v 2 y := by
    intro t ht
    apply (noFour _ (Finset.erase_subset _ _) ?_).le
    rw [Finset.card_erase_of_mem ht,h.f_card]
  have emptyHead (i : Agent) (b : ℝ) (hb : 0 ≤ b) :
      ∀ t ∈ ({y} : Finset Good), value v i (({y} : Finset Good).erase t) ≤ b := by
    intro t ht
    have te : t = y := Finset.mem_singleton.mp ht
    subst t
    simpa [value] using hb
  by_cases aHeads : ∀ t ∈ F, value v 0 (F.erase t) ≤ v 0 x
  · by_cases bHeads : ∀ t ∈ F, value v 1 (F.erase t) ≤ value v 1 K
    · have physical : Complete (![{x},K,{y},F] : Agent → Finset Good) := by
        apply complete_permute_packets h.complete_bare_y (Equiv.swap (1 : Agent) 3)
        intro i
        fin_cases i <;> rfl
      exact finish_three_packets h.native.ctx.nonnegative K {y} F physical h.a_k_heads
        (emptyHead 0 _ (h.native.ctx.nonnegative 0 x)) aHeads
        (emptyHead 1 _ (value_nonnegative v h.native.ctx.nonnegative 1 K)) bHeads
        (fun t ht => by
          simpa [value] using (small_bundle_head_le_favorite v h.native.ctx.nonnegative 2 y
            (h.native.ctx.favorites 2) K h.k_card.le t ht))
        (fun t ht => by simpa [value] using cF t ht)
        (fun t ht => (small_bundle_head_le_favorite v h.native.ctx.nonnegative 3 z
          (h.native.ctx.favorites 3) K h.k_card.le t ht).trans fFloor)
        (emptyHead 3 _ (value_nonnegative v h.native.ctx.nonnegative 3 F))
    · let headPrices : Valuation := fun _ t => value v 1 (F.erase t)
      obtain ⟨t,first⟩ := exists_firstMax headPrices 1 F
        (Finset.card_pos.mp (by rw [h.f_card]; decide))
      have ht : t ∈ F := first.mem
      let W := F.erase t
      have wc : W.card = 4 := by rw [Finset.card_erase_of_mem ht,h.f_card]
      have ws : W ⊆ F := Finset.erase_subset _ _
      by_cases bPaid : v 1 y ≤ value v 1 W
      · let C : Finset Good := {y,t}
        have yt : y ≠ t := (threeTails_avoids (h.f_sub ht)).2.1.symm
        have cc : C.card = 2 := by simp [C,Finset.card_insert_of_notMem,yt]
        have cFloor : v 2 y ≤ value v 2 C := by
          rw [value_physical_pair v 2 yt]
          exact le_add_of_nonneg_right (h.native.ctx.nonnegative 2 t)
        have physical : Complete (![{x},W,C,K] : Agent → Finset Good) :=
          h.complete_cut (nf_erase_stock F ht)
        have aW : ∀ u ∈ W, value v 0 (W.erase u) ≤ v 0 x :=
          fun u hu => (value_erase_le v h.native.ctx.nonnegative 0 W u hu).trans (aHeads t ht)
        have bC : ∀ u ∈ C, value v 1 (C.erase u) ≤ value v 1 W := by
          apply literal_small_packet_head_from_atom_caps h.native.ctx.nonnegative 1 C _
            cc.le (value_nonnegative v h.native.ctx.nonnegative 1 W)
          intro u hu
          rcases Finset.mem_insert.mp hu with he | he
          · rw [he]; exact bPaid
          · rw [Finset.mem_singleton.mp he]
            exact (h.native.ctx.pure_ceiling t (h.f_sub ht)).trans bPaid
        apply finish_three_packets h.native.ctx.nonnegative W C K physical aW
          (small_bundle_head_le_favorite v h.native.ctx.nonnegative 0 x
            (h.native.ctx.favorites 0) C cc.le) h.a_k_heads bC
          (fun u hu => (h.b_k_heads u hu).trans bPaid) ?_ ?_ ?_ ?_
        · intro u hu
          apply (noThree _ ((Finset.erase_subset _ _).trans ws) ?_).le.trans cFloor
          rw [Finset.card_erase_of_mem hu,wc]
        · intro u hu
          exact (small_bundle_head_le_favorite v h.native.ctx.nonnegative 2 y
            (h.native.ctx.favorites 2) K h.k_card.le u hu).trans cFloor
        · intro u hu
          apply h.d_three ((Finset.erase_subset _ _).trans ws)
          rw [Finset.card_erase_of_mem hu,wc]
        · intro u hu
          exact (small_bundle_head_le_favorite v h.native.ctx.nonnegative 3 z
            (h.native.ctx.favorites 3) C cc.le u hu).trans h.d_floor
      · have bF : ∀ u ∈ F, value v 1 (F.erase u) ≤ v 1 y := by
          intro u hu
          have best : value v 1 (F.erase u) ≤ value v 1 W := first.greatest u hu
          exact best.trans (lt_of_not_ge bPaid).le
        have physical : Complete (![{x},{y},K,F] : Agent → Finset Good) := by
          apply complete_permute_packets h.complete_bare_y
            ((Equiv.swap (1 : Agent) 2).trans (Equiv.swap (1 : Agent) 3))
          intro i
          fin_cases i <;> rfl
        exact finish_three_packets h.native.ctx.nonnegative {y} K F physical
          (emptyHead 0 _ (h.native.ctx.nonnegative 0 x)) h.a_k_heads aHeads
          (fun u hu => by simpa [value] using h.b_k_heads u hu)
          (fun u hu => by simpa [value] using bF u hu)
          (emptyHead 2 _ (value_nonnegative v h.native.ctx.nonnegative 2 K))
          (fun u hu => (cF u hu).trans h.c_floor)
          (emptyHead 3 _ (value_nonnegative v h.native.ctx.nonnegative 3 F))
          (fun u hu => (small_bundle_head_le_favorite v h.native.ctx.nonnegative 3 z
            (h.native.ctx.favorites 3) K h.k_card.le u hu).trans fFloor)
  · push Not at aHeads
    obtain ⟨t,ht,debt⟩ := aHeads
    exact nf_five_A_crop h noThree ht debt

theorem nf_no_paid_triple_complete
    {v : Valuation} {x y z p q a : Good}
    (h : NoFundedData v x y z p q a)
    (noThree : ∀ T : Finset Good, T ⊆ nfF x y z a → T.card = 3 → value v 2 T < v 2 y) :
    HasCompleteEFX v := by
  classical
  by_cases paidFour : ∃ V : Finset Good,
      V ⊆ nfF x y z a ∧ V.card = 4 ∧ v 2 y ≤ value v 2 V
  · obtain ⟨V,sub,vc,paid⟩ := paidFour
    exact nf_paid_quartet_without_triple h noThree V sub vc paid
  · apply nf_no_paid_quartet h noThree
    intro T sub tc
    by_contra! paid
    exact paidFour ⟨T,sub,tc,paid⟩

end Pro211HigherCap
