import Pro22TwoClans.SoleInternalScalarMarkets

/-!
The fixed E / five-good residual scalar terminal.  The exposed E atoms
are explicitly priced in every foreign-x crop.  The five-component hand
router is written as its equivalent greatest-core-label pair comparison.
                                     
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

namespace SoleInternal

theorem five_pool_native_head_exit_C
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    (hAR : HeadBound v 0 (residual x y E) (value v 0 E))
    {r : Good} (hr : r ∈ residual x y E)
    (hpay : v 2 y ≤ value v 2 ((residual x y E).erase r)) : HasCompleteEFX v := by
  let W := (residual x y E).erase r
  have hWc : W.card = 4 := by rw [Finset.card_erase_of_mem hr,h.residual_card]
  have hWR : W ⊆ residual x y E := Finset.erase_subset _ _
  have hwp := hWR.trans h.residual_pure
  have hEWp : E ∪ W ⊆ pureGoods x y := Finset.union_subset h.paidE.1 hwp
  apply complete_banks_with_receipt_guards h.nonnegative h.favorite
    (a := 0) (b := 2) (c := 1) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    E W (by rw [h.paidE.2.1,hWc]; decide) (h.residual_disjoint.mono_right hWR)
    h.paidE.2.2 hpay (native_not_in_pure 1 hEWp) (native_not_in_pure 3 hEWp) h.distinct
  · exact head_subset_bound h.nonnegative hAR hWR
  · exact buys_pair_from_native_floor h.nonnegative 2 y (h.favorite 2) h.paidE.2.1.le hpay
  · intro i hi hj
    exact small_bundle_head_le_favorite v h.nonnegative i _ (h.favorite i) E h.paidE.2.1.le
  · intro i hi hj
    fin_cases i
    · exact False.elim (hi rfl)
    · exact residual_four_heads_B h hWR hWc.le
    · exact False.elim (hj rfl)
    · exact residual_four_heads_Y h 3 (Or.inr rfl) hWR hWc.le

theorem five_pool_native_heads_Y
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    (hAR : HeadBound v 0 (residual x y E) (value v 0 E))
    (j : Agent) (hj : j = 2 ∨ j = 3) : HeadBound v j (residual x y E) (v j y) := by
  intro r hr
  by_contra! hpay
  apply h.noComplete
  rcases hj with rfl | rfl
  · exact five_pool_native_head_exit_C h hAR hr hpay.le
  · apply unpermute_rows_complete_efx (Equiv.swap 2 3)
    apply five_pool_native_head_exit_C h.swapY hAR hr
    simpa [value] using hpay.le

theorem five_pool_E_to_C
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    (hAR : HeadBound v 0 (residual x y E) (value v 0 E))
    (hBR : HeadBound v 1 (residual x y E) (v 1 x))
    (hCR : HeadBound v 2 (residual x y E) (value v 2 E)) : HasCompleteEFX v := by
  let R := residual x y E
  have hs : ScalarStock (pureGoods x y) E R :=
    ⟨h.residual_disjoint,Finset.union_sdiff_of_subset h.paidE.1⟩
  have hbase := complete_cycle_three (pure_partition_complete h.distinct hs)
  have hstock : Complete (![R,{x},E,{y}] : Agent → Finset Good) := complete_cycle_three hbase
  have floorR : v 0 x ≤ value v 0 R := h.paidF.2.2.trans
    (value_subset_monotone h.nonnegative 0 h.companionTop.subset)
  apply complete_of_two_pure_heads h.nonnegative x y E R (![R,{x},E,{y}]) hstock
  · intro i
    fin_cases i <;> simp
  · intro i g hg
    fin_cases i
    · exact (small_bundle_head_le_favorite v h.nonnegative 0 x (h.favorite 0) E h.paidE.2.1.le g hg).trans floorR
    · simpa [value] using small_bundle_head_le_favorite v h.nonnegative 1 x (h.favorite 1) E h.paidE.2.1.le g hg
    · exact value_erase_le v h.nonnegative 2 E g hg
    · simpa [value] using small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) E h.paidE.2.1.le g hg
  · intro i g hg
    fin_cases i
    · exact value_erase_le v h.nonnegative 0 R g hg
    · simpa [value] using hBR g hg
    · exact hCR g hg
    · simpa [value] using five_pool_native_heads_Y h hAR 3 (Or.inr rfl) g hg

theorem five_pool_bare_owners
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    (hAR : HeadBound v 0 (residual x y E) (value v 0 E))
    (hCE : HeadBound v 2 E (v 2 x))
    (hCR : HeadBound v 2 (residual x y E) (v 2 x)) : HasCompleteEFX v := by
  let R := residual x y E
  have hs : ScalarStock (pureGoods x y) E R :=
    ⟨h.residual_disjoint,Finset.union_sdiff_of_subset h.paidE.1⟩
  have hbase := complete_cycle_three (pure_partition_complete h.distinct hs)
  have floorR : v 0 x ≤ value v 0 R := h.paidF.2.2.trans
    (value_subset_monotone h.nonnegative 0 h.companionTop.subset)
  have hAE : Buys v 0 R E := buys_pair_from_native_floor h.nonnegative 0 x
    (h.favorite 0) h.paidE.2.1.le floorR
  have hDE : HeadBound v 3 E (v 3 y) := small_bundle_head_le_favorite v h.nonnegative
    3 y (h.favorite 3) E h.paidE.2.1.le
  have hDR := five_pool_native_heads_Y h hAR 3 (Or.inr rfl)
  by_cases hER : value v 1 E ≤ value v 1 R
  · apply complete_of_two_pure_heads h.nonnegative x y E R (![E,R,{x},{y}]) hbase
    · intro i
      fin_cases i <;> simp
    · intro i g hg
      fin_cases i
      · exact value_erase_le v h.nonnegative 0 E g hg
      · exact buys_of_whole_le h.nonnegative 1 hER g hg
      · simpa [value] using hCE g hg
      · simpa [value] using hDE g hg
    · intro i g hg
      fin_cases i
      · exact hAR g hg
      · exact value_erase_le v h.nonnegative 1 R g hg
      · simpa [value] using hCR g hg
      · simpa [value] using hDR g hg
  · have hRE : value v 1 R ≤ value v 1 E := (lt_of_not_ge hER).le
    apply complete_of_two_pure_heads h.nonnegative x y E R (![R,E,{x},{y}]) (complete_swap_first hbase)
    · intro i
      fin_cases i <;> simp
    · intro i g hg
      fin_cases i
      · exact hAE g hg
      · exact value_erase_le v h.nonnegative 1 E g hg
      · simpa [value] using hCE g hg
      · simpa [value] using hDE g hg
    · intro i g hg
      fin_cases i
      · exact value_erase_le v h.nonnegative 0 R g hg
      · exact buys_of_whole_le h.nonnegative 1 hRE g hg
      · simpa [value] using hCR g hg
      · simpa [value] using hDR g hg

theorem five_pool_crop_C
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    (hAR : HeadBound v 0 (residual x y E) (value v 0 E))
    {r : Good} (hr : r ∈ residual x y E)
    (hCE : HeadBound v 2 E (value v 2 ((residual x y E).erase r)))
    (hCx : v 2 x ≤ value v 2 ((residual x y E).erase r))
    (hCr : v 2 r ≤ value v 2 ((residual x y E).erase r)) : HasCompleteEFX v := by
  let R := residual x y E
  let W := R.erase r
  let N : Finset Good := {x,r}
  have hs : ScalarStock (pureGoods x y) E R :=
    ⟨h.residual_disjoint,Finset.union_sdiff_of_subset h.paidE.1⟩
  have hbase := complete_cycle_three (pure_partition_complete h.distinct hs)
  have hstock := crop_second_to_anchor hbase hr
  have hWc : W.card = 4 := by rw [Finset.card_erase_of_mem hr,h.residual_card]
  have hWR : W ⊆ R := Finset.erase_subset _ _
  have hrx := (mem_pureGoods.mp (h.residual_pure hr)).1
  have floorN : v 1 x ≤ value v 1 N := native_anchor_floor h.nonnegative 1 (by simp [N])
  exact complete_literal_market h.nonnegative E N W y hstock
    (buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0) Finset.card_le_two h.paidE.2.2)
    (head_subset_bound h.nonnegative hAR hWR)
    (buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) h.paidE.2.1.le floorN)
    (fun g hg => (residual_four_heads_B h hWR hWc.le g hg).trans floorN)
    hCE (pair_head_bound 2 hrx.symm hCx hCr)
    (small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) E h.paidE.2.1.le)
    (small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) N Finset.card_le_two)
    (residual_four_heads_Y h 3 (Or.inr rfl) hWR hWc.le)

theorem five_pool_B_guard_complete
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    (hAR : HeadBound v 0 (residual x y E) (value v 0 E))
    (hBR : HeadBound v 1 (residual x y E) (v 1 x)) : HasCompleteEFX v := by
  obtain ⟨r,hr⟩ := exists_best_head v 2 (residual x y E)
    (Finset.card_pos.mp (by rw [h.residual_card]; decide))
  by_cases hE : value v 2 ((residual x y E).erase r) ≤ value v 2 E
  · exact five_pool_E_to_C h hAR hBR (fun g hg => (hr.bound g hg).trans hE)
  have hE' : value v 2 E ≤ value v 2 ((residual x y E).erase r) := (lt_of_not_ge hE).le
  by_cases hX : value v 2 ((residual x y E).erase r) ≤ v 2 x
  · exact five_pool_bare_owners h hAR
      (fun g hg => ((value_erase_le v h.nonnegative 2 E g hg).trans hE').trans hX)
      (fun g hg => (hr.bound g hg).trans hX)
  · exact five_pool_crop_C h hAR hr.omitted (buys_of_whole_le h.nonnegative 2 hE')
      (lt_of_not_ge hX).le (hr.omitted_le h.nonnegative (by rw [h.residual_card]; decide))

theorem five_pool_core_exchange_stock
    {v : Valuation} {x y r k : Good} {E F : Finset Good} (h : Context v x y E F)
    (hr : r ∈ residual x y E) (hk : k ∈ insert x E) :
    Complete (![(insert x E).erase k,(residual x y E).erase r,{r,k},{y}] :
      Agent → Finset Good) := by
  let K := insert x E
  let A := K.erase k
  let W := (residual x y E).erase r
  let C : Finset Good := {r,k}
  have hxE : x ∉ E := fun hh => (mem_pureGoods.mp (h.paidE.1 hh)).1 rfl
  have hyE : y ∉ E := fun hh => (mem_pureGoods.mp (h.paidE.1 hh)).2 rfl
  have hrx := (mem_pureGoods.mp (h.residual_pure hr)).1
  have hry := (mem_pureGoods.mp (h.residual_pure hr)).2
  have hrE := (Finset.mem_sdiff.mp hr).2
  have hrK : r ∉ K := by simp [K,hrx,hrE]
  have hyK : y ∉ K := by simp [K,h.distinct.symm,hyE]
  have hkY : k ≠ y := fun he => hyK (he ▸ hk)
  have hrk : r ≠ k := fun he => hrK (he.symm ▸ hk)
  have hKc : K.card = 3 := by rw [Finset.card_insert_of_notMem hxE,h.paidE.2.1]
  have hAc : A.card = 2 := by rw [Finset.card_erase_of_mem hk,hKc]
  have hWc : W.card = 4 := by rw [Finset.card_erase_of_mem hr,h.residual_card]
  have hCc : C.card = 2 := by simp [C,Finset.card_insert_of_notMem,hrk]
  have hWK : Disjoint W K := by
    apply Finset.disjoint_left.mpr
    intro g hg hgK
    have hgR := Finset.mem_of_mem_erase hg
    rcases Finset.mem_insert.mp hgK with he | he
    · exact (mem_pureGoods.mp (h.residual_pure hgR)).1 he
    · exact (Finset.mem_sdiff.mp hgR).2 he
  have hAW : Disjoint A W := (hWK.mono_right (Finset.erase_subset _ _)).symm
  have hAC : Disjoint A C := by
    apply Finset.disjoint_left.mpr
    intro g hg hgC
    rcases Finset.mem_insert.mp hgC with he | he
    · exact hrK (he ▸ Finset.mem_of_mem_erase hg)
    · exact (Finset.mem_erase.mp hg).1 (Finset.mem_singleton.mp he)
  have hWC : Disjoint W C := by
    apply Finset.disjoint_left.mpr
    intro g hg hgC
    rcases Finset.mem_insert.mp hgC with he | he
    · exact (Finset.mem_erase.mp hg).1 he
    · have he' : g = k := Finset.mem_singleton.mp he
      exact Finset.disjoint_left.mp hWK hg (he'.symm ▸ hk)
  have hAY : Disjoint A ({y} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro g hg hgy
    exact hyK ((Finset.mem_singleton.mp hgy) ▸ Finset.mem_of_mem_erase hg)
  have hWY : Disjoint W ({y} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro g hg hgy
    exact (mem_pureGoods.mp (h.residual_pure (Finset.mem_of_mem_erase hg))).2
      (Finset.mem_singleton.mp hgy)
  have hCY : Disjoint C ({y} : Finset Good) := by simp [C,hry.symm,hkY.symm]
  apply complete_of_disjoint_card
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | contradiction
      | exact hAW
      | exact hAW.symm
      | exact hAC
      | exact hAC.symm
      | exact hWC
      | exact hWC.symm
      | exact hAY
      | exact hAY.symm
      | exact hWY
      | exact hWY.symm
      | exact hCY
      | exact hCY.symm
  · rw [Fin.sum_univ_four]
    change A.card + W.card + C.card + ({y} : Finset Good).card = 9
    rw [hAc,hWc,hCc,Finset.card_singleton]

theorem five_pool_core_exchange
    {v : Valuation} {x y r k : Good} {E F : Finset Good} (h : Context v x y E F)
    (hAR : HeadBound v 0 (residual x y E) (value v 0 E))
    (hr : r ∈ residual x y E) (hk : k ∈ insert x E)
    (hmax : ∀ a ∈ insert x E, v 2 a ≤ v 2 k)
    (hpayW : v 1 x ≤ value v 1 ((residual x y E).erase r))
    (hquote : value v 2 ((residual x y E).erase r) ≤ v 2 r + v 2 k) : HasCompleteEFX v := by
  let K := insert x E
  let A := K.erase k
  let W := (residual x y E).erase r
  let C : Finset Good := {r,k}
  have hstock := five_pool_core_exchange_stock h hr hk
  have hxE : x ∉ E := fun hh => (mem_pureGoods.mp (h.paidE.1 hh)).1 rfl
  have hrx := (mem_pureGoods.mp (h.residual_pure hr)).1
  have hrE := (Finset.mem_sdiff.mp hr).2
  have hrK : r ∉ K := by simp [K,hrx,hrE]
  have hrk : r ≠ k := fun he => hrK (he.symm ▸ hk)
  have hKc : K.card = 3 := by rw [Finset.card_insert_of_notMem hxE,h.paidE.2.1]
  have hAc : A.card = 2 := by rw [Finset.card_erase_of_mem hk,hKc]
  have hWc : W.card = 4 := by rw [Finset.card_erase_of_mem hr,h.residual_card]
  have hWR : W ⊆ residual x y E := Finset.erase_subset _ _
  have hEA : value v 0 E ≤ value v 0 A := by
    have hkval := value_erase v 0 k K hk
    have hKval : value v 0 K = v 0 x + value v 0 E := value_insert v 0 x E hxE
    have hf := h.favorite 0 k
    change v 0 k ≤ v 0 x at hf
    change value v 0 E ≤ value v 0 (K.erase k)
    linarith
  have floorA : v 0 x ≤ value v 0 A := h.paidE.2.2.trans hEA
  have hCv : value v 2 C = v 2 r + v 2 k := by simp [C,value,hrk]
  have hCA : Buys v 2 C A := by
    obtain ⟨a,b,hab,hA⟩ := Finset.card_eq_two.mp hAc
    have ha : a ∈ K := Finset.mem_of_mem_erase (show a ∈ A by rw [hA]; simp)
    have hb : b ∈ K := Finset.mem_of_mem_erase (show b ∈ A by rw [hA]; simp)
    rw [hA]
    apply pair_head_bound 2 hab
    · rw [hCv]
      linarith [hmax a ha,h.nonnegative 2 r]
    · rw [hCv]
      linarith [hmax b hb,h.nonnegative 2 r]
  exact complete_literal_market h.nonnegative A W C y hstock
    (fun g hg => (head_subset_bound h.nonnegative hAR hWR g hg).trans hEA)
    (buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0) Finset.card_le_two floorA)
    (buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) hAc.le hpayW)
    (buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) Finset.card_le_two hpayW)
    hCA (buys_of_whole_le h.nonnegative 2 (by simpa only [hCv] using hquote))
    (small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) A hAc.le)
    (residual_four_heads_Y h 3 (Or.inr rfl) hWR hWc.le)
    (small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) C Finset.card_le_two)

/-- The entire fixed E | five-good residual scalar shape, including all
four raw atom quotes in the native B-head case. -/
theorem five_pool_complete
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    (hAR : HeadBound v 0 (residual x y E) (value v 0 E)) : HasCompleteEFX v := by
  by_cases hBR : HeadBound v 1 (residual x y E) (v 1 x)
  · exact five_pool_B_guard_complete h hAR hBR
  · obtain ⟨r,hr⟩ := exists_best_head v 1 (residual x y E)
      (Finset.card_pos.mp (by rw [h.residual_card]; decide))
    have hpayW : v 1 x ≤ value v 1 ((residual x y E).erase r) := by
      by_contra! hbad
      exact hBR (fun g hg => (hr.bound g hg).trans hbad.le)
    obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image (insert x E) (v 2) (by simp)
    by_cases hquote : value v 2 ((residual x y E).erase r) ≤ v 2 r + v 2 k
    · exact five_pool_core_exchange h hAR hr.omitted hk hmax hpayW hquote
    · have hstrict := lt_of_not_ge hquote
      have hCx : v 2 x ≤ value v 2 ((residual x y E).erase r) := by
        linarith [hmax x (Finset.mem_insert_self _ _),h.nonnegative 2 r]
      have hCr : v 2 r ≤ value v 2 ((residual x y E).erase r) := by
        linarith [h.nonnegative 2 k]
      have hCE : HeadBound v 2 E (value v 2 ((residual x y E).erase r)) := by
        obtain ⟨a,b,hab,hE⟩ := Finset.card_eq_two.mp h.paidE.2.1
        have ha : a ∈ insert x E := Finset.mem_insert_of_mem (by rw [hE]; simp)
        have hb : b ∈ insert x E := Finset.mem_insert_of_mem (by rw [hE]; simp)
        have hhA : v 2 a ≤ value v 2 ((residual x y E).erase r) := by
          linarith [hmax a ha,h.nonnegative 2 r]
        have hhB : v 2 b ≤ value v 2 ((residual x y E).erase r) := by
          linarith [hmax b hb,h.nonnegative 2 r]
        simpa only [← hE] using pair_head_bound 2 hab hhA hhB
      exact five_pool_crop_C h hAR hr.omitted hCE hCx hCr

theorem fixed_cut_complete
    {v : Valuation} {x y : Good} {E F P Q : Finset Good} (h : Context v x y E F)
    (c : FixedCut v x y E F P Q) : HasCompleteEFX v := by
  rcases c.shape with ⟨hP,hQ⟩ | hc | hc
  · subst P
    subst Q
    exact five_pool_complete h c.scalar.2
  · obtain ⟨t,ht,hP,hQ⟩ := hc
    subst P
    exact one_pad_scalar_complete h ht c hQ
  · obtain ⟨d,e,hd,he,hde,hP,hQ⟩ := hc
    subst P
    exact two_pad_scalar_complete h hd he hde c hQ

theorem context_complete
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F) :
    HasCompleteEFX v := by
  obtain ⟨P,Q,c⟩ := fixed_E_scalar_cut h
  exact fixed_cut_complete h c

end SoleInternal

end Pro22TwoClans
