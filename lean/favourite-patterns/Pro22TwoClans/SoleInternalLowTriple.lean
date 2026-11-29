import Pro22TwoClans.SoleInternalNativeTriple

/-!
The final low-native-B-triple simplification of the pinned internally
matched route.  Every quote is a physical whole or deletion head.
                                     
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

namespace SoleInternal

structure QuoteCut (v : Valuation) (x y : Good) (E W U : Finset Good) (s : Good) : Prop where
  stock : Complete (![W,U,{x,s},{y}] : Agent → Finset Good)
  residualW : W ⊆ residual x y E
  pureU : U ⊆ pureGoods x y
  cardW : W.card = 3
  cardU : U.card = 3
  floorW : v 0 x ≤ value v 0 W
  floorU : v 0 x ≤ value v 0 U
  scalar : Buys v 0 W U ∧ Buys v 0 U W
  headsB : HeadBound v 1 W (v 1 x) ∧ HeadBound v 1 U (v 1 x)
  headsY : ∀ j, (j = 2 ∨ j = 3) → HeadBound v j W (v j y) ∧ HeadBound v j U (v j y)

theorem low_triple_debt_cut
    {v : Valuation} {x y : Good} {E F T : Finset Good} {r s : Good}
    (h : Context v x y E F) (d : NativeTriple v x y E T r s)
    (hlow : value v 1 T ≤ v 1 x + v 1 s) :
    ∃ a, a ∈ outside x y E F ∧
      BestHead v 0 (insert r T) a ∧
      value v 0 E < value v 0 ((insert r T).erase a) ∧
      QuoteCut v x y E ((insert r T).erase a) (insert a E) s := by
  have hr := (Finset.mem_sdiff.mp d.first).1
  have hs := (Finset.mem_sdiff.mp d.second).1
  have hrT := (Finset.mem_sdiff.mp d.first).2
  have hsT := (Finset.mem_sdiff.mp d.second).2
  have hQsub : insert r T ⊆ residual x y E := Finset.insert_subset_iff.mpr ⟨hr,d.top.subset⟩
  have hQc : (insert r T).card = 4 := by rw [Finset.card_insert_of_notMem hrT,d.top.card]
  obtain ⟨a,haO,haHead⟩ := best_head_omits_exterior h hQsub (by rw [hQc]; decide)
  have hdebt : value v 0 E < value v 0 ((insert r T).erase a) := by
    by_contra! hle
    exact h.noComplete (low_quartet_market h d hlow
      (fun g hg => (haHead.bound g hg).trans hle))
  let W := (insert r T).erase a
  let U := insert a E
  have hWsub : W ⊆ residual x y E := (Finset.erase_subset _ _).trans hQsub
  have hWc : W.card = 3 := by rw [Finset.card_erase_of_mem haHead.omitted,hQc]
  have haE : a ∉ E := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp haO).1).2
  have hUc : U.card = 3 := by rw [Finset.card_insert_of_notMem haE,h.paidE.2.1]
  have hUp : U ⊆ pureGoods x y := Finset.insert_subset_iff.mpr ⟨h.outside_pure haO,h.paidE.1⟩
  have hEU : value v 0 E ≤ value v 0 U :=
    value_subset_monotone h.nonnegative 0 (Finset.subset_insert _ _)
  have hold := residual_quartet_stock h d.top.subset d.top.card hr hs d.distinct hrT hsT
  have hsplit : ScalarStock (E ∪ insert r T) E (insert r T) :=
    ⟨h.residual_disjoint.mono_right hQsub,rfl⟩
  have hstock : Complete (![W,U,{x,s},{y}] : Agent → Finset Good) :=
    complete_swap_first (complete_recut_first_two hold hsplit (hsplit.transfer haHead.omitted))
  have hWH := residual_heads h hWsub hWc.le
  have hUH := E_padded_heads h haO
  refine ⟨a,haO,haHead,hdebt,hstock,hWsub,hUp,hWc,hUc,
    h.paidE.2.2.trans hdebt.le,h.paidE.2.2.trans hEU,?_,?_,?_⟩
  · exact ⟨fun g hg => (hUH.1 g hg).trans hdebt.le,
      fun g hg => (hWH.1 g hg).trans hEU⟩
  · exact ⟨hWH.2 1 (by decide),hUH.2 1 (by decide)⟩
  · intro j hj
    have hj0 : j ≠ 0 := by rcases hj with rfl | rfl <;> decide
    have hjy : twoClanAnchors x y j = y := by rcases hj with rfl | rfl <;> rfl
    simpa only [hjy] using And.intro (hWH.2 j hj0) (hUH.2 j hj0)

theorem QuoteCut.swapY
    {v : Valuation} {x y s : Good} {E W U : Finset Good}
    (q : QuoteCut v x y E W U s) :
    QuoteCut (fun i g => v (Equiv.swap 2 3 i) g) x y E W U s := by
  refine ⟨q.stock,q.residualW,q.pureU,q.cardW,q.cardU,q.floorW,q.floorU,
    q.scalar,q.headsB,?_⟩
  intro j hj
  rcases hj with rfl | rfl
  · simpa [HeadBound,value] using q.headsY 3 (Or.inr rfl)
  · simpa [HeadBound,value] using q.headsY 2 (Or.inl rfl)

theorem pure_quote_exit_C
    {v : Valuation} {x y s : Good} {E F W U : Finset Good}
    (h : Context v x y E F) (q : QuoteCut v x y E W U s)
    (hs : s ∈ pureGoods x y)
    (hquote : max (v 2 x) (v 2 s) ≤ max (value v 2 W) (value v 2 U)) :
    HasCompleteEFX v := by
  let N : Finset Good := {x,s}
  have hsx := (mem_pureGoods.mp hs).1
  have floorN (i : Agent) : v i x ≤ value v i N :=
    native_anchor_floor h.nonnegative i (by simp [N])
  have h0WN : Buys v 0 W N := buys_pair_from_native_floor h.nonnegative 0 x
    (h.favorite 0) Finset.card_le_two q.floorW
  have h0UN : Buys v 0 U N := buys_pair_from_native_floor h.nonnegative 0 x
    (h.favorite 0) Finset.card_le_two q.floorU
  have h1NW : Buys v 1 N W := fun g hg => (q.headsB.1 g hg).trans (floorN 1)
  have h1NU : Buys v 1 N U := fun g hg => (q.headsB.2 g hg).trans (floorN 1)
  have hDN : HeadBound v 3 N (v 3 y) := small_bundle_head_le_favorite v h.nonnegative
    3 y (h.favorite 3) N Finset.card_le_two
  by_cases hWU : value v 2 U ≤ value v 2 W
  · have hq : max (v 2 x) (v 2 s) ≤ value v 2 W := by
      simpa only [max_eq_left hWU] using hquote
    have hWN : Buys v 2 W N := pair_head_bound 2 hsx.symm
      ((le_max_left _ _).trans hq) ((le_max_right _ _).trans hq)
    exact complete_literal_market h.nonnegative U N W y (complete_cycle_three q.stock)
      h0UN q.scalar.2 h1NU h1NW (buys_of_whole_le h.nonnegative 2 hWU) hWN
      (q.headsY 3 (Or.inr rfl)).2 hDN (q.headsY 3 (Or.inr rfl)).1
  · have hUW : value v 2 W ≤ value v 2 U := (lt_of_not_ge hWU).le
    have hq : max (v 2 x) (v 2 s) ≤ value v 2 U := by
      simpa only [max_eq_right hUW] using hquote
    have hUN : Buys v 2 U N := pair_head_bound 2 hsx.symm
      ((le_max_left _ _).trans hq) ((le_max_right _ _).trans hq)
    exact complete_literal_market h.nonnegative W N U y (complete_swap_middle q.stock)
      h0WN q.scalar.1 h1NW h1NU (buys_of_whole_le h.nonnegative 2 hUW) hUN
      (q.headsY 3 (Or.inr rfl)).1 hDN (q.headsY 3 (Or.inr rfl)).2

theorem pure_quotes_low
    {v : Valuation} {x y s : Good} {E F W U : Finset Good}
    (h : Context v x y E F) (q : QuoteCut v x y E W U s)
    (hs : s ∈ pureGoods x y) (j : Agent) (hj : j = 2 ∨ j = 3) :
    max (value v j W) (value v j U) < max (v j x) (v j s) := by
  by_contra! hquote
  apply h.noComplete
  rcases hj with rfl | rfl
  · exact pure_quote_exit_C h q hs hquote
  · apply unpermute_rows_complete_efx (Equiv.swap 2 3)
    apply pure_quote_exit_C h.swapY q.swapY hs
    simpa [value] using hquote

theorem native_B_quote_exit
    {v : Valuation} {x y s : Good} {E F W U : Finset Good}
    (h : Context v x y E F) (q : QuoteCut v x y E W U s)
    (hs : s ∈ pureGoods x y)
    (hB : v 1 x ≤ max (value v 1 W) (value v 1 U)) : HasCompleteEFX v := by
  let N : Finset Good := {x,s}
  have hsx := (mem_pureGoods.mp hs).1
  have hNv : value v 2 N = v 2 x + v 2 s := by simp [N,value,hsx.symm]
  have hlow := pure_quotes_low h q hs 2 (Or.inl rfl)
  have hCN : max (value v 2 W) (value v 2 U) ≤ value v 2 N := by
    rw [hNv]
    have hx := h.nonnegative 2 x
    have hsp := h.nonnegative 2 s
    have hm : max (v 2 x) (v 2 s) ≤ v 2 x + v 2 s := max_le (by linarith) (by linarith)
    exact hlow.le.trans hm
  have hDN : HeadBound v 3 N (v 3 y) := small_bundle_head_le_favorite v h.nonnegative
    3 y (h.favorite 3) N Finset.card_le_two
  by_cases hWU : value v 1 U ≤ value v 1 W
  · have hWfloor : v 1 x ≤ value v 1 W := by simpa only [max_eq_left hWU] using hB
    exact complete_literal_market h.nonnegative U W N y (complete_swap_first q.stock)
      q.scalar.2 (buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0)
        Finset.card_le_two q.floorU)
      (buys_of_whole_le h.nonnegative 1 hWU)
      (buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) Finset.card_le_two hWfloor)
      (buys_of_whole_le h.nonnegative 2 ((le_max_right _ _).trans hCN))
      (buys_of_whole_le h.nonnegative 2 ((le_max_left _ _).trans hCN))
      (q.headsY 3 (Or.inr rfl)).2 (q.headsY 3 (Or.inr rfl)).1 hDN
  · have hUW : value v 1 W ≤ value v 1 U := (lt_of_not_ge hWU).le
    have hUfloor : v 1 x ≤ value v 1 U := by simpa only [max_eq_right hUW] using hB
    exact complete_literal_market h.nonnegative W U N y q.stock
      q.scalar.1 (buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0)
        Finset.card_le_two q.floorW)
      (buys_of_whole_le h.nonnegative 1 hUW)
      (buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) Finset.card_le_two hUfloor)
      (buys_of_whole_le h.nonnegative 2 ((le_max_left _ _).trans hCN))
      (buys_of_whole_le h.nonnegative 2 ((le_max_right _ _).trans hCN))
      (q.headsY 3 (Or.inr rfl)).1 (q.headsY 3 (Or.inr rfl)).2 hDN

theorem pure_quotes_B_low
    {v : Valuation} {x y s : Good} {E F W U : Finset Good}
    (h : Context v x y E F) (q : QuoteCut v x y E W U s)
    (hs : s ∈ pureGoods x y) : value v 1 W < v 1 x ∧ value v 1 U < v 1 x := by
  have hh : max (value v 1 W) (value v 1 U) < v 1 x := by
    by_contra! hB
    exact h.noComplete (native_B_quote_exit h q hs hB)
  exact ⟨lt_of_le_of_lt (le_max_left _ _) hh,lt_of_le_of_lt (le_max_right _ _) hh⟩

theorem split_quote_stock
    {v : Valuation} {x y s : Good} {E W U : Finset Good}
    (q : QuoteCut v x y E W U s) (hxs : x ≠ s) {h a b : Good}
    (hh : h ∈ U) (ha : a ∈ U) (hb : b ∈ U)
    (hha : h ≠ a) (hhb : h ≠ b) (hab : a ≠ b) (hU : U = {h,a,b}) :
    Complete (![insert b W,{x,a},{s,h},{y}] : Agent → Finset Good) := by
  have hdWU : Disjoint W U := complete_row_disjoint q.stock (by decide : (0 : Agent) ≠ 1)
  have hdUN : Disjoint U ({x,s} : Finset Good) :=
    complete_row_disjoint q.stock (by decide : (1 : Agent) ≠ 2)
  have hxU : x ∉ U := fun hg => Finset.disjoint_left.mp hdUN hg (by simp)
  have hsU : s ∉ U := fun hg => Finset.disjoint_left.mp hdUN hg (by simp)
  have hxa : x ≠ a := fun he => hxU (he.symm ▸ ha)
  have hxh : x ≠ h := fun he => hxU (he.symm ▸ hh)
  have has : a ≠ s := fun he => hsU (he ▸ ha)
  have hhs : h ≠ s := fun he => hsU (he ▸ hh)
  have hs0 : ScalarStock (W ∪ U) W U := ⟨hdWU,rfl⟩
  have hstep := complete_recut_first_two q.stock hs0 (hs0.transfer hb)
  have hrem : U.erase b = {h,a} := by
    rw [hU]
    ext g
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    aesop
  have hold : ScalarStock ((U.erase b) ∪ ({x,s} : Finset Good)) (U.erase b) {x,s} :=
    ⟨hdUN.mono_left (Finset.erase_subset _ _),rfl⟩
  have hnew : ScalarStock ((U.erase b) ∪ ({x,s} : Finset Good)) {x,a} {s,h} := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro g hg hg'
      simp only [Finset.mem_insert,Finset.mem_singleton] at hg hg'
      rcases hg with rfl | rfl <;> rcases hg' with he | he
      · exact hxs he
      · exact hxh he
      · exact has he
      · exact hha.symm he
    · rw [hrem]
      ext g
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
      tauto
  exact complete_recut_middle hstep hold hnew

theorem both_spare_dominant_complete
    {v : Valuation} {x y s : Good} {E F W U : Finset Good}
    (h : Context v x y E F) (q : QuoteCut v x y E W U s)
    (hs : s ∈ pureGoods x y)
    (hC : v 2 x ≤ v 2 s) (hD : v 3 x ≤ v 3 s) : HasCompleteEFX v := by
  classical
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image U (v 2)
    (Finset.card_pos.mp (by rw [q.cardU]; decide))
  have hrem : (U.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha,q.cardU]
  obtain ⟨b,c,hbc,hpair⟩ := Finset.card_eq_two.mp hrem
  have hbE : b ∈ U.erase a := by rw [hpair]; simp
  have hcE : c ∈ U.erase a := by rw [hpair]; simp
  have hb := Finset.mem_of_mem_erase hbE
  have hc := Finset.mem_of_mem_erase hcE
  have hab := (Finset.mem_erase.mp hbE).1.symm
  have hac := (Finset.mem_erase.mp hcE).1.symm
  have hU : U = {a,b,c} := by
    calc U = insert a (U.erase a) := (Finset.insert_erase ha).symm
         _ = {a,b,c} := by rw [hpair]
  have choose : ∃ u w : Good, u ∈ U ∧ w ∈ U ∧ a ≠ u ∧ a ≠ w ∧ u ≠ w ∧
      U = {a,u,w} ∧ v 1 w ≤ v 1 u := by
    by_cases horder : v 1 c ≤ v 1 b
    · exact ⟨b,c,hb,hc,hab,hac,hbc,hU,horder⟩
    · refine ⟨c,b,hc,hb,hac,hab,hbc.symm,?_,(lt_of_not_ge horder).le⟩
      rw [hU]
      ext g
      simp only [Finset.mem_insert,Finset.mem_singleton]
      tauto
  obtain ⟨u,w,hu,hw,hau,haw,huw,hU',hwu⟩ := choose
  have hstock := split_quote_stock q (mem_pureGoods.mp hs).1.symm ha hu hw hau haw huw hU'
  have hdWU : Disjoint W U := complete_row_disjoint q.stock (by decide : (0 : Agent) ≠ 1)
  have hdUN : Disjoint U ({x,s} : Finset Good) :=
    complete_row_disjoint q.stock (by decide : (1 : Agent) ≠ 2)
  have hdWN : Disjoint W ({x,s} : Finset Good) :=
    complete_row_disjoint q.stock (by decide : (0 : Agent) ≠ 2)
  have hwW : w ∉ W := fun hg => Finset.disjoint_left.mp hdWU hg hw
  have hsW : s ∉ W := fun hg => Finset.disjoint_left.mp hdWN hg (by simp)
  have hsU : s ∉ U := fun hg => Finset.disjoint_left.mp hdUN hg (by simp)
  have hsx := (mem_pureGoods.mp hs).1
  have hux := (mem_pureGoods.mp (q.pureU hu)).1
  have hsa : s ≠ a := fun he => hsU (he.symm ▸ ha)
  have hsw : s ≠ w := fun he => hsU (he.symm ▸ hw)
  let Q := insert w W
  let Bp : Finset Good := {x,u}
  let Cp : Finset Good := {s,a}
  have hQval (i : Agent) : value v i Q = v i w + value v i W := value_insert v i w W hwW
  have hBpval (i : Agent) : value v i Bp = v i x + v i u := by simp [Bp,value,hux.symm]
  have hCpval (i : Agent) : value v i Cp = v i s + v i a := by simp [Cp,value,hsa]
  have hlowC := pure_quotes_low h q hs 2 (Or.inl rfl)
  have hlowD := pure_quotes_low h q hs 3 (Or.inr rfl)
  rw [max_eq_right hC] at hlowC
  rw [max_eq_right hD] at hlowD
  have hWC : value v 2 W < v 2 s := lt_of_le_of_lt (le_max_left _ _) hlowC
  have hUC : value v 2 U < v 2 s := lt_of_le_of_lt (le_max_right _ _) hlowC
  have hWD : value v 3 W < v 3 s := lt_of_le_of_lt (le_max_left _ _) hlowD
  have hWB := (pure_quotes_B_low h q hs).1
  have floorQ : v 0 x ≤ value v 0 Q := q.floorW.trans
    (value_subset_monotone h.nonnegative 0 (Finset.subset_insert _ _))
  have floorBp : v 1 x ≤ value v 1 Bp := native_anchor_floor h.nonnegative 1 (by simp [Bp])
  have hBQ : Buys v 1 Bp Q := buys_of_whole_le h.nonnegative 1 (by
    rw [hQval,hBpval]
    linarith)
  have hCQ : Buys v 2 Cp Q := buys_of_whole_le h.nonnegative 2 (by
    rw [hQval,hCpval]
    linarith [hmax w hw])
  have hCB : Buys v 2 Cp Bp := by
    apply pair_head_bound 2 hux.symm
    · rw [hCpval]
      linarith [h.nonnegative 2 a]
    · have huv : v 2 u ≤ value v 2 U := native_anchor_floor h.nonnegative 2 hu
      rw [hCpval]
      linarith [h.nonnegative 2 a]
  by_cases hDQ : HeadBound v 3 Q (v 3 y)
  · exact complete_literal_market h.nonnegative Q Bp Cp y hstock
      (buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0) Finset.card_le_two floorQ)
      (buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0) Finset.card_le_two floorQ)
      hBQ (buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) Finset.card_le_two floorBp)
      hCQ hCB hDQ
      (small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) Bp Finset.card_le_two)
      (small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) Cp Finset.card_le_two)
  · obtain ⟨g,hg,hdebt⟩ := (not_headBound_iff v 3 Q (v 3 y)).mp hDQ
    have hwhole := value_erase_le v h.nonnegative 3 Q g hg
    have hpaidval : v 3 y ≤ value v 3 ({s,w} : Finset Good) := by
      rw [hQval] at hwhole
      simp only [value,Finset.sum_pair hsw]
      linarith
    have hPp : ({s,w} : Finset Good) ⊆ pureGoods x y :=
      Finset.insert_subset_iff.mpr ⟨hs,Finset.singleton_subset_iff.mpr (q.pureU hw)⟩
    have hPc : ({s,w} : Finset Good).card = 2 := by simp [Finset.card_insert_of_notMem,hsw]
    have hdWP : Disjoint W ({s,w} : Finset Good) := by simp [hsW,hwW]
    have hWp := q.residualW.trans h.residual_pure
    have hWPp : W ∪ ({s,w} : Finset Good) ⊆ pureGoods x y := Finset.union_subset hWp hPp
    apply complete_banks_with_receipt_guards h.nonnegative h.favorite
      (a := 0) (b := 3) (c := 1) (d := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      W {s,w} (by rw [q.cardW,hPc]) hdWP q.floorW hpaidval
      (native_not_in_pure 1 hWPp) (native_not_in_pure 2 hWPp) h.distinct
    · exact buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0) hPc.le q.floorW
    · exact fun a ha => ((residual_heads h q.residualW q.cardW.le).2 3 (by decide) a ha).trans hpaidval
    · intro i hi hj
      exact (residual_heads h q.residualW q.cardW.le).2 i hi
    · intro i hi hj
      exact small_bundle_head_le_favorite v h.nonnegative i _ (h.favorite i) {s,w} hPc.le

theorem some_x_dominant_Y
    {v : Valuation} {x y s : Good} {E F W U : Finset Good}
    (h : Context v x y E F) (q : QuoteCut v x y E W U s)
    (hs : s ∈ pureGoods x y) :
    (v 2 s ≤ v 2 x) ∨ (v 3 s ≤ v 3 x) := by
  by_cases hC : v 2 s ≤ v 2 x
  · exact Or.inl hC
  by_cases hD : v 3 s ≤ v 3 x
  · exact Or.inr hD
  exact False.elim (h.noComplete (both_spare_dominant_complete h q hs
    (lt_of_not_ge hC).le (lt_of_not_ge hD).le))

/-- The two actual offers T and x+s can be assigned after an opposite
row takes its greater whole, provided that whole pays E+r's heads. -/
theorem two_offer_exit_C
    {v : Valuation} {x y : Good} {E F T : Finset Good} {r s : Good}
    (h : Context v x y E F) (d : NativeTriple v x y E T r s)
    (hbuy : HeadBound v 2 (insert r E)
      (max (value v 2 ({x,s} : Finset Good)) (value v 2 T))) : HasCompleteEFX v := by
  let P := insert r E
  let N : Finset Good := {x,s}
  have hr := (Finset.mem_sdiff.mp d.first).1
  have hs := (Finset.mem_sdiff.mp d.second).1
  have hrT := (Finset.mem_sdiff.mp d.first).2
  have hsT := (Finset.mem_sdiff.mp d.second).2
  have hrE := (Finset.mem_sdiff.mp hr).2
  have hstock := padded_E_stock h d.top.subset d.top.card hr hs d.distinct hrT hsT
  have hPc : P.card = 3 := by rw [Finset.card_insert_of_notMem hrE,h.paidE.2.1]
  have hPp : P ⊆ pureGoods x y := Finset.insert_subset_iff.mpr ⟨h.residual_pure hr,h.paidE.1⟩
  have hEP : value v 0 E ≤ value v 0 P :=
    value_subset_monotone h.nonnegative 0 (Finset.subset_insert _ _)
  have floorP : v 0 x ≤ value v 0 P := h.paidE.2.2.trans hEP
  have floorN (i : Agent) : v i x ≤ value v i N :=
    native_anchor_floor h.nonnegative i (by simp [N])
  have h0PT : Buys v 0 P T := fun g hg =>
    ((residual_heads h d.top.subset d.top.card.le).1 g hg).trans hEP
  have h0PN : Buys v 0 P N := buys_pair_from_native_floor h.nonnegative 0 x
    (h.favorite 0) Finset.card_le_two floorP
  have h1TP : Buys v 1 T P := fun g hg => (d.remaining_E_heads h d.first g hg).trans d.paid
  have h1TN : Buys v 1 T N := buys_pair_from_native_floor h.nonnegative 1 x
    (h.favorite 1) Finset.card_le_two d.paid
  have h1NP : Buys v 1 N P := fun g hg => (d.remaining_E_heads h d.first g hg).trans (floorN 1)
  have h1NT : Buys v 1 N T := fun g hg =>
    ((residual_heads h d.top.subset d.top.card.le).2 1 (by decide) g hg).trans (floorN 1)
  have hDP : HeadBound v 3 P (v 3 y) := no_three_head_debt_Y h hPp hPc
    (d.top.subset.trans h.residual_pure) d.top.card Finset.card_le_two (floorN 0) d.paid
      hstock 3 (Or.inr rfl)
  have hDT : HeadBound v 3 T (v 3 y) := (residual_heads h d.top.subset d.top.card.le).2 3 (by decide)
  have hDN : HeadBound v 3 N (v 3 y) := small_bundle_head_le_favorite v h.nonnegative
    3 y (h.favorite 3) N Finset.card_le_two
  change HeadBound v 2 P (max (value v 2 N) (value v 2 T)) at hbuy
  by_cases hTN : value v 2 T ≤ value v 2 N
  · have hNP : Buys v 2 N P := by simpa only [Buys,max_eq_left hTN] using hbuy
    exact complete_literal_market h.nonnegative P T N y hstock
      h0PT h0PN h1TP h1TN hNP (buys_of_whole_le h.nonnegative 2 hTN) hDP hDT hDN
  · have hNT : value v 2 N ≤ value v 2 T := (lt_of_not_ge hTN).le
    have hTP : Buys v 2 T P := by simpa only [Buys,max_eq_right hNT] using hbuy
    exact complete_literal_market h.nonnegative P N T y (complete_swap_middle hstock)
      h0PN h0PT h1NP h1NT hTP (buys_of_whole_le h.nonnegative 2 hNT) hDP hDN hDT

theorem x_dominant_low_triple_complete_C
    {v : Valuation} {x y a : Good} {E F T : Finset Good} {r s : Good}
    (h : Context v x y E F) (d : NativeTriple v x y E T r s)
    (ha : a ∈ insert r T)
    (q : QuoteCut v x y E ((insert r T).erase a) (insert a E) s)
    (hdom : v 2 s ≤ v 2 x) : HasCompleteEFX v := by
  let W := (insert r T).erase a
  let U := insert a E
  let P := insert r E
  let N : Finset Good := {x,s}
  have hr := (Finset.mem_sdiff.mp d.first).1
  have hs := (Finset.mem_sdiff.mp d.second).1
  have hrT := (Finset.mem_sdiff.mp d.first).2
  have hsT := (Finset.mem_sdiff.mp d.second).2
  have hrE := (Finset.mem_sdiff.mp hr).2
  have hsE := (Finset.mem_sdiff.mp hs).2
  have hsp : s ∈ pureGoods x y := h.residual_pure hs
  have hrx := (mem_pureGoods.mp (h.residual_pure hr)).1
  have hsx := (mem_pureGoods.mp hsp).1
  have hWB := (pure_quotes_B_low h q hsp).1
  have har : a ≠ r := by
    intro he
    subst a
    have hW : (insert r T).erase r = T := by simp [hrT]
    rw [hW] at hWB
    exact (not_lt_of_ge d.paid) hWB
  have haT : a ∈ T := (Finset.mem_insert.mp ha).resolve_left har
  have haE : a ∉ E := (Finset.mem_sdiff.mp (d.top.subset haT)).2
  have hlow := pure_quotes_low h q hsp 2 (Or.inl rfl)
  rw [max_eq_left hdom] at hlow
  have hWx : value v 2 W < v 2 x := lt_of_le_of_lt (le_max_left _ _) hlow
  have hUx : value v 2 U < v 2 x := lt_of_le_of_lt (le_max_right _ _) hlow
  have hNval : value v 2 N = v 2 x + v 2 s := by simp [N,value,hsx.symm]
  have hEx : value v 2 E < v 2 x := lt_of_le_of_lt
    (value_subset_monotone h.nonnegative 2 (Finset.subset_insert a E)) hUx
  have hdebt : ¬ HeadBound v 2 P (max (value v 2 N) (value v 2 T)) :=
    fun hbuy => h.noComplete (two_offer_exit_C h d hbuy)
  have hra : v 2 a < v 2 r := by
    by_contra! hle
    have hPU : value v 2 P ≤ value v 2 U := by
      rw [value_insert v 2 r E hrE,value_insert v 2 a E haE]
      linarith
    have hPN : value v 2 P ≤ value v 2 N := by
      rw [hNval]
      linarith [h.nonnegative 2 s]
    exact hdebt (fun g hg =>
      ((value_erase_le v h.nonnegative 2 P g hg).trans hPN).trans (le_max_left _ _))
  have hWT : value v 2 W + v 2 a = v 2 r + value v 2 T := by
    have hh := value_erase v 2 a (insert r T) ha
    rw [value_insert v 2 r T hrT] at hh
    change value v 2 ((insert r T).erase a) + v 2 a = _
    linarith
  have hTx : value v 2 T < v 2 x := by linarith
  have hTN : value v 2 T ≤ value v 2 N := by
    rw [hNval]
    linarith [h.nonnegative 2 s]
  have hdebtN : ¬ HeadBound v 2 P (value v 2 N) := by
    simpa only [max_eq_left hTN] using hdebt
  have hPH : HeadBound v 2 P (v 2 x + v 2 r) := by
    apply head_insert_pair_le 2 h.paidE.2.1 r hrE _
    · linarith [h.nonnegative 2 r]
    · intro e he
      have hf := h.favorite 2 e
      have hrawAtom : v 2 e ≤ value v 2 E := native_anchor_floor h.nonnegative 2 he
      linarith
  obtain ⟨g,hg,hNlt⟩ := (not_headBound_iff v 2 P (value v 2 N)).mp hdebtN
  have hsr : v 2 s < v 2 r := by
    have hh := hPH g hg
    rw [hNval] at hNlt
    linarith
  let A := insert s E
  let C : Finset Good := {x,r}
  have hstock := padded_E_stock h d.top.subset d.top.card hs hr d.distinct.symm hsT hrT
  have hAc : A.card = 3 := by rw [Finset.card_insert_of_notMem hsE,h.paidE.2.1]
  have hAp : A ⊆ pureGoods x y := Finset.insert_subset_iff.mpr ⟨hsp,h.paidE.1⟩
  have hEA : value v 0 E ≤ value v 0 A :=
    value_subset_monotone h.nonnegative 0 (Finset.subset_insert _ _)
  have floorA : v 0 x ≤ value v 0 A := h.paidE.2.2.trans hEA
  have floorC0 : v 0 x ≤ value v 0 C := native_anchor_floor h.nonnegative 0 (by simp [C])
  have hCv : value v 2 C = v 2 x + v 2 r := by simp [C,value,hrx.symm]
  have h0AT : Buys v 0 A T := fun e he =>
    ((residual_heads h d.top.subset d.top.card.le).1 e he).trans hEA
  have h1TA : Buys v 1 T A := fun e he => (d.remaining_E_heads h d.second e he).trans d.paid
  have h2CA : Buys v 2 C A := by
    apply head_insert_pair_le 2 h.paidE.2.1 s hsE _
    · rw [hCv]
      linarith [h.nonnegative 2 r]
    · intro e he
      have hev : v 2 e ≤ value v 2 E := native_anchor_floor h.nonnegative 2 he
      rw [hCv]
      linarith
  have h2CT : Buys v 2 C T := buys_of_whole_le h.nonnegative 2 (by
    rw [hCv]
    linarith [h.nonnegative 2 r])
  have hDA : HeadBound v 3 A (v 3 y) := no_three_head_debt_Y h hAp hAc
    (d.top.subset.trans h.residual_pure) d.top.card Finset.card_le_two floorC0 d.paid
    hstock 3 (Or.inr rfl)
  exact complete_literal_market h.nonnegative A T C y hstock
    h0AT (buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0) Finset.card_le_two floorA)
    h1TA (buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) Finset.card_le_two d.paid)
    h2CA h2CT hDA
    ((residual_heads h d.top.subset d.top.card.le).2 3 (by decide))
    (small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) C Finset.card_le_two)

/-- Every native-paid B-top-three residual completes. The high-margin
market and the pinned final low-margin simplification are both actual proofs. -/
theorem native_triple_complete
    {v : Valuation} {x y : Good} {E F T : Finset Good} {r s : Good}
    (h : Context v x y E F) (d : NativeTriple v x y E T r s) : HasCompleteEFX v := by
  have hr := (Finset.mem_sdiff.mp d.first).1
  have hs := (Finset.mem_sdiff.mp d.second).1
  have hrT := (Finset.mem_sdiff.mp d.first).2
  have hsT := (Finset.mem_sdiff.mp d.second).2
  by_cases hhigh : v 1 x + v 1 s ≤ value v 1 T
  · apply high_native_triple_complete h d.top.subset d.top.card d.paid hr hs d.distinct hrT hsT
    intro a ha
    rcases Finset.mem_insert.mp ha with he | he
    · subst a
      linarith [d.order]
    · have he' : a = s := Finset.mem_singleton.mp he
      subst a
      exact hhigh
  · have hlow : value v 1 T ≤ v 1 x + v 1 s := (lt_of_not_ge hhigh).le
    obtain ⟨a,haO,haHead,hdebt,q⟩ := low_triple_debt_cut h d hlow
    have hsp : s ∈ pureGoods x y := h.residual_pure hs
    rcases some_x_dominant_Y h q hsp with hC | hD
    · exact x_dominant_low_triple_complete_C h d haHead.omitted q hC
    · apply unpermute_rows_complete_efx (Equiv.swap 2 3)
      have d' : NativeTriple (fun i g => v (Equiv.swap 2 3 i) g) x y E T r s := by
        refine ⟨⟨d.top.subset,d.top.card,?_⟩,d.first,d.second,d.distinct,?_,?_⟩
        · intro U hU hUc
          simpa [value,Equiv.swap_apply_def] using d.top.maximum U hU hUc
        · simpa [Equiv.swap_apply_def] using d.order
        · simpa [value,Equiv.swap_apply_def] using d.paid
      apply x_dominant_low_triple_complete_C h.swapY d' haHead.omitted q.swapY
      simpa using hD

theorem residual_triple_cap_B
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    {T : Finset Good} (hT : T ⊆ residual x y E) (hcT : T.card = 3) :
    value v 1 T < v 1 x := by
  by_contra! hpay
  obtain ⟨U,r,s,d⟩ := choose_native_triple h ⟨T,hT,hcT,hpay⟩
  exact h.noComplete (native_triple_complete h d)

theorem residual_three_caps_B
    {v : Valuation} {x y : Good} {E F : Finset Good} (h : Context v x y E F)
    {T : Finset Good} (hT : T ⊆ residual x y E) (hcT : T.card ≤ 3) : value v 1 T ≤ v 1 x := by
  obtain ⟨U,hTU,hUR,hUc⟩ := Finset.exists_subsuperset_card_eq hT hcT
    (show 3 ≤ (residual x y E).card by rw [h.residual_card]; decide)
  exact (value_subset_monotone h.nonnegative 1 hTU).trans (residual_triple_cap_B h hUR hUc).le

end SoleInternal

end Pro22TwoClans
