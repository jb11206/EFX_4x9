import Pro22TwoClans.StaffedOneHigh

/-!
Crossed physical top pads in the two-low own-bank staffed route.
The normalized failures below are obtained from actual complete markets.
                                                
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

structure CrossedStaffedContext (v : Valuation) (x y : Good) (E F : Finset Good)
    (t s r : Good) : Prop where
  nonnegative : Nonnegative v
  distinct : x ≠ y
  favorite : ∀ i, Favorite v i (twoClanAnchors x y i)
  pareto : ParetoStaffedBanks v (twoClanAnchors x y) (pureGoods x y) 0 1 E F
  own0 : value v 0 F ≤ value v 0 E
  own1 : value v 1 E ≤ value v 1 F
  top_mem : t ∈ bankExterior x y E F
  mate_mem : s ∈ bankExterior x y E F
  last_mem : r ∈ bankExterior x y E F
  top_mate : t ≠ s
  top_last : t ≠ r
  mate_last : s ≠ r
  outside_eq : bankExterior x y E F = {t,s,r}
  top0 : ∀ c ∈ bankExterior x y E F, v 0 c ≤ v 0 t
  top1 : ∀ c ∈ bankExterior x y E F, v 1 c ≤ v 1 s
  low0 : value v 0 E ≤ v 0 x + v 0 t
  low1 : value v 1 F ≤ v 1 x + v 1 s
  cross0 : v 0 x + v 0 s < value v 0 E
  cross1 : v 1 x + v 1 t < value v 1 F

theorem CrossedStaffedContext.pure
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r c : Good}
    (h : CrossedStaffedContext v x y E F t s r) (hc : c ∈ bankExterior x y E F) :
    c ∈ pureGoods x y := (Finset.mem_sdiff.mp hc).1

theorem CrossedStaffedContext.not_left
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r c : Good}
    (h : CrossedStaffedContext v x y E F t s r) (hc : c ∈ bankExterior x y E F) : c ∉ E :=
  fun hh => (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_left F hh)

theorem CrossedStaffedContext.not_right
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r c : Good}
    (h : CrossedStaffedContext v x y E F t s r) (hc : c ∈ bankExterior x y E F) : c ∉ F :=
  fun hh => (Finset.mem_sdiff.mp hc).2 (Finset.mem_union_right E hh)

theorem CrossedStaffedContext.swapX
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r : Good}
    (h : CrossedStaffedContext v x y E F t s r) :
    CrossedStaffedContext (swapXVal v) x y F E s t r := by
  have hO : bankExterior x y F E = bankExterior x y E F := by simp [bankExterior,Finset.union_comm]
  refine ⟨fun i g => h.nonnegative _ _,h.distinct,?_,?_,?_,?_,
    by simpa only [hO] using h.mate_mem,by simpa only [hO] using h.top_mem,
    by simpa only [hO] using h.last_mem,h.top_mate.symm,h.mate_last,h.top_last,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i g
    have hh := h.favorite ((Equiv.swap 0 1) i) g
    have he : twoClanAnchors x y ((Equiv.swap 0 1) i) = twoClanAnchors x y i := by
      fin_cases i <;> simp [twoClanAnchors,Equiv.swap_apply_def]
    simpa only [he,swapXVal] using hh
  · simpa [ParetoStaffedBanks,NativePaidPair,swapXVal,value,Equiv.swap_apply_def] using h.pareto.swap
  · simpa [swapXVal,value,Equiv.swap_apply_def] using h.own1
  · simpa [swapXVal,value,Equiv.swap_apply_def] using h.own0
  · rw [hO,h.outside_eq]
    ext c
    simp [or_comm,or_left_comm,or_assoc]
  · intro c hc
    simpa [swapXVal,Equiv.swap_apply_def] using h.top1 c (by simpa only [hO] using hc)
  · intro c hc
    simpa [swapXVal,Equiv.swap_apply_def] using h.top0 c (by simpa only [hO] using hc)
  · simpa [swapXVal,value,Equiv.swap_apply_def] using h.low1
  · simpa [swapXVal,value,Equiv.swap_apply_def] using h.low0
  · simpa [swapXVal,value,Equiv.swap_apply_def] using h.cross1
  · simpa [swapXVal,value,Equiv.swap_apply_def] using h.cross0

theorem CrossedStaffedContext.swapY
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r : Good}
    (h : CrossedStaffedContext v x y E F t s r) :
    CrossedStaffedContext (swapYVal v) x y E F t s r := by
  refine ⟨fun i g => h.nonnegative _ _,h.distinct,?_,?_,?_,?_,
    h.top_mem,h.mate_mem,h.last_mem,h.top_mate,h.top_last,h.mate_last,h.outside_eq,?_,?_,?_,?_,?_,?_⟩
  · intro i g
    have hh := h.favorite ((Equiv.swap 2 3) i) g
    have he : twoClanAnchors x y ((Equiv.swap 2 3) i) = twoClanAnchors x y i := by
      fin_cases i <;> simp [twoClanAnchors,Equiv.swap_apply_def]
    simpa only [he,swapYVal] using hh
  · simpa [ParetoStaffedBanks,NativePaidPair,swapYVal,value,Equiv.swap_apply_def] using h.pareto
  · simpa [swapYVal,value,Equiv.swap_apply_def] using h.own0
  · simpa [swapYVal,value,Equiv.swap_apply_def] using h.own1
  · intro c hc
    simpa [swapYVal,Equiv.swap_apply_def] using h.top0 c hc
  · intro c hc
    simpa [swapYVal,Equiv.swap_apply_def] using h.top1 c hc
  · simpa [swapYVal,value,Equiv.swap_apply_def] using h.low0
  · simpa [swapYVal,value,Equiv.swap_apply_def] using h.low1
  · simpa [swapYVal,value,Equiv.swap_apply_def] using h.cross0
  · simpa [swapYVal,value,Equiv.swap_apply_def] using h.cross1

theorem CrossedStaffedContext.pair_value
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r c : Good}
    (h : CrossedStaffedContext v x y E F t s r) (hc : c ∈ bankExterior x y E F) (i : Agent) :
    value v i ({x,c} : Finset Good) = v i x + v i c := by
  have hcx : c ≠ x := (mem_pureGoods.mp (h.pure hc)).1
  simp [value,hcx.symm]

theorem CrossedStaffedContext.pair_card
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r c : Good}
    (h : CrossedStaffedContext v x y E F t s r) (hc : c ∈ bankExterior x y E F) :
    ({x,c} : Finset Good).card = 2 := by
  have hcx : c ≠ x := (mem_pureGoods.mp (h.pure hc)).1
  simp [Finset.card_insert_of_notMem,hcx.symm]

theorem CrossedStaffedContext.pair_floor
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r c : Good}
    (h : CrossedStaffedContext v x y E F t s r) (hc : c ∈ bankExterior x y E F) (i : Agent) :
    v i x ≤ value v i ({x,c} : Finset Good) := by
  rw [h.pair_value hc]
  linarith [h.nonnegative i c]

theorem CrossedStaffedContext.left_rank
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r c e : Good}
    (h : CrossedStaffedContext v x y E F t s r) (hc : c ∈ bankExterior x y E F) (he : e ∈ E) :
    v 0 c ≤ v 0 e := pareto_staffed_atom_ge_spare h.pareto (h.pure hc)
      (h.not_left hc) (h.not_right hc) he

theorem CrossedStaffedContext.right_rank
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r c f : Good}
    (h : CrossedStaffedContext v x y E F t s r) (hc : c ∈ bankExterior x y E F) (hf : f ∈ F) :
    v 1 c ≤ v 1 f := pareto_staffed_atom_ge_spare h.pareto.swap (h.pure hc)
      (h.not_right hc) (h.not_left hc) hf

theorem CrossedStaffedContext.y_left
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r c : Good}
    (h : CrossedStaffedContext v x y E F t s r) (hno : ¬ HasCompleteEFX v)
    (hc : c ∈ bankExterior x y E F) (j : Agent) (hj : j = 2 ∨ j = 3) :
    HeadBound v j (insert c E) (v j y) :=
  (staffed_opposite_padded_bank_caps h.nonnegative h.distinct h.favorite hno
    h.pareto.1 h.pareto.2.1 h.pareto.2.2.1 j hj hc).1

theorem CrossedStaffedContext.y_right
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r c : Good}
    (h : CrossedStaffedContext v x y E F t s r) (hno : ¬ HasCompleteEFX v)
    (hc : c ∈ bankExterior x y E F) (j : Agent) (hj : j = 2 ∨ j = 3) :
    HeadBound v j (insert c F) (v j y) :=
  (staffed_opposite_padded_bank_caps h.nonnegative h.distinct h.favorite hno
    h.pareto.1 h.pareto.2.1 h.pareto.2.2.1 j hj hc).2

theorem CrossedStaffedContext.top_pair_left
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r c : Good}
    (h : CrossedStaffedContext v x y E F t s r) (hc : c ∈ bankExterior x y E F) :
    Buys v 0 ({x,t} : Finset Good) (insert c E) := by
  apply head_insert_pair_le 0 h.pareto.1.2.1 c (h.not_left hc) _
    (by simpa only [h.pair_value h.top_mem] using h.low0)
  intro d hd
  rw [h.pair_value h.top_mem]
  linarith [(show v 0 d ≤ v 0 x from h.favorite 0 d),h.top0 c hc]

theorem CrossedStaffedContext.top_pair_right
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r c : Good}
    (h : CrossedStaffedContext v x y E F t s r) (hc : c ∈ bankExterior x y E F) :
    Buys v 0 ({x,t} : Finset Good) (insert c F) := by
  apply head_insert_pair_le 0 h.pareto.2.1.2.1 c (h.not_right hc) _
    (by rw [h.pair_value h.top_mem]; exact h.own0.trans h.low0)
  intro d hd
  rw [h.pair_value h.top_mem]
  linarith [(show v 0 d ≤ v 0 x from h.favorite 0 d),h.top0 c hc]

theorem CrossedStaffedContext.top_right_buys_left
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r c : Good}
    (h : CrossedStaffedContext v x y E F t s r) (hc : c ∈ bankExterior x y E F) :
    Buys v 1 (insert s F) (insert c E) := by
  have hFsub : value v 1 F ≤ value v 1 (insert s F) :=
    value_subset_monotone h.nonnegative 1 (Finset.subset_insert _ _)
  apply head_insert_pair_le 1 h.pareto.1.2.1 c (h.not_left hc) _ (h.own1.trans hFsub)
  intro d hd
  rw [value_insert v 1 s F (h.not_right h.mate_mem)]
  linarith [(show v 1 d ≤ v 1 x from h.favorite 1 d),h.top1 c hc,(show v 1 x ≤ value v 1 F from h.pareto.2.1.2.2)]

theorem CrossedStaffedContext.cross_left_buys_right
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r c : Good}
    (h : CrossedStaffedContext v x y E F t s r) (hc : c ∈ bankExterior x y E F) :
    Buys v 0 (insert c E) (insert s F) := by
  have hEsub : value v 0 E ≤ value v 0 (insert c E) :=
    value_subset_monotone h.nonnegative 0 (Finset.subset_insert _ _)
  apply head_insert_pair_le 0 h.pareto.2.1.2.1 s (h.not_right h.mate_mem) _ (h.own0.trans hEsub)
  intro d hd
  have hh := h.cross0.le.trans hEsub
  linarith [(show v 0 d ≤ v 0 x from h.favorite 0 d)]

theorem CrossedStaffedContext.failure_right_zero
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r : Good}
    (h : CrossedStaffedContext v x y E F t s r) (hno : ¬ HasCompleteEFX v) :
    ¬ HeadBound v 2 (insert s F)
      (max (value v 2 (insert r E)) (value v 2 ({x,t} : Finset Good))) := by
  intro hgate
  let P := insert r E
  let Q := insert s F
  let N : Finset Good := {x,t}
  have hstock : Complete (![P,Q,N,{y}] : Agent → Finset Good) := by
    apply staffed_padded_split_partition h.distinct h.pareto.1.1 h.pareto.2.1.1
      h.pareto.1.2.1 h.pareto.2.1.2.1 h.pareto.2.2.1 h.top_mem h.last_mem h.mate_mem
      h.top_last h.top_mate h.mate_last.symm
    rw [h.outside_eq]
    ext c
    simp [or_comm,or_left_comm,or_assoc]
  have hPfloor : v 0 x ≤ value v 0 P := h.pareto.1.2.2.trans
    (value_subset_monotone h.nonnegative 0 (Finset.subset_insert _ _))
  have hQfloor : v 1 x ≤ value v 1 Q := h.pareto.2.1.2.2.trans
    (value_subset_monotone h.nonnegative 1 (Finset.subset_insert _ _))
  apply hno
  exact two_offer_pair_market h.nonnegative P N Q y (complete_swap_middle hstock)
    (buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0) (h.pair_card h.top_mem).le hPfloor)
    (h.top_pair_left h.last_mem) (h.cross_left_buys_right h.last_mem)
    (h.top_pair_right h.mate_mem) (h.top_right_buys_left h.last_mem)
    (buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) (h.pair_card h.top_mem).le hQfloor)
    hgate (h.y_left hno h.last_mem 3 (Or.inr rfl))
    (small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) N (h.pair_card h.top_mem).le)
    (h.y_right hno h.mate_mem 3 (Or.inr rfl))

theorem CrossedStaffedContext.failure_right
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r : Good}
    (h : CrossedStaffedContext v x y E F t s r) (hno : ¬ HasCompleteEFX v)
    (j : Agent) (hj : j = 2 ∨ j = 3) :
    ¬ HeadBound v j (insert s F)
      (max (value v j (insert r E)) (value v j ({x,t} : Finset Good))) := by
  rcases hj with rfl | rfl
  · exact h.failure_right_zero hno
  · have hn' : ¬ HasCompleteEFX (swapYVal v) :=
      fun hh => hno (unpermute_rows_complete_efx (Equiv.swap 2 3) hh)
    simpa [HeadBound,swapYVal,value,Equiv.swap_apply_def] using h.swapY.failure_right_zero hn'

theorem CrossedStaffedContext.failure_left
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r : Good}
    (h : CrossedStaffedContext v x y E F t s r) (hno : ¬ HasCompleteEFX v)
    (j : Agent) (hj : j = 2 ∨ j = 3) :
    ¬ HeadBound v j (insert t E)
      (max (value v j (insert r F)) (value v j ({x,s} : Finset Good))) := by
  have hn' : ¬ HasCompleteEFX (swapXVal v) :=
    fun hh => hno (unpermute_rows_complete_efx (Equiv.swap 0 1) hh)
  have hh := h.swapX.failure_right hn' j hj
  rcases hj with rfl | rfl <;> simpa [HeadBound,swapXVal,value,Equiv.swap_apply_def] using hh

theorem CrossedStaffedContext.failure_both_zero
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r : Good}
    (h : CrossedStaffedContext v x y E F t s r) (hno : ¬ HasCompleteEFX v) :
    ¬ (Buys v 2 ({x,r} : Finset Good) (insert t E) ∧
      Buys v 2 ({x,r} : Finset Good) (insert s F)) := by
  rintro ⟨hC0,hC1⟩
  have hO : bankExterior x y E F = {r,t,s} := by
    rw [h.outside_eq]
    ext c
    simp [or_comm,or_left_comm,or_assoc]
  have hstock := staffed_padded_split_partition h.distinct h.pareto.1.1 h.pareto.2.1.1
    h.pareto.1.2.1 h.pareto.2.1.2.1 h.pareto.2.2.1 h.last_mem h.top_mem h.mate_mem
    h.top_last.symm h.mate_last.symm h.top_mate hO
  have hEfloor : v 0 x ≤ value v 0 (insert t E) := h.pareto.1.2.2.trans
    (value_subset_monotone h.nonnegative 0 (Finset.subset_insert _ _))
  have hFfloor : v 1 x ≤ value v 1 (insert s F) := h.pareto.2.1.2.2.trans
    (value_subset_monotone h.nonnegative 1 (Finset.subset_insert _ _))
  apply hno
  exact complete_three_buys h.nonnegative (insert t E) (insert s F) ({x,r} : Finset Good) y hstock
    (h.cross_left_buys_right h.top_mem)
    (buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0) (h.pair_card h.last_mem).le hEfloor)
    (h.top_right_buys_left h.top_mem)
    (buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) (h.pair_card h.last_mem).le hFfloor)
    hC0 hC1 (h.y_left hno h.top_mem 3 (Or.inr rfl)) (h.y_right hno h.mate_mem 3 (Or.inr rfl))
    (small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) _ (h.pair_card h.last_mem).le)

theorem CrossedStaffedContext.failure_both
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r : Good}
    (h : CrossedStaffedContext v x y E F t s r) (hno : ¬ HasCompleteEFX v)
    (j : Agent) (hj : j = 2 ∨ j = 3) :
    ¬ (Buys v j ({x,r} : Finset Good) (insert t E) ∧
      Buys v j ({x,r} : Finset Good) (insert s F)) := by
  rcases hj with rfl | rfl
  · exact h.failure_both_zero hno
  · have hn' : ¬ HasCompleteEFX (swapYVal v) :=
      fun hh => hno (unpermute_rows_complete_efx (Equiv.swap 2 3) hh)
    simpa [Buys,HeadBound,swapYVal,value,Equiv.swap_apply_def] using h.swapY.failure_both_zero hn'

theorem CrossedStaffedContext.variant_left_zero
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r : Good}
    (h : CrossedStaffedContext v x y E F t s r) (hno : ¬ HasCompleteEFX v)
    (hB : Buys v 1 (insert r F) (insert s E)) (horder : v 2 t ≤ v 2 s) :
    HasCompleteEFX v := by
  have hfail := h.failure_left hno 2 (Or.inl rfl)
  change ¬ (∀ g ∈ insert t E, value v 2 ((insert t E).erase g) ≤
    max (value v 2 (insert r F)) (value v 2 ({x,s} : Finset Good))) at hfail
  push_neg at hfail
  obtain ⟨g,hg,hdebt⟩ := hfail
  have hwhole : value v 2 (insert t E) ≤ value v 2 (insert s E) := by
    rw [value_insert v 2 t E (h.not_left h.top_mem),value_insert v 2 s E (h.not_left h.mate_mem)]
    linarith
  have hbudget : max (value v 2 (insert r F)) (value v 2 ({x,s} : Finset Good)) <
      value v 2 (insert s E) := hdebt.trans_le ((value_erase_le v h.nonnegative 2 _ g hg).trans hwhole)
  have hCraw : value v 2 (insert r F) ≤ value v 2 (insert s E) := (le_max_left _ _).trans hbudget.le
  have hCpair : value v 2 ({x,t} : Finset Good) ≤ value v 2 (insert s E) := by
    have hs := (le_max_right _ _).trans hbudget.le
    rw [h.pair_value h.top_mem]
    rw [h.pair_value h.mate_mem] at hs
    linarith
  have hstock := staffed_padded_split_partition h.distinct h.pareto.1.1 h.pareto.2.1.1
    h.pareto.1.2.1 h.pareto.2.1.2.1 h.pareto.2.2.1 h.top_mem h.mate_mem h.last_mem
    h.top_mate h.top_last h.mate_last h.outside_eq
  have hFfloor : v 1 x ≤ value v 1 (insert r F) := h.pareto.2.1.2.2.trans
    (value_subset_monotone h.nonnegative 1 (Finset.subset_insert _ _))
  exact complete_three_buys h.nonnegative ({x,t} : Finset Good) (insert r F) (insert s E) y
    (complete_swap_first (complete_cycle_three hstock))
    (h.top_pair_right h.last_mem) (h.top_pair_left h.mate_mem)
    (buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1) (h.pair_card h.top_mem).le hFfloor)
    hB (buys_of_whole_le h.nonnegative 2 hCpair) (buys_of_whole_le h.nonnegative 2 hCraw)
    (small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) _ (h.pair_card h.top_mem).le)
    (h.y_right hno h.last_mem 3 (Or.inr rfl)) (h.y_left hno h.mate_mem 3 (Or.inr rfl))

theorem CrossedStaffedContext.variant_left
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r : Good}
    (h : CrossedStaffedContext v x y E F t s r) (hno : ¬ HasCompleteEFX v)
    (hB : Buys v 1 (insert r F) (insert s E))
    (j : Agent) (hj : j = 2 ∨ j = 3) (horder : v j t ≤ v j s) : HasCompleteEFX v := by
  rcases hj with rfl | rfl
  · exact h.variant_left_zero hno hB horder
  · have hn' : ¬ HasCompleteEFX (swapYVal v) :=
      fun hh => hno (unpermute_rows_complete_efx (Equiv.swap 2 3) hh)
    apply unpermute_rows_complete_efx (Equiv.swap 2 3)
    apply h.swapY.variant_left_zero hn'
    · simpa [Buys,HeadBound,swapYVal,value,Equiv.swap_apply_def] using hB
    · simpa [swapYVal,Equiv.swap_apply_def] using horder

theorem CrossedStaffedContext.variant_right
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r : Good}
    (h : CrossedStaffedContext v x y E F t s r) (hno : ¬ HasCompleteEFX v)
    (hA : Buys v 0 (insert r E) (insert t F))
    (j : Agent) (hj : j = 2 ∨ j = 3) (horder : v j s ≤ v j t) : HasCompleteEFX v := by
  have hn' : ¬ HasCompleteEFX (swapXVal v) :=
    fun hh => hno (unpermute_rows_complete_efx (Equiv.swap 0 1) hh)
  apply unpermute_rows_complete_efx (Equiv.swap 0 1)
  apply h.swapX.variant_left hn' (by simpa [Buys,HeadBound,swapXVal,value,Equiv.swap_apply_def] using hA) j hj
  rcases hj with rfl | rfl <;> simpa [swapXVal,Equiv.swap_apply_def] using horder

/-- The two physically crossed variants cannot both fail at their
remaining X buyer: the actual two offending heads improve both banks. -/
theorem CrossedStaffedContext.variants
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r : Good}
    (h : CrossedStaffedContext v x y E F t s r) :
    Buys v 1 (insert r F) (insert s E) ∨ Buys v 0 (insert r E) (insert t F) := by
  classical
  by_cases hB : Buys v 1 (insert r F) (insert s E)
  · exact Or.inl hB
  by_cases hA : Buys v 0 (insert r E) (insert t F)
  · exact Or.inr hA
  exfalso
  have hbadB : ¬ (∀ e ∈ E, v 1 s + v 1 e ≤ value v 1 (insert r F)) := by
    intro hall
    exact hB (head_insert_pair_le 1 h.pareto.1.2.1 s (h.not_left h.mate_mem) _
      (h.own1.trans (value_subset_monotone h.nonnegative 1 (Finset.subset_insert _ _))) hall)
  have hbadA : ¬ (∀ f ∈ F, v 0 t + v 0 f ≤ value v 0 (insert r E)) := by
    intro hall
    exact hA (head_insert_pair_le 0 h.pareto.2.1.2.1 t (h.not_right h.top_mem) _
      (h.own0.trans (value_subset_monotone h.nonnegative 0 (Finset.subset_insert _ _))) hall)
  push_neg at hbadB hbadA
  obtain ⟨e,he,heval⟩ := hbadB
  obtain ⟨f,hf,hfval⟩ := hbadA
  have hft : f ≠ t := fun hh => h.not_right h.top_mem (hh ▸ hf)
  have hes : e ≠ s := fun hh => h.not_left h.mate_mem (hh ▸ he)
  have hfs : f ≠ s := fun hh => h.not_right h.mate_mem (hh ▸ hf)
  have het : e ≠ t := fun hh => h.not_left h.top_mem (hh ▸ he)
  have hef : e ≠ f := fun hh => Finset.disjoint_left.mp h.pareto.2.2.1 he (hh.symm ▸ hf)
  have hCval : value v 0 E < value v 0 ({f,t} : Finset Good) := by
    rw [value_insert v 0 r E (h.not_left h.last_mem)] at hfval
    rw [show value v 0 ({f,t} : Finset Good) = v 0 f + v 0 t by simp [value,hft]]
    linarith [h.nonnegative 0 r]
  have hDval : value v 1 F < value v 1 ({e,s} : Finset Good) := by
    rw [value_insert v 1 r F (h.not_right h.last_mem)] at heval
    rw [show value v 1 ({e,s} : Finset Good) = v 1 e + v 1 s by simp [value,hes]]
    linarith [h.nonnegative 1 r]
  have hC : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 ({f,t} : Finset Good) :=
    ⟨Finset.insert_subset_iff.mpr ⟨h.pareto.2.1.1 hf,Finset.singleton_subset_iff.mpr (h.pure h.top_mem)⟩,
      by simp [Finset.card_insert_of_notMem,hft],h.pareto.1.2.2.trans hCval.le⟩
  have hD : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 ({e,s} : Finset Good) :=
    ⟨Finset.insert_subset_iff.mpr ⟨h.pareto.1.1 he,Finset.singleton_subset_iff.mpr (h.pure h.mate_mem)⟩,
      by simp [Finset.card_insert_of_notMem,hes],h.pareto.2.1.2.2.trans hDval.le⟩
  have hCD : Disjoint ({f,t} : Finset Good) ({e,s} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro c hc hc'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc hc'
    have hts := h.top_mate
    aesop
  have heq := (h.pareto.2.2.2 _ _ hC hD hCD hCval.le hDval.le).1
  exact (ne_of_lt hCval) heq.symm

theorem CrossedStaffedContext.raw_left_stock
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r c : Good}
    (h : CrossedStaffedContext v x y E F t s r) (hc : c ∈ bankExterior x y E F) :
    Complete (![insert x ((bankExterior x y E F).erase c),insert c F,E,{y}] : Agent → Finset Good) := by
  have old := staffed_bank_partition h.distinct h.pareto.1.1 h.pareto.2.1.1
    h.pareto.1.2.1 h.pareto.2.1.2.1 h.pareto.2.2.1
  have hh := complete_move_middle_atom old (Finset.mem_insert_of_mem hc)
  have hcx : c ≠ x := (mem_pureGoods.mp (h.pure hc)).1
  have he : (insert x (bankExterior x y E F)).erase c = insert x ((bankExterior x y E F).erase c) := by
    ext a
    simp only [Finset.mem_erase,Finset.mem_insert]
    aesop
  simpa only [he] using complete_swap_first (complete_cycle_three hh)

theorem CrossedStaffedContext.y_mixed
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r c : Good}
    (h : CrossedStaffedContext v x y E F t s r) (hno : ¬ HasCompleteEFX v)
    (hc : c ∈ bankExterior x y E F) (j : Agent) (hj : j = 2 ∨ j = 3) :
    HeadBound v j (insert x ((bankExterior x y E F).erase c)) (v j y) := by
  apply staffed_opposite_mixed_triple_cap h.nonnegative h.distinct h.favorite hno
    h.pareto.1 h.pareto.2.1 h.pareto.2.2.1 j hj (Finset.erase_subset _ _)
  have hOc := staffed_exterior_card h.distinct h.pareto.1.1 h.pareto.2.1.1
    h.pareto.1.2.1 h.pareto.2.1.2.1 h.pareto.2.2.1
  rw [Finset.card_erase_of_mem hc,hOc]

theorem CrossedStaffedContext.y_pure_triple
    {v : Valuation} {x y : Good} {E F : Finset Good} {t s r : Good}
    (h : CrossedStaffedContext v x y E F t s r) (hno : ¬ HasCompleteEFX v)
    (j : Agent) (hj : j = 2 ∨ j = 3) {T : Finset Good}
    (hT : T ⊆ pureGoods x y) (hTc : T.card = 3) (hd : Disjoint T E ∨ Disjoint T F) :
    HeadBound v j T (v j y) := by
  intro c hc
  apply (staffed_opposite_disjoint_pair_cap h.nonnegative h.distinct h.favorite hno
    h.pareto.1 h.pareto.2.1 j hj ((Finset.erase_subset _ _).trans hT) ?_ ?_).le
  · rw [Finset.card_erase_of_mem hc,hTc]
  · rcases hd with hd | hd
    · exact Or.inl (hd.mono_left (Finset.erase_subset _ _))
    · exact Or.inr (hd.mono_left (Finset.erase_subset _ _))

end Pro22TwoClans
