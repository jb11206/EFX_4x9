import Pro22TwoClans.OneDefectScalarTrials

/-!
Original-price restoration of the actual D-paid four-head outlet in a
2/5 C-scalar cut. Every top-pair omission and final three-head is a real
physical deletion. UNCHECKED pending the pinned replay.
-/

set_option maxHeartbeats 7000000
set_option maxRecDepth 5000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird

namespace OneDefect

theorem scalar_short_native_stock
    {v : Valuation} {x y t a : Good} {P W : Finset Good}
    (h : Context v x y) (d : ScalarTwoFive v x y P W)
    (ht : t ∈ W) (ha : a ∈ insert t P) :
    Complete (![((insert t P).erase a),{x},{y,a},W.erase t] : Agent → Finset Good) := by
  have hc : Complete (![insert t P,{x},{y},W.erase t] : Agent → Finset Good) :=
    complete_swap_last (complete_swap_first
      (pure_partition_complete h.distinct (d.stock.transfer ht)))
  have hm := complete_movePhysical hc (by decide : (0 : Agent) ≠ 2) ha
  have he : movePhysical
      (![insert t P,{x},{y},W.erase t] : Agent → Finset Good) 0 2 a =
      (![((insert t P).erase a),{x},{y,a},W.erase t] : Agent → Finset Good) := by
    funext i
    fin_cases i <;> simp [movePhysical,Finset.pair_comm]
  simpa only [he] using hm

theorem scalar_width_native_stock
    {v : Valuation} {x y a : Good} {P W : Finset Good}
    (h : Context v x y) (d : ScalarTwoFive v x y P W) (ha : a ∈ W) :
    Complete (![P,{x},W.erase a,{y,a}] : Agent → Finset Good) := by
  have hc : Complete (![P,{x},W,{y}] : Agent → Finset Good) :=
    complete_swap_first (pure_partition_complete h.distinct d.stock)
  have hh := complete_move_last_atom hc ha
  have he : (![P,{x},W.erase a,insert a ({y} : Finset Good)] : Agent → Finset Good) =
      (![P,{x},W.erase a,{y,a}] : Agent → Finset Good) := by
    funext i
    fin_cases i <;> simp [Finset.pair_comm]
  simpa only [he] using hh

theorem scalar_D_pair_spend
    {v : Valuation} {x y t a : Good} {P W : Finset Good}
    (h : Context v x y) (d : ScalarTwoFive v x y P W)
    (hno : ¬ HasCompleteEFX v) (ht : t ∈ W) (ha : a ∈ insert t P)
    (hpaid : v 3 y < value v 3 (W.erase t))
    (hEfloor : v 2 y < value v 2 ((insert t P).erase a))
    (hEU : value v 2 (W.erase t) < value v 2 ((insert t P).erase a))
    (hyE : value v 0 ((insert t P).erase a) ≤ v 0 y) :
    HasCompleteEFX v := by
  let E := (insert t P).erase a
  let U := W.erase t
  have hs := d.stock.transfer ht
  have haL : a ∈ pureGoods x y := hs.left_subset ha
  have hay := (mem_pureGoods.mp haL).2
  have hQc : (insert t P).card = 3 := by
    rw [Finset.card_insert_of_notMem (d.not_short ht),d.short_card]
  have hEc : E.card = 2 := by rw [Finset.card_erase_of_mem ha,hQc]
  have hUc : U.card = 4 := by rw [Finset.card_erase_of_mem ht,d.wide_card]
  have hgain := two_five_whole_gain h d hno 0 (Or.inl rfl) ht
  have hvalQ : value v 0 (insert t P) = v 0 a + value v 0 E :=
    value_erase v 0 a (insert t P) ha
  have hN : value v 0 ({y,a} : Finset Good) = v 0 y + v 0 a := by
    simp [value,hay.symm]
  have hQleN : value v 0 (insert t P) ≤ value v 0 ({y,a} : Finset Good) := by
    linarith
  have hEleN : value v 0 E ≤ value v 0 ({y,a} : Finset Good) := by
    linarith [h.nonnegative 0 a]
  have hCpair : Buys v 2 E ({y,a} : Finset Good) :=
    buys_pair_from_native_floor h.nonnegative 2 y (h.favorite 2)
      Finset.card_le_two hEfloor.le
  apply complete_bare_X_direct h.nonnegative x {y,a} E U
    (complete_swap_active (scalar_short_native_stock h d ht ha))
    (buys_of_whole_le h.nonnegative 0 hEleN)
    (buys_of_whole_le h.nonnegative 0 (hgain.le.trans hQleN))
    hCpair (buys_of_whole_le h.nonnegative 2 hEU.le)
    (buys_pair_from_native_floor h.nonnegative 3 y (h.favorite 3)
      Finset.card_le_two hpaid.le)
    (buys_pair_from_native_floor h.nonnegative 3 y (h.favorite 3) hEc.le hpaid.le)
    (small_bundle_head_le_favorite v h.nonnegative 1 x (h.favorite 1)
      {y,a} Finset.card_le_two)
    (small_bundle_head_le_favorite v h.nonnegative 1 x (h.favorite 1) E hEc.le)
    ((d.width_caps 1 (by decide)).head (Finset.erase_subset _ _) (by rw [hUc]))

/-- The true top pair at X may be spent directly when the original
native C pair buys the D bank's actual head. -/
theorem scalar_D_top_pair_native
    {v : Valuation} {x y t b : Good} {P W : Finset Good}
    (h : Context v x y) (d : ScalarTwoFive v x y P W)
    (hno : ¬ HasCompleteEFX v) (ht : t ∈ W)
    (hb : SoleInternal.BestHead v 0 (insert t P) b)
    (hpaid : v 3 y < value v 3 (W.erase t))
    (hyF : v 0 y < value v 0 ((insert t P).erase b))
    (hCU : Buys v 2 ({y,b} : Finset Good) (W.erase t)) :
    HasCompleteEFX v := by
  let F := (insert t P).erase b
  let U := W.erase t
  have hs := d.stock.transfer ht
  have hbL := hs.left_subset hb.omitted
  have hby := (mem_pureGoods.mp hbL).2
  have hQc : (insert t P).card = 3 := by
    rw [Finset.card_insert_of_notMem (d.not_short ht),d.short_card]
  have hFc : F.card = 2 := by rw [Finset.card_erase_of_mem hb.omitted,hQc]
  have hUc : U.card = 4 := by rw [Finset.card_erase_of_mem ht,d.wide_card]
  have hFwidth : HeadBound v 0 W (value v 0 F) :=
    fun g hg => (two_five_top_beats_width h d hno 0 (Or.inl rfl) ht hb g hg).le
  have hFU : Buys v 0 F U :=
    SoleInternal.head_subset_bound h.nonnegative hFwidth (Finset.erase_subset _ _)
  have hbF : v 0 b ≤ value v 0 F := hb.omitted_le h.nonnegative (by rw [hQc]; decide)
  have hCfloor : v 2 y ≤ value v 2 ({y,b} : Finset Good) :=
    atom_le h.nonnegative 2 (by simp)
  apply complete_bare_X_direct h.nonnegative x F {y,b} U
    (scalar_short_native_stock h d ht hb.omitted)
    (pair_buys 0 hby.symm hyF.le hbF) hFU
    (buys_pair_from_native_floor h.nonnegative 2 y (h.favorite 2) hFc.le hCfloor)
    hCU
    (buys_pair_from_native_floor h.nonnegative 3 y (h.favorite 3) hFc.le hpaid.le)
    (buys_pair_from_native_floor h.nonnegative 3 y (h.favorite 3) Finset.card_le_two hpaid.le)
    (small_bundle_head_le_favorite v h.nonnegative 1 x (h.favorite 1) F hFc.le)
    (small_bundle_head_le_favorite v h.nonnegative 1 x (h.favorite 1) {y,b} Finset.card_le_two)
    ((d.width_caps 1 (by decide)).head (Finset.erase_subset _ _) (by rw [hUc]))

/-- Last scalar restoration: C spends a true three-head and recovers
the original spare; the resulting width is exactly W minus its omission. -/
theorem scalar_D_last_spend
    {v : Valuation} {x y t a : Good} {P W : Finset Good}
    (h : Context v x y) (d : ScalarTwoFive v x y P W) (ht : t ∈ W)
    (ha : a ∈ W.erase t)
    (hpaidC : value v 2 ({y,t} : Finset Good) < value v 2 ((W.erase t).erase a))
    (hPwidth : HeadBound v 0 W (value v 0 P))
    (hyP : v 0 y < value v 0 P) : HasCompleteEFX v := by
  have haW := Finset.mem_of_mem_erase ha
  have haL := d.stock.right_subset haW
  have hay := (mem_pureGoods.mp haL).2
  have hQsub : (W.erase t).erase a ⊆ W.erase a := by
    intro g hg
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hg).1,
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg)⟩
  have hCfloor : v 2 y ≤ value v 2 (W.erase a) := by
    exact (atom_le h.nonnegative 2 (by simp : y ∈ ({y,t} : Finset Good))).trans
      (hpaidC.le.trans (value_subset_monotone h.nonnegative 2 hQsub))
  have haP : v 0 a ≤ value v 0 P :=
    atom_le_of_heads h.nonnegative 0 (by rw [d.wide_card]; decide) hPwidth haW
  have hDfloor : v 3 y ≤ value v 3 ({y,a} : Finset Good) :=
    atom_le h.nonnegative 3 (by simp)
  have hCc : (W.erase a).card = 4 := by rw [Finset.card_erase_of_mem haW,d.wide_card]
  apply complete_bare_X_direct h.nonnegative x P (W.erase a) {y,a}
    (scalar_width_native_stock h d haW)
    (SoleInternal.head_subset_bound h.nonnegative hPwidth (Finset.erase_subset _ _))
    (pair_buys 0 hay.symm hyP.le haP)
    (buys_pair_from_native_floor h.nonnegative 2 y (h.favorite 2) d.short_card.le hCfloor)
    (buys_pair_from_native_floor h.nonnegative 2 y (h.favorite 2) Finset.card_le_two hCfloor)
    (buys_pair_from_native_floor h.nonnegative 3 y (h.favorite 3) d.short_card.le hDfloor)
    (fun g hg => ((d.width_caps 3 (by decide)).head
      (Finset.erase_subset _ _) (by rw [hCc]) g hg).trans hDfloor)
    (small_bundle_head_le_favorite v h.nonnegative 1 x (h.favorite 1) P d.short_card.le)
    ((d.width_caps 1 (by decide)).head (Finset.erase_subset _ _) (by rw [hCc]))
    (small_bundle_head_le_favorite v h.nonnegative 1 x (h.favorite 1) {y,a} Finset.card_le_two)

/-- Complete restoration of every actual D-paid four-head outlet of
the C-scalar 2/5 router, at the original exceptional-row valuation. -/
theorem scalar_D_four_restore
    {v : Valuation} {x y t : Good} {P W : Finset Good}
    (h : Context v x y) (d : ScalarTwoFive v x y P W)
    (hno : ¬ HasCompleteEFX v) (ht : t ∈ W)
    (hpaid : v 3 y < value v 3 (W.erase t)) : HasCompleteEFX v := by
  classical
  let Q := insert t P
  let U := W.erase t
  have hs : ScalarStock (pureGoods x y) Q U := d.stock.transfer ht
  have hQc : Q.card = 3 := by
    rw [Finset.card_insert_of_notMem (d.not_short ht),d.short_card]
  have hUc : U.card = 4 := by rw [Finset.card_erase_of_mem ht,d.wide_card]
  have hgain : value v 0 U < value v 0 Q :=
    two_five_whole_gain h d hno 0 (Or.inl rfl) ht
  have hBQ : HeadBound v 1 Q (v 1 x) :=
    (h.pairCap 1 (by decide)).head hs.left_subset (by rw [hQc])
  have hBU : HeadBound v 1 U (v 1 x) :=
    (d.width_caps 1 (by decide)).head (Finset.erase_subset _ _) (by rw [hUc])
  have hDQ : HeadBound v 3 Q (v 3 y) :=
    (h.pairCap 3 (by decide)).head hs.left_subset (by rw [hQc])
  have hDU : HeadBound v 3 U (v 3 y) :=
    (d.width_caps 3 (by decide)).head (Finset.erase_subset _ _) (by rw [hUc])
  by_cases hCU : Buys v 2 U Q
  · exact pure_two_active_complete h hs (buys_of_whole_le h.nonnegative 0 hgain.le)
      hCU ⟨hBQ,hBU⟩ ⟨hDQ,hDU⟩
  obtain ⟨a,ha⟩ := SoleInternal.exists_best_head v 2 Q
    ⟨t,Finset.mem_insert_self _ _⟩
  let E := Q.erase a
  have hEsub : E ⊆ Q := Finset.erase_subset _ _
  have hEc : E.card = 2 := by rw [Finset.card_erase_of_mem ha.omitted,hQc]
  have hEU : value v 2 U < value v 2 E := by
    by_contra! hh
    exact hCU (fun g hg => (ha.bound g hg).trans hh)
  by_cases hEy : value v 2 E ≤ v 2 y
  · have hstock : Complete (![Q,{x},{y},U] : Agent → Finset Good) :=
      complete_swap_last (complete_swap_first (pure_partition_complete h.distinct hs))
    apply complete_bare_X_direct h.nonnegative x Q {y} U hstock
      (singleton_buys h.nonnegative 0 Q y)
      (buys_of_whole_le h.nonnegative 0 hgain.le)
    · intro g hg
      simpa [value] using (ha.bound g hg).trans hEy
    · intro g hg
      simpa [value] using (value_erase_le v h.nonnegative 2 U g hg).trans (hEU.le.trans hEy)
    · exact fun g hg => (hDQ g hg).trans hpaid.le
    · exact singleton_buys h.nonnegative 3 U y
    · exact hBQ
    · intro g hg
      obtain rfl := Finset.mem_singleton.mp hg
      simpa [value] using h.nonnegative 1 x
    · exact hBU
  have hEhigh := lt_of_not_ge hEy
  by_cases hyE : value v 0 E ≤ v 0 y
  · exact scalar_D_pair_spend h d hno ht ha.omitted hpaid hEhigh hEU hyE
  have hyE' := lt_of_not_ge hyE
  obtain ⟨b,hb⟩ := SoleInternal.exists_best_head v 0 Q
    ⟨t,Finset.mem_insert_self _ _⟩
  let F := Q.erase b
  have hEF : value v 0 E ≤ value v 0 F :=
    SoleInternal.proper_subset_head_bound h.nonnegative hb.bound hEsub (by rw [hEc,hQc]; decide)
  have hyF : v 0 y < value v 0 F := hyE'.trans_le hEF
  by_cases hbP : b ∈ P
  · have hCpairP : value v 2 P ≤ value v 2 ({y,b} : Finset Good) := by
      have hrem : (P.erase b).card = 1 := by
        rw [Finset.card_erase_of_mem hbP,d.short_card]
      obtain ⟨c,hc⟩ := Finset.card_eq_one.mp hrem
      have hv := value_erase v 2 b P hbP
      have hvE : value v 2 (P.erase b) = v 2 c := by simp [hc,value]
      have hcf : v 2 c ≤ v 2 y := h.favorite 2 c
      have hby := (mem_pureGoods.mp (d.stock.left_subset hbP)).2
      rw [show value v 2 ({y,b} : Finset Good) = v 2 y + v 2 b by
        simp only [value,Finset.sum_pair hby.symm]]
      linarith
    have hCU' : Buys v 2 ({y,b} : Finset Good) U :=
      fun g hg => (SoleInternal.head_subset_bound h.nonnegative d.scalar.2 (Finset.erase_subset t W) g hg).trans hCpairP
    exact scalar_D_top_pair_native h d hno ht hb hpaid hyF hCU'
  have hbt : b = t := (Finset.mem_insert.mp hb.omitted).resolve_right hbP
  subst b
  have hF : F = P := by simp [F,Q,d.not_short ht]
  have hyP : v 0 y < value v 0 P := by simpa only [hF] using hyF
  by_cases hnative : Buys v 2 ({y,t} : Finset Good) U
  · exact scalar_D_top_pair_native h d hno ht hb hpaid hyF hnative
  · obtain ⟨c,hc,hdebt⟩ := (not_headBound_iff v 2 U (value v 2 ({y,t} : Finset Good))).mp hnative
    have hPwidth : HeadBound v 0 W (value v 0 P) := by
      intro g hg
      have hh := two_five_top_beats_width h d hno 0 (Or.inl rfl) ht hb g hg
      simpa [Q,d.not_short ht] using hh.le
    exact scalar_D_last_spend h d ht hc hdebt hPwidth hyP

end OneDefect
end Pro22TwoClans

