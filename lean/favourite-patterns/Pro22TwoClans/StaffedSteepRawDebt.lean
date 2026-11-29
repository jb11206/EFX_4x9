import Pro22TwoClans.StaffedSteepUnderfloor

/-!
The entire raw-E debt of Section 8 in the pinned steep staffed route.
                                                
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem staffed_steep_core_raw_debt
    {v : Valuation} {x y : Good} {E F : Finset Good} {t u w r : Good}
    (h : SteepStaffedContext v x y E F t u w) (hc : SteepCut v E F u w r)
    (hrF : r ∈ F) (hdebt : value v 1 (steepNativePair x t) < value v 1 E) :
    HasCompleteEFX v := by
  classical
  by_contra hno
  obtain ⟨p,hpr,hF,hT,hPU,hPW⟩ := hc.core_pairs h hrF
  have hpF : p ∈ F := by simp [hF]
  have hpE : p ∉ E := fun hh => Finset.disjoint_left.mp h.pareto.2.2.1 hh hpF
  have hru : r ≠ u := fun he => h.not_right h.left_mem (he ▸ hrF)
  have hrt : r ≠ t := fun he => h.not_right h.top_mem (he ▸ hrF)
  have hrx : r ≠ x := (mem_pureGoods.mp (h.pareto.2.1.1 hrF)).1
  have htx : t ≠ x := (mem_pureGoods.mp (Finset.mem_sdiff.mp h.top_mem).1).1
  let T := (steepQuartet F u w).erase r
  let V := insert t E
  let L : Finset Good := {x,r}
  let M : Finset Good := {x,t,r}
  let N := steepNativePair x t
  have hLc : L.card = 2 := by simp [L,Finset.card_insert_of_notMem,hrx.symm]
  have lval (i : Agent) : value v i L = v i x + v i r := by simp [L,value,hrx.symm]
  have mval (i : Agent) : value v i M = v i x + v i t + v i r := by
    simp [M,value,htx.symm,hrx.symm,hrt.symm]
    ring
  have nval : value v 1 N = v 1 x + v 1 t := h.pair_value 1
  have hEfloor1 : v 1 x ≤ value v 1 E := (h.native_pair_floor 1).trans hdebt.le
  have hTfloor0 : v 0 x ≤ value v 0 T := h.pareto.1.2.2.trans hc.debt.le
  have hVfloor0 : v 0 x ≤ value v 0 V := h.pareto.1.2.2.trans
    (value_subset_monotone h.nonnegative 0 (Finset.subset_insert t E))
  have hVfloor1 : v 1 x ≤ value v 1 V := hEfloor1.trans
    (value_subset_monotone h.nonnegative 1 (Finset.subset_insert t E))
  have lfloor (i : Agent) : v i x ≤ value v i L := by rw [lval]; linarith [h.nonnegative i r]
  have mfloor (i : Agent) : v i x ≤ value v i M := by rw [mval]; linarith [h.nonnegative i t,h.nonnegative i r]
  have hTcard : T.card = 3 := by rw [Finset.card_erase_of_mem hc.mem,h.quartet_card]
  have h0ET : Buys v 0 E T := by
    intro a ha
    apply h.quartet_pair_caps ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    rw [Finset.card_erase_of_mem ha,hTcard]
  have h0TV : Buys v 0 T V := by
    apply head_insert_pair_le 0 h.pareto.1.2.1 t (h.not_left h.top_mem) (value v 0 T) hc.debt.le
    intro a ha
    linarith [(show v 0 a ≤ v 0 x from h.favorite 0 a),h.high t h.top_mem,hc.debt]
  have h0VT : Buys v 0 V T := buys_mono_receipt h0ET
    (value_subset_monotone h.nonnegative 0 (Finset.subset_insert t E))
  have hTbelow : value v 1 T ≤ value v 1 N := h.native_pair_buys_quartet r hc.mem
  have h1ET : Buys v 1 E T := buys_of_whole_le h.nonnegative 1 (hTbelow.trans hdebt.le)
  have h1VT : Buys v 1 V T := buys_mono_receipt h1ET
    (value_subset_monotone h.nonnegative 1 (Finset.subset_insert t E))
  have rankr : v 1 t ≤ v 1 r :=
    pareto_staffed_atom_ge_spare h.pareto.swap (Finset.mem_sdiff.mp h.top_mem).1
      (h.not_right h.top_mem) (h.not_left h.top_mem) hrF
  have h0r : v 0 x + v 0 r ≤ value v 0 E := by
    linarith [hc.minimum u (Finset.mem_insert_self _ _),h.high u h.left_mem]
  have htrC : ({t,r} : Finset Good).card = 2 := by simp [Finset.card_insert_of_notMem,hrt.symm]
  have hxTR : x ∉ ({t,r} : Finset Good) := by simp [htx.symm,hrx.symm]
  have h0EM : Buys v 0 E M := by
    apply anchor_two_heads_of_margin 0 x (h.favorite 0) htrC hxTR (value v 0 E)
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact h.high _ h.top_mem
    · have he := Finset.mem_singleton.mp ha
      subst a
      exact h0r
  have h0TM : Buys v 0 T M := buys_mono_receipt h0EM hc.debt.le
  have h1MT : Buys v 1 M T := buys_of_whole_le h.nonnegative 1 (hTbelow.trans (by
    rw [nval,mval]
    linarith [h.nonnegative 1 r]))
  by_cases hER : v 1 x + v 1 r ≤ value v 1 E
  · have hE1 : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 E :=
      ⟨h.pareto.1.1,h.pareto.1.2.1,hEfloor1⟩
    have hdNew : Disjoint ({p,u} : Finset Good) E := by
      apply Finset.disjoint_left.mpr
      intro a ha haE
      rcases Finset.mem_insert.mp ha with he | he
      · exact hpE (he ▸ haE)
      · exact h.not_left h.left_mem ((Finset.mem_singleton.mp he) ▸ haE)
    have hrNew : r ∈ bankExterior x y ({p,u} : Finset Good) E := by
      apply Finset.mem_sdiff.mpr
      refine ⟨h.pareto.2.1.1 hrF,?_⟩
      intro hh
      rcases Finset.mem_union.mp hh with hrPU | hrE
      · simpa [hpr.symm,hru] using hrPU
      · exact hc.not_left h hrE
    have hDXr : v 3 x + v 3 r ≤ v 3 y :=
      (staffed_opposite_foreign_pad_cap h.nonnegative h.distinct h.favorite hno hPU hE1 hdNew
        3 (Or.inr rfl) hrNew).le
    have hTRpure : ({t,r} : Finset Good) ⊆ pureGoods x y := Finset.insert_subset_iff.mpr
      ⟨(Finset.mem_sdiff.mp h.top_mem).1,Finset.singleton_subset_iff.mpr (h.pareto.2.1.1 hrF)⟩
    have hDTR : value v 3 ({t,r} : Finset Good) ≤ v 3 y :=
      (staffed_opposite_exterior_pair_cap h.nonnegative h.distinct h.favorite hno
        h.pareto.1 h.pareto.2.1 h.pareto.2.2.1 3 (Or.inr rfl) hTRpure htrC
        (by simp) h.top_mem).le
    have hDM : HeadBound v 3 M (v 3 y) := by
      apply head_insert_pair_le 3 htrC x hxTR (v 3 y) hDTR
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact (staffed_opposite_foreign_pad_cap h.nonnegative h.distinct h.favorite hno
          h.pareto.1 h.pareto.2.1 h.pareto.2.2.1 3 (Or.inr rfl) h.top_mem).le
      · have he := Finset.mem_singleton.mp ha
        subst a
        exact hDXr
    have h1EM : Buys v 1 E M := by
      apply anchor_two_heads_of_margin 1 x (h.favorite 1) htrC hxTR (value v 1 E)
      intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · have hh := hdebt
        rw [nval] at hh
        exact hh.le
      · have he := Finset.mem_singleton.mp ha
        subst a
        exact hER
    have h0TE := buys_pair_from_native_floor h.nonnegative 0 x (h.favorite 0)
      (by rw [h.pareto.1.2.1] : E.card ≤ 2) hTfloor0
    have h1ME := buys_pair_from_native_floor h.nonnegative 1 x (h.favorite 1)
      (by rw [h.pareto.1.2.1] : E.card ≤ 2) (mfloor 1)
    exact hno (three_packet_market h.nonnegative T E M y (steep_core_mixed_stock h hc)
      (Or.inl ⟨h0EM,h0ET,h1ME,h1MT⟩)
      (Or.inl ⟨h0TM,h0TE,h1MT,h1ME⟩)
      (Or.inl ⟨h0TE,h0TM,h1ET,h1EM⟩)
      (hc.y_right_heads h hno 3 (Or.inr rfl))
      (small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) E (by rw [h.pareto.1.2.1])) hDM)
  · have h1LT : Buys v 1 L T := buys_of_whole_le h.nonnegative 1 (hTbelow.trans (by
      rw [nval,lval]
      linarith))
    have h1LV : Buys v 1 L V := by
      apply head_insert_pair_le 1 h.pareto.1.2.1 t (h.not_left h.top_mem) (value v 1 L)
      · rw [lval]
        exact (lt_of_not_ge hER).le
      · intro a ha
        rw [lval]
        linarith [(show v 1 a ≤ v 1 x from h.favorite 1 a)]
    exact hno (scalar_pair_market_from_receipt_guards h.nonnegative x y (h.favorite 0) (h.favorite 1)
      (h.favorite 3) T V L (steep_core_offer_stock h hc hrF) (by omega) hTfloor0 hVfloor0
      ⟨h0VT,h0TV⟩ (hVfloor1.trans (le_max_right _ _)) h1LT h1LV
      (hc.y_right_heads h hno 3 (Or.inr rfl))
      (staffed_opposite_padded_bank_caps h.nonnegative h.distinct h.favorite hno
        h.pareto.1 h.pareto.2.1 h.pareto.2.2.1 3 (Or.inr rfl) h.top_mem).1)

end Pro22TwoClans
