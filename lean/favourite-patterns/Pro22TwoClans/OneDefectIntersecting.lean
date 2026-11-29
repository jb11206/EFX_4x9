import Pro22TwoClans.OneDefectOwn

/-!
All own-row synthetic paid-triple exits and the resulting genuine
intersection property. This module proves no universal complementary
veto; the one-defect router uses only its two permitted directions.
                                    
-/

set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird

namespace OneDefect

theorem pure_two_active_complete
    {v : Valuation} {x y : Good} {P W : Finset Good}
    (h : Context v x y) (s : ScalarStock (pureGoods x y) P W)
    (hA : Buys v 0 P W) (hC : Buys v 2 W P)
    (hB : HeadBound v 1 P (v 1 x) ∧ HeadBound v 1 W (v 1 x))
    (hD : HeadBound v 3 P (v 3 y) ∧ HeadBound v 3 W (v 3 y)) :
    HasCompleteEFX v := by
  have hc : Complete (![P,{x},W,{y}] : Agent → Finset Good) :=
    complete_swap_first (pure_partition_complete h.distinct s)
  apply all_literal h.nonnegative (![P,{x},W,{y}] : Agent → Finset Good) hc
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first | exact False.elim (hij rfl) | skip
  · exact singleton_buys h.nonnegative 0 P x
  · exact hA
  · exact singleton_buys h.nonnegative 0 P y
  · simpa [HeadBound,Buys,value] using hB.1
  · simpa [HeadBound,Buys,value] using hB.2
  · exact singleton_buys h.nonnegative 1 {x} y
  · exact hC
  · exact singleton_buys h.nonnegative 2 W x
  · exact singleton_buys h.nonnegative 2 W y
  · simpa [HeadBound,Buys,value] using hD.1
  · exact singleton_buys h.nonnegative 3 {y} x
  · simpa [HeadBound,Buys,value] using hD.2

theorem Promotion.scalar_pure
    {v w : Valuation} {x y : Good} (p : Promotion v w x y)
    (i : Agent) {P W : Finset Good} (hs : ScalarStock (pureGoods x y) P W)
    (hscalar : ScalarEFX w i P W) : ScalarEFX v i P W := by
  constructor
  · intro g hg
    have hh := hscalar.1 g hg
    rw [p.pure_value i ((Finset.erase_subset _ _).trans hs.left_subset),
      p.pure_value i hs.right_subset] at hh
    exact hh
  · intro g hg
    have hh := hscalar.2 g hg
    rw [p.pure_value i ((Finset.erase_subset _ _).trans hs.right_subset),
      p.pure_value i hs.left_subset] at hh
    exact hh

theorem funded_width_other_cap
    {v w : Valuation} {x y : Good} (p : Promotion v w x y)
    (hno : ¬ HasCompleteEFX v) {i j : Agent} (hij : i ≠ j) (hj : j ≠ 2)
    {P W : Finset Good} (hs : ScalarStock (pureGoods x y) P W)
    (hP : PairCaps.PaidTriple w x y i P) (hWc : W.card = 4) :
    HeadBound v j W (v j (twoClanAnchors x y j)) := by
  intro g hg
  by_contra! hbad
  have hpaid : PairCaps.PaidTriple w x y j (W.erase g) := by
    refine ⟨(Finset.erase_subset _ _).trans hs.right_subset,
      by rw [Finset.card_erase_of_mem hg,hWc],?_⟩
    rw [p.pure_value j ((Finset.erase_subset _ _).trans hs.right_subset),
      p.away j (twoClanAnchors x y j) (Or.inl hj)]
    exact hbad
  exact hno (cross_paid_complete p hij hP hpaid
    (hs.disjoint.mono_right (Finset.erase_subset _ _)))

theorem funded_scalar_X_complete
    {v w : Valuation} {x y : Good} (p : Promotion v w x y)
    (hno : ¬ HasCompleteEFX v) {P W : Finset Good}
    (hs : ScalarStock (pureGoods x y) P W) (hP : P.card = 3) (hW : W.card = 4)
    (hscalar : ScalarEFX w 0 P W)
    (hpaid : PairCaps.PaidTriple w x y 0 P) : HasCompleteEFX v := by
  let h := p.original
  have hscalar' := p.scalar_pure 0 hs hscalar
  have hB : HeadBound v 1 P (v 1 x) ∧ HeadBound v 1 W (v 1 x) :=
    ⟨(h.pairCap 1 (by decide)).head hs.left_subset (by rw [hP]),
      funded_width_other_cap p hno (by decide) (by decide) hs hpaid hW⟩
  have hD : HeadBound v 3 P (v 3 y) ∧ HeadBound v 3 W (v 3 y) :=
    ⟨(h.pairCap 3 (by decide)).head hs.left_subset (by rw [hP]),
      funded_width_other_cap p hno (by decide) (by decide) hs hpaid hW⟩
  by_cases hCW : value v 2 P ≤ value v 2 W
  · exact pure_two_active_complete h hs hscalar'.2
      (buys_of_whole_le h.nonnegative 2 hCW) hB hD
  · exact pure_two_active_complete h hs.symm hscalar'.1
      (buys_of_whole_le h.nonnegative 2 (lt_of_not_ge hCW).le)
      ⟨hB.2,hB.1⟩ ⟨hD.2,hD.1⟩

theorem funded_scalar_C_complete
    {v w : Valuation} {x y : Good} (p : Promotion v w x y)
    (hno : ¬ HasCompleteEFX v) {P W : Finset Good}
    (hs : ScalarStock (pureGoods x y) P W) (hP : P.card = 3) (hW : W.card = 4)
    (hscalar : ScalarEFX w 2 P W)
    (hpaid : PairCaps.PaidTriple w x y 2 P) : HasCompleteEFX v := by
  let h := p.original
  have hscalar' := p.scalar_pure 2 hs hscalar
  have hB : HeadBound v 1 P (v 1 x) ∧ HeadBound v 1 W (v 1 x) :=
    ⟨(h.pairCap 1 (by decide)).head hs.left_subset (by rw [hP]),
      funded_width_other_cap p hno (by decide) (by decide) hs hpaid hW⟩
  have hD : HeadBound v 3 P (v 3 y) ∧ HeadBound v 3 W (v 3 y) :=
    ⟨(h.pairCap 3 (by decide)).head hs.left_subset (by rw [hP]),
      funded_width_other_cap p hno (by decide) (by decide) hs hpaid hW⟩
  by_cases hAP : value v 0 W ≤ value v 0 P
  · exact pure_two_active_complete h hs (buys_of_whole_le h.nonnegative 0 hAP)
      hscalar'.1 hB hD
  · exact pure_two_active_complete h hs.symm
      (buys_of_whole_le h.nonnegative 0 (lt_of_not_ge hAP).le)
      hscalar'.2 ⟨hB.2,hB.1⟩ ⟨hD.2,hD.1⟩

theorem own_funded_scalar_exists
    {w : Valuation} {x y : Good} (h : PairCaps.Context w x y) (i : Agent)
    {T U : Finset Good} (hT : PairCaps.PaidTriple w x y i T)
    (hU : PairCaps.PaidTriple w x y i U) (hd : Disjoint T U) :
    ∃ P W : Finset Good, ScalarStock (pureGoods x y) P W ∧
      P.card = 3 ∧ W.card = 4 ∧ ScalarEFX w i P W ∧
      PairCaps.PaidTriple w x y i P := by
  let q := min (value w i T) (value w i U)
  have hq : w i (twoClanAnchors x y i) < q := lt_min hT.2.2 hU.2.2
  let R := pureGoods x y \ T
  have hs : ScalarStock (pureGoods x y) T R := PairCaps.sdiff_stock hT.1
  have hUR : U ⊆ R := by
    intro g hg
    exact Finset.mem_sdiff.mpr ⟨hU.1 hg,Finset.disjoint_left.mp hd.symm hg⟩
  have hRc : R.card = 4 := by
    rw [Finset.card_sdiff_of_subset hT.1,pureGoods_card h.distinct,hT.2.1]
  obtain ⟨A,B,hAB,hA,hB,hqA,hqB,hscalar⟩ :=
    exists_scalar_cut_with_floor_and_width h.nonnegative i (pureGoods x y) 3 q
      (fun S hS hSc g hg => (h.pairCap.head i S hS (by omega) g hg).trans hq.le)
      ⟨T,R,hs,by rw [hT.2.1],by rw [hRc]; decide,min_le_left _ _,
        (min_le_right _ _).trans (value_subset_monotone h.nonnegative i hUR)⟩
  have hsum : A.card + B.card = 7 := by
    rw [← Finset.card_union_of_disjoint hAB.disjoint,hAB.union_eq,pureGoods_card h.distinct]
  by_cases hAc : A.card = 3
  · exact ⟨A,B,hAB,hAc,by omega,hscalar,
      ⟨hAB.left_subset,hAc,hq.trans_le hqA⟩⟩
  · have hBc : B.card = 3 := by omega
    exact ⟨B,A,hAB.symm,hBc,by omega,⟨hscalar.2,hscalar.1⟩,
      ⟨hAB.right_subset,hBc,hq.trans_le hqB⟩⟩

theorem own_X_zero_paid
    {v w : Valuation} {x y : Good} (p : Promotion v w x y)
    {T U : Finset Good} (hT : PairCaps.PaidTriple w x y 0 T)
    (hU : PairCaps.PaidTriple w x y 0 U) (hd : Disjoint T U) :
    HasCompleteEFX v := by
  by_contra hno
  obtain ⟨P,W,hs,hP,hW,hscalar,hpaid⟩ :=
    own_funded_scalar_exists p.promoted 0 hT hU hd
  exact hno (funded_scalar_X_complete p hno hs hP hW hscalar hpaid)

theorem own_C_paid
    {v w : Valuation} {x y : Good} (p : Promotion v w x y)
    {T U : Finset Good} (hT : PairCaps.PaidTriple w x y 2 T)
    (hU : PairCaps.PaidTriple w x y 2 U) (hd : Disjoint T U) :
    HasCompleteEFX v := by
  by_contra hno
  obtain ⟨P,W,hs,hP,hW,hscalar,hpaid⟩ :=
    own_funded_scalar_exists p.promoted 2 hT hU hd
  exact hno (funded_scalar_C_complete p hno hs hP hW hscalar hpaid)

/-- Every same-row disjoint synthetic paid pair of triples is a genuine
original-price exit, including the exceptional cutter and its capped mate. -/
theorem own_paid_complete
    {v w : Valuation} {x y : Good} (p : Promotion v w x y)
    (i : Agent) {T U : Finset Good}
    (hT : PairCaps.PaidTriple w x y i T)
    (hU : PairCaps.PaidTriple w x y i U) (hd : Disjoint T U) :
    HasCompleteEFX v := by
  fin_cases i
  · exact own_X_zero_paid p hT hU hd
  · let e : Equiv.Perm Agent := Equiv.swap 0 1
    have he (k : Agent) : twoClanAnchors x y (e k) = twoClanAnchors x y k := by
      fin_cases k <;> simp [e,twoClanAnchors,Equiv.swap_apply_def]
    apply unpermute_rows_complete_efx e
    exact own_X_zero_paid p.swapX
      (hT.revalue e rfl he (by simp [e])) (hU.revalue e rfl he (by simp [e])) hd
  · exact own_C_paid p hT hU hd
  · exact own_D_paid_complete p.original
      (p.paid_other (by decide) hT) (p.paid_other (by decide) hU) hd

theorem paid_triples_intersect
    {v w : Valuation} {x y : Good} (p : Promotion v w x y)
    (hno : ¬ HasCompleteEFX v) (i j : Agent) (T U : Finset Good)
    (hT : PairCaps.PaidTriple w x y i T)
    (hU : PairCaps.PaidTriple w x y j U) : ¬ Disjoint T U := by
  intro hd
  by_cases hij : i = j
  · subst j
    exact hno (own_paid_complete p i hT hU hd)
  · exact hno (cross_paid_complete p hij hT hU hd)

/-- A paid triple's four-good complement has synthetic pure-three caps
at every observer, including the same owner. Only the proved disjoint
exits are used; this imposes no complementary acceptance veto. -/
theorem paid_complement_cap
    {v w : Valuation} {x y : Good} (p : Promotion v w x y)
    (hno : ¬ HasCompleteEFX v) {i : Agent} {T : Finset Good}
    (hT : PairCaps.PaidTriple w x y i T) (j : Agent) :
    PairCaps.CapAt w j (pureGoods x y \ T) 3
      (w j (twoClanAnchors x y j)) := by
  intro U hU hc
  by_cases hc2 : U.card ≤ 2
  · exact p.promoted.pairCap j U (hU.trans Finset.sdiff_subset) hc2
  · by_contra! hbad
    have hpaid : PairCaps.PaidTriple w x y j U :=
      ⟨hU.trans Finset.sdiff_subset,by omega,hbad⟩
    apply paid_triples_intersect p hno i j T U hT hpaid
    apply Finset.disjoint_left.mpr
    intro g hg hgU
    exact (Finset.mem_sdiff.mp (hU hgU)).2 hg

theorem paid_complement_original_head
    {v w : Valuation} {x y : Good} (p : Promotion v w x y)
    (hno : ¬ HasCompleteEFX v) {i j : Agent} (hj : j ≠ 2)
    {T : Finset Good} (hT : PairCaps.PaidTriple w x y i T) :
    HeadBound v j (pureGoods x y \ T) (v j (twoClanAnchors x y j)) := by
  have hc : (pureGoods x y \ T).card = 4 := by
    rw [Finset.card_sdiff_of_subset hT.1,pureGoods_card p.original.distinct,hT.2.1]
  have hh := (paid_complement_cap p hno hT j).head (fun _ hg => hg) (by rw [hc])
  intro g hg
  have hb := hh g hg
  rw [p.pure_value j ((Finset.erase_subset _ _).trans Finset.sdiff_subset),
    p.away j (twoClanAnchors x y j) (Or.inl hj)] at hb
  exact hb

end OneDefect
end Pro22TwoClans

