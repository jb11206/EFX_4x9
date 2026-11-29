import Pro22TwoClans.OneDefectIntersecting

/-!
The two permitted complement directions in the pinned one-defective-row
router. The D-short repair uses the proved original-price same-Y guarded
market after extracting C's actual width head; the corrected whole-bank
exchange makes the later two-price split unnecessary. UNCHECKED.
-/

set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird

namespace OneDefect

/-- Exact directional D-paid-short exit. The complement is accepted at
the active X row; all remaining repairs use original C prices. -/
theorem directional_D_paid_zero
    {v w : Valuation} {x y : Good} (p : Promotion v w x y)
    (hno : ¬ HasCompleteEFX v) {T : Finset Good}
    (hT : PairCaps.PaidTriple w x y 3 T)
    (hA : Buys v 0 (pureGoods x y \ T) T) : HasCompleteEFX v := by
  classical
  let h := p.original
  let W := pureGoods x y \ T
  have hs : ScalarStock (pureGoods x y) T W := PairCaps.sdiff_stock hT.1
  have hWc : W.card = 4 := by
    rw [Finset.card_sdiff_of_subset hT.1,pureGoods_card h.distinct,hT.2.1]
  have hT' := p.paid_other (by decide : (3 : Agent) ≠ 2) hT
  have hBW : HeadBound v 1 W (v 1 x) :=
    paid_complement_original_head p hno (by decide) hT
  have hDW : HeadBound v 3 W (v 3 y) :=
    paid_complement_original_head p hno (by decide) hT
  have hBT : HeadBound v 1 T (v 1 x) :=
    (h.pairCap 1 (by decide)).head hT.1 (by rw [hT.2.1])
  have hDT : HeadBound v 3 T (v 3 y) :=
    (h.pairCap 3 (by decide)).head hT.1 (by rw [hT.2.1])
  by_cases hCT : Buys v 2 T W
  · exact pure_two_active_complete h hs.symm hA hCT ⟨hBW,hBT⟩ ⟨hDW,hDT⟩
  obtain ⟨r,hr⟩ := SoleInternal.exists_best_head v 2 W
    (Finset.card_pos.mp (by rw [hWc]; decide))
  let Q := W.erase r
  have hQT : value v 2 T < value v 2 Q := by
    by_contra! hh
    exact hCT (fun g hg => (hr.bound g hg).trans hh)
  by_cases hQy : value v 2 Q ≤ v 2 y
  · have hstock : Complete (![W,{x},{y},T] : Agent → Finset Good) :=
      complete_swap_last (complete_swap_first (pure_partition_complete h.distinct hs.symm))
    apply all_literal h.nonnegative (![W,{x},{y},T] : Agent → Finset Good) hstock
    intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first | exact False.elim (hij rfl) | skip
    · exact singleton_buys h.nonnegative 0 W x
    · exact singleton_buys h.nonnegative 0 W y
    · exact hA
    · simpa [HeadBound,Buys,value] using hBW
    · exact singleton_buys h.nonnegative 1 {x} y
    · simpa [HeadBound,Buys,value] using hBT
    · intro g hg
      simpa [value] using (hr.bound g hg).trans hQy
    · exact singleton_buys h.nonnegative 2 {y} x
    · intro g hg
      simpa [value] using (value_erase_le v h.nonnegative 2 T g hg).trans
        (hQT.le.trans hQy)
    · exact fun g hg => (hDW g hg).trans hT'.2.2.le
    · exact singleton_buys h.nonnegative 3 T x
    · exact singleton_buys h.nonnegative 3 T y
  · have hQp : Q ⊆ pureGoods x y :=
      (Finset.erase_subset _ _).trans hs.right_subset
    have hQc : Q.card = 3 := by rw [Finset.card_erase_of_mem hr.omitted,hWc]
    have hQTdis : Disjoint Q T := hs.disjoint.symm.mono_left (Finset.erase_subset _ _)
    have hrT : r ∉ T := Finset.disjoint_left.mp hs.disjoint.symm hr.omitted
    have hstock : TripleStock x y Q T r := by
      refine ⟨hQp,hT.1,hQc,hT.2.1,hQTdis,hs.right_subset hr.omitted,
        by simp [Q],hrT,?_⟩
      have hrestore : insert r Q = W := Finset.insert_erase hr.omitted
      ext g
      have hwhole : g ∈ T ∪ W ↔ g ∈ pureGoods x y := by rw [hs.union_eq]
      have hmove : g ∈ insert r Q ↔ g ∈ W := by rw [hrestore]
      simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hwhole hmove ⊢
      tauto
    exact same_Y_guarded_complete h hstock hT'.2.2 (lt_of_not_ge hQy).le
      (buys_of_whole_le h.nonnegative 2 hQT.le)

theorem directional_D_paid_at
    {v w : Valuation} {x y : Good} (p : Promotion v w x y)
    (hno : ¬ HasCompleteEFX v) {i : Agent} (hi : i = 0 ∨ i = 1)
    {T : Finset Good} (hT : PairCaps.PaidTriple w x y 3 T)
    (hA : Buys v i (pureGoods x y \ T) T) : HasCompleteEFX v := by
  rcases hi with rfl | rfl
  · exact directional_D_paid_zero p hno hT hA
  · let e : Equiv.Perm Agent := Equiv.swap 0 1
    have he (k : Agent) : twoClanAnchors x y (e k) = twoClanAnchors x y k := by
      fin_cases k <;> simp [e,twoClanAnchors,Equiv.swap_apply_def]
    have hn : ¬ HasCompleteEFX (fun i g => v (e i) g) :=
      fun hh => hno (unpermute_rows_complete_efx e hh)
    apply unpermute_rows_complete_efx e
    exact directional_D_paid_zero p.swapX hn
      (hT.revalue e rfl he (by simp [e,Equiv.swap_apply_def])) (by simpa [Buys,HeadBound,value,e,Equiv.swap_apply_def] using hA)

/-- Safe X-short / C-wide direction. C owns a pure packet, so no
native promotion restoration is hidden in this complement exit. -/
theorem X_paid_C_complement_zero
    {v w : Valuation} {x y : Good} (p : Promotion v w x y)
    (hno : ¬ HasCompleteEFX v) {T : Finset Good}
    (hT : PairCaps.PaidTriple w x y 0 T)
    (hC : Buys v 2 (pureGoods x y \ T) T) : HasCompleteEFX v := by
  let h := p.original
  have hs := PairCaps.sdiff_stock hT.1
  have hT' := p.paid_other (by decide : (0 : Agent) ≠ 2) hT
  have hAW := paid_complement_original_head p hno (by decide : (0 : Agent) ≠ 2) hT
  exact pure_two_active_complete h hs
    (fun g hg => (hAW g hg).trans hT'.2.2.le) hC
    ⟨(h.pairCap 1 (by decide)).head hT.1 (by rw [hT.2.1]),
      paid_complement_original_head p hno (by decide) hT⟩
    ⟨(h.pairCap 3 (by decide)).head hT.1 (by rw [hT.2.1]),
      paid_complement_original_head p hno (by decide) hT⟩

theorem X_paid_C_complement_at
    {v w : Valuation} {x y : Good} (p : Promotion v w x y)
    (hno : ¬ HasCompleteEFX v) {i : Agent} (hi : i = 0 ∨ i = 1)
    {T : Finset Good} (hT : PairCaps.PaidTriple w x y i T)
    (hC : Buys v 2 (pureGoods x y \ T) T) : HasCompleteEFX v := by
  rcases hi with rfl | rfl
  · exact X_paid_C_complement_zero p hno hT hC
  · let e : Equiv.Perm Agent := Equiv.swap 0 1
    have he (k : Agent) : twoClanAnchors x y (e k) = twoClanAnchors x y k := by
      fin_cases k <;> simp [e,twoClanAnchors,Equiv.swap_apply_def]
    have hn : ¬ HasCompleteEFX (fun i g => v (e i) g) :=
      fun hh => hno (unpermute_rows_complete_efx e hh)
    apply unpermute_rows_complete_efx e
    exact X_paid_C_complement_zero p.swapX hn
      (hT.revalue e rfl he (by simp [e,Equiv.swap_apply_def])) (by simpa [Buys,HeadBound,value,e,Equiv.swap_apply_def] using hC)

/-- C-wide acceptance for a D-paid short is sufficient: either X
accepts the same complement, invoking the directional repair, or its
literal veto makes the short receipt buy the complement whole. -/
theorem D_paid_C_complement
    {v w : Valuation} {x y : Good} (p : Promotion v w x y)
    (hno : ¬ HasCompleteEFX v) {T : Finset Good}
    (hT : PairCaps.PaidTriple w x y 3 T)
    (hC : Buys v 2 (pureGoods x y \ T) T) : HasCompleteEFX v := by
  by_cases hA : Buys v 0 (pureGoods x y \ T) T
  · exact directional_D_paid_zero p hno hT hA
  · let h := p.original
    have hstrict := failed_head_strict_whole h.nonnegative hA
    exact pure_two_active_complete h (PairCaps.sdiff_stock hT.1)
      (buys_of_whole_le h.nonnegative 0 hstrict.le) hC
      ⟨(h.pairCap 1 (by decide)).head hT.1 (by rw [hT.2.1]),
        paid_complement_original_head p hno (by decide) hT⟩
      ⟨(h.pairCap 3 (by decide)).head hT.1 (by rw [hT.2.1]),
        paid_complement_original_head p hno (by decide) hT⟩

/-- Exactly the restricted-width conclusion required downstream. The
proof only uses X-short/C-wide and D-short/X-wide directions. -/
theorem restricted_scalar_caps
    {v w : Valuation} {x y : Good} (p : Promotion v w x y)
    (hno : ¬ HasCompleteEFX v) {P W : Finset Good}
    (hs : ScalarStock (pureGoods x y) P W)
    (hscalar : ScalarEFX v 2 P W)
    (i : Agent) (hi : i ≠ 2) :
    PairCaps.CapAt v i W 3 (v i (twoClanAnchors x y i)) := by
  intro T hT hc
  by_cases hc2 : T.card ≤ 2
  · exact p.original.pairCap i hi T (hT.trans hs.right_subset) hc2
  · by_contra! hbad
    have hc3 : T.card = 3 := by omega
    have hpaid : PairCaps.PaidTriple w x y i T := by
      refine ⟨hT.trans hs.right_subset,hc3,?_⟩
      rw [p.pure_value i (hT.trans hs.right_subset),
        p.away i (twoClanAnchors x y i) (Or.inl hi)]
      exact hbad
    have hPC : P ⊆ pureGoods x y \ T := by
      intro g hg
      refine Finset.mem_sdiff.mpr ⟨hs.left_subset hg,?_⟩
      intro hgT
      exact Finset.disjoint_left.mp hs.disjoint hg (hT hgT)
    have hCT : Buys v 2 (pureGoods x y \ T) T := by
      have hh := SoleInternal.head_subset_bound p.original.nonnegative hscalar.2 hT
      have hprice := value_subset_monotone p.original.nonnegative 2 hPC
      exact fun g hg => (hh g hg).trans hprice
    apply hno
    fin_cases i
    · exact X_paid_C_complement_zero p hno hpaid hCT
    · exact X_paid_C_complement_at p hno (Or.inr rfl) hpaid hCT
    · exact False.elim (hi rfl)
    · exact D_paid_C_complement p hno hpaid hCT

end OneDefect
end Pro22TwoClans

