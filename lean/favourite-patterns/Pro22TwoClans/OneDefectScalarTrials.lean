import Pro22TwoClans.OneDefectDirectional

/-!
Original-price scalar 3/4 and 2/5 trial infrastructure. The 2/5 veto
retains the greatest physical head inequality needed by every restoration
branch, not just a whole-packet consequence. UNCHECKED.
-/

set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird

namespace OneDefect

structure ScalarTwoFive (v : Valuation) (x y : Good) (P W : Finset Good) : Prop where
  stock : ScalarStock (pureGoods x y) P W
  short_card : P.card = 2
  wide_card : W.card = 5
  scalar : ScalarEFX v 2 P W
  width_caps : ∀ i, i ≠ 2 →
    PairCaps.CapAt v i W 3 (v i (twoClanAnchors x y i))

theorem scalar_three_four_complete
    {v w : Valuation} {x y : Good} (p : Promotion v w x y)
    {P W : Finset Good} (hs : ScalarStock (pureGoods x y) P W)
    (hscalar : ScalarEFX v 2 P W) (hP : P.card = 3) (hW : W.card = 4) :
    HasCompleteEFX v := by
  by_contra hno
  let h := p.original
  have hB : HeadBound v 1 P (v 1 x) ∧ HeadBound v 1 W (v 1 x) :=
    ⟨(h.pairCap 1 (by decide)).head hs.left_subset (by rw [hP]),
      (restricted_scalar_caps p hno hs hscalar 1 (by decide)).head
        (fun _ hg => hg) (by rw [hW])⟩
  have hD : HeadBound v 3 P (v 3 y) ∧ HeadBound v 3 W (v 3 y) :=
    ⟨(h.pairCap 3 (by decide)).head hs.left_subset (by rw [hP]),
      (restricted_scalar_caps p hno hs hscalar 3 (by decide)).head
        (fun _ hg => hg) (by rw [hW])⟩
  apply hno
  by_cases hAP : value v 0 W ≤ value v 0 P
  · exact pure_two_active_complete h hs (buys_of_whole_le h.nonnegative 0 hAP)
      hscalar.1 hB hD
  · exact pure_two_active_complete h hs.symm
      (buys_of_whole_le h.nonnegative 0 (lt_of_not_ge hAP).le)
      hscalar.2 ⟨hB.2,hB.1⟩ ⟨hD.2,hD.1⟩

theorem ScalarTwoFive.swapX
    {v : Valuation} {x y : Good} {P W : Finset Good}
    (d : ScalarTwoFive v x y P W) :
    ScalarTwoFive (fun i g => v ((Equiv.swap 0 1 : Equiv.Perm Agent) i) g) x y P W := by
  refine ⟨d.stock,d.short_card,d.wide_card,?_,?_⟩
  · simpa [ScalarEFX,value,Equiv.swap_apply_def] using d.scalar
  · intro i hi S hS hc
    fin_cases i
    · simpa [value,twoClanAnchors,Equiv.swap_apply_def] using d.width_caps 1 (by decide) S hS hc
    · simpa [value,twoClanAnchors,Equiv.swap_apply_def] using d.width_caps 0 (by decide) S hS hc
    · exact False.elim (hi rfl)
    · simpa [value,twoClanAnchors,Equiv.swap_apply_def] using d.width_caps 3 (by decide) S hS hc

theorem ScalarTwoFive.not_short
    {v : Valuation} {x y t : Good} {P W : Finset Good}
    (d : ScalarTwoFive v x y P W) (ht : t ∈ W) : t ∉ P :=
  Finset.disjoint_left.mp d.stock.disjoint.symm ht

theorem ScalarTwoFive.C_transfer
    {v : Valuation} {x y t : Good} {P W : Finset Good}
    (h : Context v x y) (d : ScalarTwoFive v x y P W) (ht : t ∈ W) :
    Buys v 2 (insert t P) (W.erase t) := by
  have hh := SoleInternal.head_subset_bound h.nonnegative d.scalar.2 (Finset.erase_subset t W)
  have hprice := value_subset_monotone h.nonnegative 2 (Finset.subset_insert t P)
  exact fun g hg => (hh g hg).trans hprice

theorem two_five_trial_zero
    {v : Valuation} {x y t : Good} {P W : Finset Good}
    (h : Context v x y) (d : ScalarTwoFive v x y P W) (ht : t ∈ W)
    (haccept : Buys v 0 (W.erase t) (insert t P)) : HasCompleteEFX v := by
  have hs := d.stock.transfer ht
  have hPc : (insert t P).card = 3 := by
    rw [Finset.card_insert_of_notMem (d.not_short ht),d.short_card]
  have hWc : (W.erase t).card = 4 := by rw [Finset.card_erase_of_mem ht,d.wide_card]
  exact pure_two_active_complete h hs.symm haccept (d.C_transfer h ht)
    ⟨(d.width_caps 1 (by decide)).head (Finset.erase_subset _ _) (by rw [hWc]),
      (h.pairCap 1 (by decide)).head hs.left_subset (by rw [hPc])⟩
    ⟨(d.width_caps 3 (by decide)).head (Finset.erase_subset _ _) (by rw [hWc]),
      (h.pairCap 3 (by decide)).head hs.left_subset (by rw [hPc])⟩

theorem two_five_trial_at
    {v : Valuation} {x y t : Good} {P W : Finset Good}
    (h : Context v x y) (d : ScalarTwoFive v x y P W)
    (i : Agent) (hi : i = 0 ∨ i = 1) (ht : t ∈ W)
    (haccept : Buys v i (W.erase t) (insert t P)) : HasCompleteEFX v := by
  rcases hi with rfl | rfl
  · exact two_five_trial_zero h d ht haccept
  · apply unpermute_rows_complete_efx (Equiv.swap 0 1)
    exact two_five_trial_zero h.swapX d.swapX ht
      (by simpa [Buys,HeadBound,value] using haccept)

/-- Increasing the physical pad price can only increase the greatest
actual head of the padded packet. All zero-pad deletions are retained. -/
theorem pad_head_mono
    {v : Valuation} (i : Agent) {P : Finset Good} {u t : Good} {b : ℝ}
    (hu : u ∉ P) (ht : t ∉ P) (hprice : v i u ≤ v i t)
    (hh : HeadBound v i (insert t P) b) :
    HeadBound v i (insert u P) b := by
  intro g hg
  by_cases hgu : g = u
  · subst g
    have hp := hh t (Finset.mem_insert_self _ _)
    simpa [hu,ht] using hp
  · have hgP : g ∈ P := (Finset.mem_insert.mp hg).resolve_left hgu
    have hgt : g ≠ t := fun he => ht (he ▸ hgP)
    have hUeq : (insert u P).erase g = insert u (P.erase g) := by
      ext z
      simp only [Finset.mem_erase,Finset.mem_insert]
      aesop
    have hTeq : (insert t P).erase g = insert t (P.erase g) := by
      ext z
      simp only [Finset.mem_erase,Finset.mem_insert]
      aesop
    have hbound := hh g (Finset.mem_insert_of_mem hgP)
    rw [hTeq,value_insert v i t (P.erase g)
      (fun hm => ht (Finset.mem_of_mem_erase hm))] at hbound
    rw [hUeq,value_insert v i u (P.erase g)
      (fun hm => hu (Finset.mem_of_mem_erase hm))]
    linarith

/-- Every true top pair of P+t strictly dominates every actual
four-head of W at each X row after its cheapest-pad trial is rejected. -/
theorem two_five_top_beats_width
    {v : Valuation} {x y t a : Good} {P W : Finset Good}
    (h : Context v x y) (d : ScalarTwoFive v x y P W)
    (hno : ¬ HasCompleteEFX v) (i : Agent) (hi : i = 0 ∨ i = 1)
    (ht : t ∈ W) (ha : SoleInternal.BestHead v i (insert t P) a) :
    ∀ g ∈ W, value v i (W.erase g) < value v i ((insert t P).erase a) := by
  classical
  obtain ⟨u,hu⟩ := SoleInternal.exists_best_head v i W
    (Finset.card_pos.mp (by rw [d.wide_card]; decide))
  have hbad : ¬ HeadBound v i (insert u P) (value v i (W.erase u)) :=
    fun hh => hno (two_five_trial_at h d i hi hu.omitted hh)
  have hstrict : value v i (W.erase u) < value v i ((insert t P).erase a) := by
    by_contra! hh
    apply hbad
    exact pad_head_mono i (d.not_short hu.omitted) (d.not_short ht)
      (hu.minimum t ht) (fun g hg => (ha.bound g hg).trans hh)
  exact fun g hg => (hu.bound g hg).trans_lt hstrict

theorem two_five_whole_gain
    {v : Valuation} {x y t : Good} {P W : Finset Good}
    (h : Context v x y) (d : ScalarTwoFive v x y P W)
    (hno : ¬ HasCompleteEFX v) (i : Agent) (hi : i = 0 ∨ i = 1) (ht : t ∈ W) :
    value v i (W.erase t) < value v i (insert t P) := by
  obtain ⟨a,ha⟩ := SoleInternal.exists_best_head v i (insert t P)
    ⟨t,Finset.mem_insert_self _ _⟩
  exact (two_five_top_beats_width h d hno i hi ht ha t ht).trans_le
    (value_erase_le v h.nonnegative i (insert t P) a ha.omitted)

/-- A literal three-active-row verification rule with a bare X mate.
No bound on the cardinality of the active packets is hidden here. -/
theorem complete_bare_X_direct
    {v : Valuation} (hn : Nonnegative v) (x : Good) (A C D : Finset Good)
    (hc : Complete (![A,{x},C,D] : Agent → Finset Good))
    (hAC : Buys v 0 A C) (hAD : Buys v 0 A D)
    (hCA : Buys v 2 C A) (hCD : Buys v 2 C D)
    (hDA : Buys v 3 D A) (hDC : Buys v 3 D C)
    (hBA : HeadBound v 1 A (v 1 x)) (hBC : HeadBound v 1 C (v 1 x))
    (hBD : HeadBound v 1 D (v 1 x)) : HasCompleteEFX v := by
  apply all_literal hn (![A,{x},C,D] : Agent → Finset Good) hc
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first | exact False.elim (hij rfl) | skip
  · exact singleton_buys hn 0 A x
  · exact hAC
  · exact hAD
  · simpa [Buys,HeadBound,value] using hBA
  · simpa [Buys,HeadBound,value] using hBC
  · simpa [Buys,HeadBound,value] using hBD
  · exact hCA
  · exact singleton_buys hn 2 C x
  · exact hCD
  · exact hDA
  · exact singleton_buys hn 3 D x
  · exact hDC

end OneDefect
end Pro22TwoClans

