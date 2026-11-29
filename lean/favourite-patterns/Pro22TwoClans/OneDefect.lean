import Pro22TwoClans.OneDefectStrictMark
import Pro22TwoClans.OneDefectScalarRestoration

/-!
Complete one-missing-pure-pair-cap sector of the pinned two-clan route.
The exceptional row is restored at its original valuation in every
allocation. The repaired whole-D-bank exchange is documented alongside
its explicit countercheck; no completion callback remains in these exports.
                                                            
-/

set_option maxHeartbeats 7000000
set_option maxRecDepth 5000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird

namespace OneDefect

theorem scalar_X_four_spend_zero
    {v : Valuation} {x y t : Good} {P W : Finset Good}
    (h : Context v x y) (d : ScalarTwoFive v x y P W) (ht : t ∈ W)
    (hpaid : v 0 x < value v 0 (W.erase t)) : HasCompleteEFX v := by
  have hs := d.stock.transfer ht
  have hQc : (insert t P).card = 3 := by
    rw [Finset.card_insert_of_notMem (d.not_short ht),d.short_card]
  have hUc : (W.erase t).card = 4 := by rw [Finset.card_erase_of_mem ht,d.wide_card]
  exact pure_two_active_complete h hs.symm
    (fun g hg => ((h.pairCap 0 (by decide)).head hs.left_subset (by rw [hQc]) g hg).trans hpaid.le)
    (d.C_transfer h ht)
    ⟨(d.width_caps 1 (by decide)).head (Finset.erase_subset _ _) (by rw [hUc]),
      (h.pairCap 1 (by decide)).head hs.left_subset (by rw [hQc])⟩
    ⟨(d.width_caps 3 (by decide)).head (Finset.erase_subset _ _) (by rw [hUc]),
      (h.pairCap 3 (by decide)).head hs.left_subset (by rw [hQc])⟩

theorem scalar_X_four_spend_at
    {v : Valuation} {x y t : Good} {P W : Finset Good}
    (h : Context v x y) (d : ScalarTwoFive v x y P W)
    (i : Agent) (hi : i = 0 ∨ i = 1) (ht : t ∈ W)
    (hpaid : v i x < value v i (W.erase t)) : HasCompleteEFX v := by
  rcases hi with rfl | rfl
  · exact scalar_X_four_spend_zero h d ht hpaid
  · apply unpermute_rows_complete_efx (Equiv.swap 0 1)
    exact scalar_X_four_spend_zero h.swapX d.swapX ht
      (by simpa [value] using hpaid)

/-- The complete C-scalar 2/5 branch, including both native width
spends and the fully restored D-width outlet. -/
theorem scalar_two_five_complete
    {v w : Valuation} {x y : Good} (p : Promotion v w x y)
    {P W : Finset Good} (hs : ScalarStock (pureGoods x y) P W)
    (hscalar : ScalarEFX v 2 P W) (hP : P.card = 2) (hW : W.card = 5) :
    HasCompleteEFX v := by
  classical
  by_contra hno
  let h := p.original
  have d : ScalarTwoFive v x y P W :=
    ⟨hs,hP,hW,hscalar,restricted_scalar_caps p hno hs hscalar⟩
  by_cases hBW : HeadBound v 1 W (v 1 x)
  · by_cases hDW : HeadBound v 3 W (v 3 y)
    · have hB : HeadBound v 1 P (v 1 x) ∧ HeadBound v 1 W (v 1 x) :=
        ⟨small_bundle_head_le_favorite v h.nonnegative 1 x (h.favorite 1) P hP.le,hBW⟩
      have hD : HeadBound v 3 P (v 3 y) ∧ HeadBound v 3 W (v 3 y) :=
        ⟨small_bundle_head_le_favorite v h.nonnegative 3 y (h.favorite 3) P hP.le,hDW⟩
      apply hno
      by_cases hAP : value v 0 W ≤ value v 0 P
      · exact pure_two_active_complete h hs (buys_of_whole_le h.nonnegative 0 hAP)
          hscalar.1 hB hD
      · exact pure_two_active_complete h hs.symm
          (buys_of_whole_le h.nonnegative 0 (lt_of_not_ge hAP).le)
          hscalar.2 ⟨hB.2,hB.1⟩ ⟨hD.2,hD.1⟩
    · obtain ⟨t,ht,hpaid⟩ := (not_headBound_iff v 3 W (v 3 y)).mp hDW
      exact hno (scalar_D_four_restore h d hno ht hpaid)
  · obtain ⟨t,ht,hpaid⟩ := (not_headBound_iff v 1 W (v 1 x)).mp hBW
    exact hno (scalar_X_four_spend_at h d 1 (Or.inr rfl) ht hpaid)

/-- Complete original-price canonical exceptional-row sector. -/
theorem complete
    {v : Valuation} {x y : Good} (h : Context v x y) : HasCompleteEFX v := by
  classical
  obtain ⟨w,p⟩ := exists_promotion h
  rcases scalar_seven_or_strict_singleton v h.nonnegative 2 (pureGoods x y)
      (pureGoods_card h.distinct) with ⟨P,W,hcut,hwidth⟩ | ⟨m,hm,hd⟩
  · have hs : ScalarStock (pureGoods x y) P W := ⟨hcut.1,hcut.2.1⟩
    rcases hwidth with ⟨hP,hW⟩ | ⟨hP,hW⟩
    · exact scalar_two_five_complete p hs hcut.2.2 hP hW
    · exact scalar_three_four_complete p hs hcut.2.2 hP hW
  · by_contra hno
    let R := (pureGoods x y).erase m
    have hs : ScalarStock (pureGoods x y) ({m} : Finset Good) R := by
      simpa [R,Finset.sdiff_singleton_eq_erase] using PairCaps.sdiff_stock (Finset.singleton_subset_iff.mpr hm)
    have hscalar : ScalarEFX v 2 ({m} : Finset Good) R := by
      constructor
      · exact singleton_buys h.nonnegative 2 R m
      · intro g hg
        simpa [value] using (hd g hg).le
    have hmark : StrictMark v x y m := by
      refine ⟨hm,hd,?_⟩
      intro i hi
      apply restricted_scalar_caps p hno hs hscalar i
      rcases hi with rfl | rfl | rfl <;> decide
    exact hno (strict_mark_complete h hmark)

/-- Normalize only agent rows and, when needed, exchange the names of
the two physical favorites. The Fin9 physical order is never permuted. -/
theorem normalize_defect (x y : Good) (hxy : x ≠ y) (k : Agent) :
    ∃ (e : Equiv.Perm Agent) (a b : Good), a ≠ b ∧
      pureGoods a b = pureGoods x y ∧ e 2 = k ∧
      ∀ i, twoClanAnchors x y (e i) = twoClanAnchors a b i := by
  classical
  let c : Equiv.Perm Agent := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
  have hL : pureGoods y x = pureGoods x y := by
    ext g
    simp [pureGoods,or_comm]
  fin_cases k
  · refine ⟨c,y,x,hxy.symm,hL,by simp [c,Equiv.swap_apply_def],?_⟩
    intro i
    fin_cases i <;> simp [c,twoClanAnchors,Equiv.swap_apply_def]
  · refine ⟨c.trans (Equiv.swap 0 1),y,x,hxy.symm,hL,by simp [c,Equiv.swap_apply_def],?_⟩
    intro i
    fin_cases i <;> simp [c,twoClanAnchors,Equiv.swap_apply_def]
  · exact ⟨Equiv.refl Agent,x,y,hxy,rfl,rfl,fun _ => rfl⟩
  · refine ⟨Equiv.swap 2 3,x,y,hxy,rfl,by simp,?_⟩
    intro i
    fin_cases i <;> simp [twoClanAnchors,Equiv.swap_apply_def]

end OneDefect

/-- The entire original-price two-clan pattern with at most one
uncapped pure-pair row. All native favorites may tie, and every physical
deletion, including deletion of a zero-priced good, is verified. -/
theorem complete_of_one_pure_pair_defect
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (k : Agent)
    (hcap : ∀ i, i ≠ k → PairCaps.CapAt v i (pureGoods x y) 2
      (v i (twoClanAnchors x y i))) : HasCompleteEFX v := by
  obtain ⟨e,a,b,hab,hL,hek,hnative⟩ := OneDefect.normalize_defect x y hxy k
  let w : Valuation := fun i g => v (e i) g
  have h : OneDefect.Context w a b := by
    constructor
    · exact fun i g => hn (e i) g
    · exact hab
    · intro i g
      have hh := hp (e i) g
      simpa only [hnative i] using hh
    · intro i hi T hT hc
      have heik : e i ≠ k := by
        intro hh
        apply hi
        exact e.injective (hh.trans hek.symm)
      have hT' : T ⊆ pureGoods x y := by simpa only [hL] using hT
      have hh := hcap (e i) heik T hT' hc
      simpa only [hnative i,value] using hh
  exact unpermute_rows_complete_efx e (OneDefect.complete h)

end Pro22TwoClans

