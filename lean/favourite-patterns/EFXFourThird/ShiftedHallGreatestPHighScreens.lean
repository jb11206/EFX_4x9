import EFXFourThird.ShiftedHallGreatestPModerate

/-! Exact greatest-p high-C-s double-screen. If neither actual 3/3
trial works, the original y+s receipt buys every physical W head at B and C. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 2300000 in
theorem shifted_hall_greatest_p_high_s_screens
    {v : Valuation} {x y z p q r s : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (pGreat : ∀ d ∈ shiftedHallJ q r s, v 3 d ≤ v 3 p)
    (lowQR : v 2 q + v 2 r < value v 2 (shiftedHallPair x y z p q r s) - v 2 y)
    (hiS : value v 2 (shiftedHallPair x y z p q r s) - v 2 y +
      max (v 2 q) (v 2 r) < v 2 s) :
    HasCompleteEFX v ∨
      (let W := insert r (insert q (shiftedHallPair x y z p q r s))
       v 1 q + v 1 r < v 1 s ∧
       ∀ g ∈ W, value v 1 (W.erase g) ≤ v 1 y + v 1 s ∧
         value v 2 (W.erase g) ≤ v 2 y + v 2 s) := by
  let L := threeTails x y z
  let P := shiftedHallPair x y z p q r s
  let J := shiftedHallJ q r s
  let F := insert s P
  let G := insert y (J.erase s)
  let W := insert r (insert q P)
  obtain ⟨st,jc,jsub⟩ := shifted_hall_greatest_p_stock ctx h bad
  obtain ⟨pc,pl,_,_,_⟩ := shifted_hall_paid_P_guard ctx h bad
  obtain ⟨qr,qs,rs,cq,cr,cs⟩ := shifted_hall_J_physical_crops bad
  have qJ : q ∈ J := by simp [J,shiftedHallJ]
  have rJ : r ∈ J := by simp [J,shiftedHallJ]
  have sJ : s ∈ J := by simp [J,shiftedHallJ]
  have away (t : Good) (ht : t ∈ J) : t ∉ P :=
    fun hp => Finset.disjoint_left.mp st.disjoint hp (Finset.mem_insert_of_mem ht)
  have qP := away q qJ
  have rP := away r rJ
  have sP := away s sJ
  have yNot (t : Good) (ht : t ∈ J) : y ≠ t :=
    (threeTails_avoids (Finset.mem_of_mem_erase (jsub ht))).2.1.symm
  have yq := yNot q qJ
  have yr := yNot r rJ
  have ys := yNot s sJ
  have gval (i : Agent) : value v i G = v i y + v i q + v i r := by
    change value v i (insert y ((shiftedHallJ q r s).erase s)) = _
    rw [cs]
    exact shifted_hall_p_y_pair_head_full ctx.nonnegative i yq yr qr
  have fval (i : Agent) : value v i F = v i s + value v i P := value_insert v i s P sP
  have cPure : value v 2 G ≤ value v 2 F := by
    rw [gval,fval]
    linarith [ctx.nonnegative 2 s]
  by_cases bFirst : ∀ d ∈ F, value v 1 (F.erase d) ≤ value v 1 G
  · exact Or.inl (shifted_hall_greatest_p_C_chooses_pure ctx h bad sJ pGreat cPure bFirst)
  have firstFee : value v 1 G < value v 1 P ∨
      ∃ d ∈ P, value v 1 G < v 1 s + v 1 d := by
    by_cases raw : value v 1 G < value v 1 P
    · exact Or.inl raw
    right
    have hRaw := le_of_not_gt raw
    by_contra! mixed
    exact bFirst (literal_insert_pair_heads 1 P s _ pc sP hRaw (by
      intro d hd
      exact mixed d hd))
  have screen (t u : Good) (ht : t ∈ J) (hu : u ∈ J)
      (su : s ≠ u) (hCrop : J.erase t = ({s,u} : Finset Good))
      (maxB : max (v 1 q) (v 1 r) = v 1 t)
      (uLE : v 1 u ≤ v 1 q + v 1 r)
      (tLE : v 2 t ≤ max (v 2 q) (v 2 r)) :
      HasCompleteEFX v ∨ (v 1 q + v 1 r < v 1 s ∧
        ∀ g ∈ W, value v 1 (W.erase g) ≤ v 1 y + v 1 s ∧
          value v 2 (W.erase g) ≤ v 2 y + v 2 s) := by
    let E : Finset Good := {s,u}
    let Y := insert y E
    let H := insert t P
    have tp := away t ht
    have uc := ctx.pure_ceiling u (Finset.mem_of_mem_erase (jsub hu))
    have sc := ctx.pure_ceiling s (Finset.mem_of_mem_erase (jsub sJ))
    have totY (i : Agent) : value v i Y = v i y + v i s + v i u :=
      shifted_hall_p_y_pair_head_full ctx.nonnegative i ys (yNot u hu) su
    have totH (i : Agent) : value v i H = v i t + value v i P := value_insert v i t P tp
    have pref : value v 2 H ≤ value v 2 Y := by
      rw [totH,totY]
      linarith [ctx.nonnegative 2 u]
    by_cases bSecond : ∀ d ∈ Y, value v 1 (Y.erase d) ≤ value v 1 H
    · apply Or.inl
      apply shifted_hall_greatest_p_C_chooses_mixed ctx h bad ht pGreat
      · rw [hCrop]; exact pref
      · rw [hCrop]; exact bSecond
    have fee : value v 1 H < v 1 y + v 1 s ∨ value v 1 H < v 1 y + v 1 u := by
      by_contra! all
      have ec : E.card = 2 := by simp [E,Finset.card_insert_of_notMem,su]
      have hy : y ∉ E := by simp [E,ys,yNot u hu]
      have pure : value v 1 E ≤ value v 1 H := by
        rw [value_physical_pair v 1 su]
        linarith [all.1]
      refine bSecond (literal_insert_pair_heads 1 E y _ ec hy pure ?_)
      intro d hd
      rcases Finset.mem_insert.mp hd with he | he
      · rw [he]; exact all.1
      · rw [Finset.mem_singleton.mp he]; exact all.2
    have bHigh : v 1 y + v 1 q + v 1 r < v 1 y + v 1 s := by
      rcases firstFee with raw | ⟨d,hd,mixed⟩
      · rw [gval] at raw
        have unableU : ¬ value v 1 H < v 1 y + v 1 u := by
          rw [totH]
          linarith [ctx.nonnegative 1 t]
        have hs := fee.resolve_right unableU
        rw [totH] at hs
        linarith [ctx.nonnegative 1 t]
      · rw [gval] at mixed
        linarith [ctx.pure_ceiling d (pl hd)]
    have bH : value v 1 H < v 1 y + v 1 s := by
      rcases fee with hs | hs
      · exact hs
      · linarith
    have bq : value v 1 (insert q P) ≤ v 1 y + v 1 s := by
      rw [value_insert v 1 q P qP]
      have le := le_max_left (v 1 q) (v 1 r)
      rw [maxB] at le
      rw [totH] at bH
      linarith
    have br : value v 1 (insert r P) ≤ v 1 y + v 1 s := by
      rw [value_insert v 1 r P rP]
      have le := le_max_right (v 1 q) (v 1 r)
      rw [maxB] at le
      rw [totH] at bH
      linarith
    have cq' : value v 2 (insert q P) ≤ v 2 y + v 2 s := by
      rw [value_insert v 2 q P qP]
      linarith [le_max_left (v 2 q) (v 2 r)]
    have cr' : value v 2 (insert r P) ≤ v 2 y + v 2 s := by
      rw [value_insert v 2 r P rP]
      linarith [le_max_right (v 2 q) (v 2 r)]
    apply Or.inr
    refine ⟨by linarith,?_⟩
    intro g hg
    constructor
    · rcases padded_native_p_wide_actual_head_shapes (v := v) 1 pc qP rP qr.symm W rfl g hg with m | m | ⟨d,hd,m⟩
      · rw [m]; exact bq
      · rw [m]; exact br
      · rw [m]; linarith [ctx.pure_ceiling d (pl hd)]
    · rcases padded_native_p_wide_actual_head_shapes (v := v) 2 pc qP rP qr.symm W rfl g hg with m | m | ⟨d,hd,m⟩
      · rw [m]; exact cq'
      · rw [m]; exact cr'
      · have fav : Favorite v 2 y := ctx.favorites 2
        rw [m]; linarith [fav d,le_max_left (v 2 q) (v 2 r),ctx.nonnegative 2 q]
  rcases le_total (v 1 q) (v 1 r) with qb | rb
  · exact screen r q rJ qJ qs.symm (cr.trans (Finset.pair_comm q s)) (max_eq_right qb)
      (by linarith [ctx.nonnegative 1 r]) (le_max_right _ _)
  · exact screen q r qJ rJ rs.symm (cq.trans (Finset.pair_comm r s)) (max_eq_left rb)
      (by linarith [ctx.nonnegative 1 q]) (le_max_left _ _)

end EFXFourThird
