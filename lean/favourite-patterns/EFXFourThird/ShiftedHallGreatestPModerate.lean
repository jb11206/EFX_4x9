import EFXFourThird.ShiftedHallGreatestPOldCrop

/-! The entire ordinary C-price interval in the greatest-original-p
ladder. The two physical choices are verified at their literal heads. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 1800000 in
theorem shifted_hall_p_literal_C_scalar_prices
    {v : Valuation} {x y z p q r s t u : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (ht : t ∈ shiftedHallJ q r s) (hu : u ∈ shiftedHallJ q r s)
    (su : s ≠ u)
    (pGreat : ∀ d ∈ shiftedHallJ q r s, v 3 d ≤ v 3 p)
    (crop : (shiftedHallJ q r s).erase t = ({s,u} : Finset Good))
    (cheap : ∀ d ∈ shiftedHallPair x y z p q r s, v 2 t ≤ v 2 d)
    (pBill : value v 2 (shiftedHallPair x y z p q r s) ≤ v 2 y + v 2 s + v 2 u)
    (sBill : v 2 y + v 2 s ≤ value v 2 (shiftedHallPair x y z p q r s) + v 2 t)
    (uBill : v 2 y + v 2 u ≤ value v 2 (shiftedHallPair x y z p q r s) + v 2 t) :
    HasCompleteEFX v := by
  let P := shiftedHallPair x y z p q r s
  let K : Finset Good := {s,u}
  let F := insert t P
  let G := insert y K
  obtain ⟨st,_,jsub⟩ := shifted_hall_greatest_p_stock ctx h bad
  have tP : t ∉ P := fun hh => Finset.disjoint_left.mp st.disjoint hh (Finset.mem_insert_of_mem ht)
  have sJ : s ∈ shiftedHallJ q r s := by simp [shiftedHallJ]
  have ys := (threeTails_avoids (Finset.mem_of_mem_erase (jsub sJ))).2.1.symm
  have yu := (threeTails_avoids (Finset.mem_of_mem_erase (jsub hu))).2.1.symm
  have kc : K.card = 2 := by simp [K,Finset.card_insert_of_notMem,su]
  have hyK : y ∉ K := by simp [K,ys,yu]
  have fTot : value v 2 F = v 2 t + value v 2 P := value_insert v 2 t _ tP
  have gTot : value v 2 G = v 2 y + v 2 s + v 2 u :=
    shifted_hall_p_y_pair_head_full ctx.nonnegative 2 ys yu su
  have fav : Favorite v 2 y := ctx.favorites 2
  have pureK : value v 2 K ≤ value v 2 F := by
    rw [value_physical_pair v 2 su]
    linarith [fav s]
  have mixedK : ∀ d ∈ K, v 2 y + v 2 d ≤ value v 2 F := by
    intro d hd
    rcases Finset.mem_insert.mp hd with he | he
    · rw [he]; linarith
    · rw [Finset.mem_singleton.mp he]; linarith
  apply shifted_hall_greatest_p_C_scalar ctx h bad ht pGreat
  rw [crop]
  exact ⟨fun g hg => (shifted_hall_p_pure_receipt_at_actual_max 2 tP cheap g hg).trans
      (by rw [gTot]; exact pBill),
    literal_insert_pair_heads 2 K y _ kc hyK pureK mixedK⟩

set_option maxHeartbeats 2400000 in
theorem shifted_hall_greatest_p_moderate_C_complete
    {v : Valuation} {x y z p q r s : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (pGreat : ∀ d ∈ shiftedHallJ q r s, v 3 d ≤ v 3 p)
    (lowQR : v 2 q + v 2 r < value v 2 (shiftedHallPair x y z p q r s) - v 2 y)
    (lo : value v 2 (shiftedHallPair x y z p q r s) - v 2 y - max (v 2 q) (v 2 r) ≤ v 2 s)
    (hi : v 2 s ≤ value v 2 (shiftedHallPair x y z p q r s) - v 2 y + max (v 2 q) (v 2 r)) :
    HasCompleteEFX v := by
  let P := shiftedHallPair x y z p q r s
  let J := shiftedHallJ q r s
  obtain ⟨qr,qs,rs,cropQ,cropR,_⟩ := shifted_hall_J_physical_crops bad
  obtain ⟨_,_,_,_,delta⟩ := shifted_hall_paid_P_guard ctx h bad
  have qJ : q ∈ J := by simp [J,shiftedHallJ]
  have rJ : r ∈ J := by simp [J,shiftedHallJ]
  have qCheap : ∀ d ∈ P, v 2 q ≤ v 2 d := by
    intro d hd
    linarith [delta d hd,ctx.nonnegative 2 r]
  have rCheap : ∀ d ∈ P, v 2 r ≤ v 2 d := by
    intro d hd
    linarith [delta d hd,ctx.nonnegative 2 q]
  have Q : J.erase q = ({s,r} : Finset Good) :=
    cropQ.trans (Finset.pair_comm r s)
  have R : J.erase r = ({s,q} : Finset Good) :=
    cropR.trans (Finset.pair_comm q s)
  by_cases sLow : v 2 s ≤ value v 2 P - v 2 y
  · rcases le_total (v 2 q) (v 2 r) with qle | rle
    · rw [max_eq_right qle] at lo
      exact shifted_hall_p_literal_C_scalar_prices ctx h bad qJ rJ rs.symm pGreat Q qCheap
        (by linarith) (by linarith [ctx.nonnegative 2 q]) (by linarith [ctx.nonnegative 2 q])
    · rw [max_eq_left rle] at lo
      exact shifted_hall_p_literal_C_scalar_prices ctx h bad rJ qJ qs.symm pGreat R rCheap
        (by linarith) (by linarith [ctx.nonnegative 2 r]) (by linarith [ctx.nonnegative 2 r])
  push Not at sLow
  rcases le_total (v 2 q) (v 2 r) with qle | rle
  · rw [max_eq_right qle] at hi
    exact shifted_hall_p_literal_C_scalar_prices ctx h bad rJ qJ qs.symm pGreat R rCheap
      (by linarith [ctx.nonnegative 2 q]) (by linarith) (by linarith [ctx.nonnegative 2 r])
  · rw [max_eq_left rle] at hi
    exact shifted_hall_p_literal_C_scalar_prices ctx h bad qJ rJ rs.symm pGreat Q qCheap
      (by linarith [ctx.nonnegative 2 r]) (by linarith) (by linarith [ctx.nonnegative 2 q])

end EFXFourThird
