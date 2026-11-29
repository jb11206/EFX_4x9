import EFXFourThird.ShiftedHallGreatestPHighQuartet

/-! Exact paid native Q extracted from the final high-s D refusal. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

structure ShiftedHallHighDRefusal (v : Valuation) (x y z p q r s d : Good) : Prop where
  d_mem : d ∈ insert r (insert q (shiftedHallPair x y z p q r s))
  d_min : ∀ t ∈ insert r (insert q (shiftedHallPair x y z p q r s)), v 3 d ≤ v 3 t
  q_kept : q ∈ (insert r (insert q (shiftedHallPair x y z p q r s))).erase d
  paid_triple : v 3 z + v 3 p <
    value v 3 ((insert r (insert q (shiftedHallPair x y z p q r s))).erase d)
  native_pair : v 3 z < value v 3
    (((insert r (insert q (shiftedHallPair x y z p q r s))).erase d).erase q)
  pair_size : (((insert r (insert q (shiftedHallPair x y z p q r s))).erase d).erase q).card = 2
  marks : ∀ (i : Agent), i = 0 ∨ i = 1 → ∀ t ∈ threeTails x y z,
    t ∉ (((insert r (insert q (shiftedHallPair x y z p q r s))).erase d).erase q) →
      v i z + v i t < v i x

set_option maxHeartbeats 2200000 in
theorem shifted_hall_p_high_D_refusal_extract
    {v : Valuation} {x y z p q r s : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (pGreat : ∀ t ∈ shiftedHallJ q r s, v 3 t ≤ v 3 p)
    (refuse : ∃ t ∈ insert r (insert q (shiftedHallPair x y z p q r s)),
      v 3 z + v 3 p <
      value v 3 ((insert r (insert q (shiftedHallPair x y z p q r s))).erase t)) :
    ∃ d, ShiftedHallHighDRefusal v x y z p q r s d := by
  let P := shiftedHallPair x y z p q r s
  let W := insert r (insert q P)
  obtain ⟨_,wc,wL⟩ := shifted_hall_p_high_quartet_stock ctx h bad
  obtain ⟨e,he,invoice⟩ := refuse
  have wc' : W.card = 4 := wc
  obtain ⟨d,hd,min⟩ := Finset.exists_min_image W (v 3) (Finset.card_pos.mp (by rw [wc']; decide))
  have small := shifted_hall_cheapest_head_value v 3 W d hd min e he
  have hExp : v 3 z + v 3 p < value v 3 (W.erase d) := invoice.trans_le small
  have qW : q ∈ W := by simp [W]
  have hqD := pGreat q (by simp [shiftedHallJ])
  have oldQR := shifted_hall_J_physical_crops bad
  obtain ⟨qr,_,rs,_,_,_⟩ := oldQR
  have qP : q ∉ P := by
    intro hh
    exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase
      (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hh)))).1 rfl
  have oldSCrop : (shiftedHallTails x y z p q).erase s = insert r P := by
    let T := shiftedHallTails x y z p q
    have hsT : s ∈ T := Finset.mem_of_mem_erase bad.s_mem
    have hr : r ∈ T.erase s := Finset.mem_erase.mpr ⟨rs,bad.r_mem⟩
    have e : (T.erase s).erase r = P := by
      change (T.erase s).erase r = (T.erase r).erase s
      ext g
      simp only [Finset.mem_erase]
      tauto
    exact (Finset.insert_erase hr).symm.trans (congrArg (insert r) e)
  have notQ : d ≠ q := by
    intro hdq
    have cost := hExp
    rw [hdq] at cost
    change v 3 z + v 3 p < value v 3 ((insert r (insert q P)).erase q) at cost
    rw [Finset.erase_insert_of_ne qr.symm,Finset.erase_insert qP,← oldSCrop] at cost
    have safe := h.d_heads s (Finset.mem_of_mem_erase bad.s_mem)
    change value v 3 ((shiftedHallTails x y z p q).erase s) ≤ _ at safe
    linarith
  let U := W.erase d
  let Q := U.erase q
  have qu : q ∈ U := Finset.mem_erase.mpr ⟨notQ.symm,qW⟩
  have uc : U.card = 3 := by rw [Finset.card_erase_of_mem hd,wc']
  have qc : Q.card = 2 := by rw [Finset.card_erase_of_mem qu,uc]
  have qsub : Q ⊆ threeTails x y z :=
    (Finset.erase_subset _ _).trans ((Finset.erase_subset _ _).trans wL)
  have budget : v 3 z < value v 3 Q := by
    have hpay := value_erase v 3 q U qu
    change value v 3 U = v 3 q + value v 3 Q at hpay
    change v 3 z + v 3 p < value v 3 U at hExp
    linarith
  refine ⟨d,hd,min,qu,hExp,budget,qc,?_⟩
  intro i hi t ht fresh
  by_contra! charge
  exact fresh (three_anchors_paid_pair_contains_paid_pad ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz
    ctx.no_seed hi (Or.inr rfl) ht charge Q qsub qc budget.le)

end EFXFourThird
