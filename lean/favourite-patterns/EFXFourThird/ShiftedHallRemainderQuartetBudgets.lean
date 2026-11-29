import EFXFourThird.ShiftedHallRemainderSecond
import EFXFourThird.PaddedNativePWidePrices

/-! The original modified quartet P+a+p and its literal replacement
budget at D, plus C's protection of every physical two-head. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 1600000 in
theorem shifted_hall_remainder_quartet_budgets
    {v : Valuation} {x y z p q r s a b : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (geo : ShiftedHallRemainderGeometry x y z p q r s a b)
    (pb : v 3 p ≤ v 3 b) (qb : v 3 q ≤ v 3 b)
    (cAlert : value v 2 (shiftedHallPair x y z p q r s) - v 2 y + v 2 a < v 2 q) :
    let W := insert p (insert a (shiftedHallPair x y z p q r s))
    W.card = 4 ∧ W ⊆ threeTails x y z ∧
    v 2 y ≤ value v 2 W ∧
    (∀ t ∈ W, value v 3 (W.erase t) ≤ v 3 z + v 3 b) ∧
    ∀ H : Finset Good, H ⊆ W → H.card = 2 → value v 2 H ≤ v 2 y + v 2 q := by
  dsimp
  let T := shiftedHallTails x y z p q
  let P := shiftedHallPair x y z p q r s
  let R := insert a P
  let W := insert p R
  obtain ⟨pc,pl,_,_,delta⟩ := shifted_hall_paid_P_guard ctx h bad
  have Tsub : T ⊆ threeTails x y z := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
  have pL := Finset.mem_of_mem_erase h.p_mem
  have aL := Tsub geo.a_mem
  have aT : a ∈ T := geo.a_mem
  have bT : b ∈ T := geo.b_mem
  have hc : T.erase b = R := geo.a_crop
  have hR : R ⊆ T := by rw [← hc]; exact Finset.erase_subset _ _
  have pT : p ∉ T := Finset.notMem_erase _ _
  have pR : p ∉ R := fun ht => pT (hR ht)
  have bR : b ∉ R := by rw [← hc]; exact Finset.notMem_erase _ _
  have orig : T = insert b R := by rw [← hc,Finset.insert_erase bT]
  have rValue : value v 2 R = v 2 a + value v 2 P := value_insert v 2 a P geo.a_not_P
  have ww : W.card = 4 := by
    change (insert p (insert a P)).card = 4
    rw [Finset.card_insert_of_notMem pR,Finset.card_insert_of_notMem geo.a_not_P,pc]
  have wPure : W ⊆ threeTails x y z :=
    Finset.insert_subset_iff.mpr ⟨pL,hR.trans Tsub⟩
  have paid := bad.c_expensive
  change v 2 y + v 2 p < value v 2 P at paid
  have pToW : P ⊆ W := (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
  have pW := value_subset_monotone ctx.nonnegative 2 pToW
  have yR : value v 2 R < v 2 y + v 2 q := by
    change value v 2 P - v 2 y + v 2 a < v 2 q at cAlert
    linarith
  refine ⟨ww,wPure,by linarith [ctx.nonnegative 2 p],?_,?_⟩
  · intro t ht
    change t ∈ W at ht
    change value v 3 (W.erase t) ≤ v 3 z + v 3 b
    by_cases hp : t = p
    · subst t
      rw [show W.erase p = R from Finset.erase_insert pR,← hc]
      exact (h.d_heads b bT).trans (by linarith)
    have tR := (Finset.mem_insert.mp ht).resolve_left hp
    have tb : t ≠ b := fun he => bR (he ▸ tR)
    have pFresh : p ∉ R.erase t := fun ht => pR (Finset.mem_of_mem_erase ht)
    have bFresh : b ∉ R.erase t := fun ht => bR (Finset.mem_of_mem_erase ht)
    have tOld : t ∈ T := hR tR
    have cap := h.d_heads t tOld
    change value v 3 (T.erase t) ≤ _ at cap
    rw [orig,Finset.erase_insert_of_ne tb.symm,value_insert v 3 b _ bFresh] at cap
    change value v 3 ((insert p R).erase t) ≤ _
    rw [Finset.erase_insert_of_ne (Ne.symm hp),value_insert v 3 p _ pFresh]
    linarith
  · intro H sub hcH
    by_cases hp : p ∈ H
    · have hOne : (H.erase p).card = 1 := by rw [Finset.card_erase_of_mem hp,hcH]
      obtain ⟨d,hd⟩ := Finset.card_eq_one.mp hOne
      have hd' : d ∈ H.erase p := by rw [hd]; simp
      obtain ⟨dp,dm⟩ := Finset.mem_erase.mp hd'
      have dR : d ∈ R := (Finset.mem_insert.mp (sub dm)).resolve_left dp
      have eqH : H = ({p,d} : Finset Good) := by
        rw [← hd,Finset.insert_erase hp]
      have cy : Favorite v 2 y := ctx.favorites 2
      rw [eqH,value_physical_pair v 2 dp.symm]
      rcases Finset.mem_insert.mp dR with he | he
      · rw [he]; linarith [ctx.nonnegative 2 y]
      · linarith [cy d,ctx.nonnegative 2 a]
    · have hIn : H ⊆ R := by
        intro d hd
        exact (Finset.mem_insert.mp (sub hd)).resolve_left (fun he => hp (he ▸ hd))
      exact (value_subset_monotone ctx.nonnegative 2 hIn).trans yR.le

end EFXFourThird
