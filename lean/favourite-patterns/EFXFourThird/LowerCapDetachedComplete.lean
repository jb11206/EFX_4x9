import EFXFourThird.WeakBQuartetMixedLast
import EFXFourThird.WeakBMandatoryFull

/-! Complete exact lower detached pure-two cap, after the actual
second/third D-pad scalar, the two physical pad-rotation repairs,
and the final both-native mandatory market. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem weak_B_y_quartet_complete
    {v : Valuation} {x y z p q : Good} {P K : Finset Good}
    (ctx : OrientedThreeAnchors v x y z) (cut : LowerCapYQuartet v x y z p P K)
    (pp : LowerCapLegalPad v x y z p) (qP : q ∈ P)
    (qMax : ∀ t ∈ threeTails x y z, v 3 t ≤ v 3 q)
    (low : value v 1 ((threeTails x y z).erase q) < v 1 y)
    (dCap : NativePurePairCap v 3 z (threeTails x y z))
    (pd : ∀ t ∈ K, v 3 t ≤ v 3 p)
    (promote : ∀ u ∈ (threeTails x y z).erase p, v 3 p < v 3 u →
      LowerCapLegalPad v x y z u ∧ (∀ T : Finset Good, T ⊆ (threeTails x y z).erase u →
        T.card = 3 → value v 1 T ≤ v 1 y)) :
    HasCompleteEFX v := by
  by_cases aPay : ∀ t ∈ insert y K, value v 0 ((insert y K).erase t) ≤ v 0 x
  · by_cases dPay : ∀ t ∈ insert y K, value v 3 ((insert y K).erase t) ≤ v 3 z + v 3 p
    · exact lower_cap_y_quartet_guarded ctx cut pp.native dPay aPay
    push Not at dPay
    exact weak_B_quartet_only_D_refuses ctx cut pp.native pd dCap pp.pays aPay dPay
  push Not at aPay
  obtain ⟨t,ht,fee⟩ := aPay
  rcases Finset.mem_insert.mp ht with he | ht
  · subst t
    rw [Finset.erase_insert cut.k_ne_y] at fee
    exact weak_B_quartet_pure_A_refusal ctx cut pp.native qP qMax low dCap fee
  have yn := (threeTails_avoids (Finset.mem_of_mem_erase (cut.kPure ht))).2.1.symm
  rw [Finset.erase_insert_of_ne yn] at fee
  rcases weak_B_quartet_first_mixed_A_crop ctx cut pp.native pd dCap ht fee with h | ⟨d,hd,dMax,high⟩
  · exact h
  rcases weak_B_quartet_second_mixed_A_crop ctx cut pp.native pp.pays hd dMax high with h |
    ⟨l,hl,lMin,cExp⟩
  · exact h
  exact weak_B_quartet_last_mixed_C_extraction ctx cut pp.native dCap pd promote hd dMax high hl lMin cExp

set_option maxHeartbeats 2600000 in
theorem lower_cap_detached_complete
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    (dCap : NativePurePairCap v 3 z (threeTails x y z)) :
    HasCompleteEFX v := by
  rcases lower_cap_complete_or_actual_weak_B ctx dCap with h | ⟨q,front,strict⟩
  · exact h
  rcases weak_B_native_rank_router ctx dCap front strict with h | ⟨m,n,hm,hn,mMax,nMax,ml,nl,last⟩
  · exact h
  let L := threeTails x y z
  have low : value v 1 (L.erase q) < v 1 y :=
    front.low.2.2.2.1.trans_le (max_le ctx.anchor_order (ctx.pure_ceiling q front.qPure))
  have qCap (T : Finset Good) (ts : T ⊆ L.erase q) (_ : T.card = 3) :
      value v 1 T ≤ v 1 y := (value_subset_monotone ctx.nonnegative 1 ts).trans low.le
  have qLegal : LowerCapLegalPad v x y z q :=
    lower_cap_legal_pad_under_two_exceptions ctx dCap front.qPure ∅ (by simp)
      (fun a ah _ => front.greatest a (Finset.mem_of_mem_erase ah))
  rcases last with ⟨P,K,res⟩ | ⟨noM,last⟩
  · have promotion (u : Good) (hu : u ∈ L.erase m) (big : v 3 m < v 3 u) :
        LowerCapLegalPad v x y z u ∧ (∀ T : Finset Good, T ⊆ L.erase u → T.card = 3 → value v 1 T ≤ v 1 y) := by
      have uL := Finset.mem_of_mem_erase hu
      have eq : u = q := by
        by_contra he
        exact (not_lt_of_ge (mMax u (Finset.mem_erase.mpr ⟨he,uL⟩))) big
      subst u
      exact ⟨qLegal,qCap⟩
    exact weak_B_y_quartet_complete ctx res.old ml (res.markers (Finset.mem_singleton_self _))
      front.greatest low dCap res.dCheap promotion
  rcases last with ⟨P,K,res⟩ | ⟨noN,gPay⟩
  · have mCap (T : Finset Good) (ts : T ⊆ L.erase m) (tc : T.card = 3) :
        value v 1 T ≤ v 1 y := no_B_strict_triple_away_caps_smaller ctx ml.native noM T ts tc.le
    have promotion (u : Good) (hu : u ∈ L.erase n) (big : v 3 n < v 3 u) :
        LowerCapLegalPad v x y z u ∧ (∀ T : Finset Good, T ⊆ L.erase u → T.card = 3 → value v 1 T ≤ v 1 y) := by
      have uL := Finset.mem_of_mem_erase hu
      by_cases qq : u = q
      · subst u; exact ⟨qLegal,qCap⟩
      have eq : u = m := by
        by_contra he
        exact (not_lt_of_ge (nMax u (Finset.mem_erase.mpr ⟨he,Finset.mem_erase.mpr ⟨qq,uL⟩⟩))) big
      subst u
      exact ⟨ml,mCap⟩
    exact weak_B_y_quartet_complete ctx res.old nl (res.markers (Finset.mem_insert_self _ _))
      front.greatest low dCap res.dCheap promotion
  exact weak_B_both_native_mandatory_complete ctx front hm hn mMax nMax ml nl noM noN gPay

end EFXFourThird
