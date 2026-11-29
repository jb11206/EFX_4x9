import Pro211HigherCap.OnePadMixed
import Pro211HigherCap.OnePadHigh
import Pro211HigherCap.NativeThreeFour
import Pro211HigherCap.NativeOutsideSort
import Pro211HigherCap.OnePadUpperTools

import Pro211HigherCap.UpperPaidTriplet

/-! Exhaust the upper C gap using the native D rank intervals from the
pinned proof. No B purchase premise is added. UNCHECKED SOURCE. -/
namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation
set_option maxHeartbeats 0

theorem one_pad_upper_below_high_sorted
    {v : Valuation} (h : NativeNumeric v) (one : NativeOnePad v)
    (ordinary : ∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1)
    (spare : NativeCSpare v) (aWide : NativeZThreeCap v 0)
    (r87 : v 3 8 ≤ v 3 7) (r76 : v 3 7 ≤ v 3 6) (r65 : v 3 6 ≤ v 3 5)
    (below : v 3 3 + v 3 4 - v 3 2 < v 3 5 + v 3 6 + v 3 7) :
    HasCompleteEFX v := by
  classical
  have dPaid := h.d_paid
  have n2 := h.nonnegative 3 2
  have z2 := h.favorites 3 2
  dsimp [EFXFourThird.threeAnchors] at z2
  have n3 := h.nonnegative 3 3
  have z3 := h.favorites 3 3
  dsimp [EFXFourThird.threeAnchors] at z3
  have n4 := h.nonnegative 3 4
  have z4 := h.favorites 3 4
  dsimp [EFXFourThird.threeAnchors] at z4
  have n5 := h.nonnegative 3 5
  have z5 := h.favorites 3 5
  dsimp [EFXFourThird.threeAnchors] at z5
  obtain ⟨p5,q5⟩ := h.d_native 5 (by decide)
  have n6 := h.nonnegative 3 6
  have z6 := h.favorites 3 6
  dsimp [EFXFourThird.threeAnchors] at z6
  obtain ⟨p6,q6⟩ := h.d_native 6 (by decide)
  have n7 := h.nonnegative 3 7
  have z7 := h.favorites 3 7
  dsimp [EFXFourThird.threeAnchors] at z7
  obtain ⟨p7,q7⟩ := h.d_native 7 (by decide)
  have n8 := h.nonnegative 3 8
  have z8 := h.favorites 3 8
  dsimp [EFXFourThird.threeAnchors] at z8
  obtain ⟨p8,q8⟩ := h.d_native 8 (by decide)
  have d5 := one 5 (by decide)
  have d6 := one 6 (by decide)
  have d7 := one 7 (by decide)
  have d8 := one 8 (by decide)
  by_cases firstBand : v 3 3 + v 3 4 - v 3 2 ≤ v 3 5 + v 3 7 + v 3 8
  · let e : Equiv.Perm Good := Equiv.swap 5 6
    have fixed : ∀ t : Good, t.val < 5 → e t = t := by
      dsimp [e]
      decide
    let w : Valuation := fun i t => v i (e t)
    have scalar : ScalarIsEFX w 3 ({3,4,5} : Finset Good) ({2,6,7,8} : Finset Good) := by
      constructor
      · intro t ht
        simp only [Finset.mem_insert,Finset.mem_singleton] at ht
        rcases ht with rfl|rfl|rfl <;> simp [w,e,value,Equiv.swap_apply_def] <;> linarith
      · intro t ht
        simp only [Finset.mem_insert,Finset.mem_singleton] at ht
        rcases ht with rfl|rfl|rfl|rfl <;> simp [w,e,value,Equiv.swap_apply_def] <;> linarith
    exact unpermute_goods_complete_efx e
      (one_pad_padded_scalar_complete (h.permute e fixed) (one.permute e fixed)
        (native_ordinary_permute ordinary e fixed) (spare.permute e fixed)
        (aWide.permute e fixed) scalar)
  by_cases middle : v 3 3 + v 3 4 - v 3 2 < v 3 5 + v 3 6 - v 3 7
  · have gMax : ∀ t : Good, 5 ≤ t.val → v 3 t ≤ v 3 5 := by
      intro t ht
      have physical : ∀ a : Good, 5≤a.val → a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by decide
      rcases physical t ht with rfl|rfl|rfl|rfl
      · exact le_rfl
      · exact r65
      · exact r76.trans r65
      · exact (r87.trans r76).trans r65
    have scalar : ScalarIsEFX v 3 ({2,5,6} : Finset Good) ({3,4,7,8} : Finset Good) := by
      constructor
      · intro t ht
        simp only [Finset.mem_insert,Finset.mem_singleton] at ht
        rcases ht with rfl|rfl|rfl <;> simp [value] <;> linarith
      · intro t ht
        simp only [Finset.mem_insert,Finset.mem_singleton] at ht
        rcases ht with rfl|rfl|rfl|rfl <;> simp [value] <;> linarith
    exact native_three_four_scalar_complete h ordinary gMax scalar
  by_cases thirdBand : v 3 3 + v 3 4 - v 3 2 ≤ v 3 5 + v 3 6 + v 3 8
  · let e : Equiv.Perm Good := Equiv.swap 5 7
    have fixed : ∀ t : Good, t.val < 5 → e t = t := by
      dsimp [e]
      decide
    let w : Valuation := fun i t => v i (e t)
    have scalar : ScalarIsEFX w 3 ({3,4,5} : Finset Good) ({2,6,7,8} : Finset Good) := by
      constructor
      · intro t ht
        simp only [Finset.mem_insert,Finset.mem_singleton] at ht
        rcases ht with rfl|rfl|rfl <;> simp [w,e,value,Equiv.swap_apply_def] <;> linarith
      · intro t ht
        simp only [Finset.mem_insert,Finset.mem_singleton] at ht
        rcases ht with rfl|rfl|rfl|rfl <;> simp [w,e,value,Equiv.swap_apply_def] <;> linarith
    exact unpermute_goods_complete_efx e
      (one_pad_padded_scalar_complete (h.permute e fixed) (one.permute e fixed)
        (native_ordinary_permute ordinary e fixed) (spare.permute e fixed)
        (aWide.permute e fixed) scalar)
  · let e : Equiv.Perm Good := Equiv.swap 5 8
    have fixed : ∀ t : Good, t.val < 5 → e t = t := by
      dsimp [e]
      decide
    let w : Valuation := fun i t => v i (e t)
    have scalar : ScalarIsEFX w 3 ({3,4,5} : Finset Good) ({2,6,7,8} : Finset Good) := by
      constructor
      · intro t ht
        simp only [Finset.mem_insert,Finset.mem_singleton] at ht
        rcases ht with rfl|rfl|rfl <;> simp [w,e,value,Equiv.swap_apply_def] <;> linarith
      · intro t ht
        simp only [Finset.mem_insert,Finset.mem_singleton] at ht
        rcases ht with rfl|rfl|rfl|rfl <;> simp [w,e,value,Equiv.swap_apply_def] <;> linarith
    exact unpermute_goods_complete_efx e
      (one_pad_padded_scalar_complete (h.permute e fixed) (one.permute e fixed)
        (native_ordinary_permute ordinary e fixed) (spare.permute e fixed)
        (aWide.permute e fixed) scalar)

theorem one_pad_upper_complete
    {v : Valuation} (h : NativeNumeric v) (one : NativeOnePad v)
    (rank : COutsideRank v)
    (upper : v 2 5 + v 2 6 - v 2 7 < v 2 1 - v 2 2) :
    HasCompleteEFX v := by
  classical
  have rank' := rank
  rcases rank with ⟨r56,r67,r78⟩
  have d5 := one 5 (by decide)
  have d6 := one 6 (by decide)
  have d7 := one 7 (by decide)
  have d8 := one 8 (by decide)
  have ordinary : ∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1 := by
    intro t ht
    have physical : ∀ a : Good, 5≤a.val → a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by decide
    rcases physical t ht with rfl|rfl|rfl|rfl <;> linarith
  by_cases aDebt : ∃ T : Finset Good, T⊆upperStock ∧ T.card=3 ∧ v 0 0<value v 0 T
  · obtain ⟨T,hs,hc,hp⟩ := aDebt
    exact upper_paid_triplet h one ordinary 0 1 (Or.inl rfl) (Or.inr rfl) (by decide) T hs hc hp
  by_cases bDebt : ∃ T : Finset Good, T⊆upperStock ∧ T.card=3 ∧ v 1 0<value v 1 T
  · obtain ⟨T,hs,hc,hp⟩ := bDebt
    exact upper_paid_triplet h one ordinary 1 0 (Or.inr rfl) (Or.inl rfl) (by decide) T hs hc hp
  have aWide : NativeZThreeCap v 0 := by
    intro T sub card
    by_contra! fee
    exact aDebt ⟨T,sub,card,fee⟩
  have spare : NativeCSpare v := native_CSpare_of_rank_upper rank' upper
  obtain ⟨e,fixed,d87,d76,d65⟩ := exists_native_outside_sort v 3
  let w : Valuation := fun i t => v i (e t)
  have wn : NativeNumeric w := h.permute e fixed
  have wo : NativeOnePad w := one.permute e fixed
  have wc : ∀ t : Good, 5 ≤ t.val → w 2 2 + w 2 t ≤ w 2 1 :=
    native_ordinary_permute ordinary e fixed
  have ws : NativeCSpare w := spare.permute e fixed
  have wa : NativeZThreeCap w 0 := aWide.permute e fixed
  by_cases high : w 3 5 + w 3 6 + w 3 7 ≤ w 3 3 + w 3 4 - w 3 2
  · have high' : v 3 (e 5)+v 3 (e 6)+v 3 (e 7)≤
        v 3 (e 3)+v 3 (e 4)-v 3 (e 2) := high
    have whigh : NativeDThreeBudget w := by
      intro T sub card
      rcases native_S3_cases T sub card with rfl | rfl | rfl | rfl
      all_goals simp [value,w] <;> linarith [high',d87,d76,d65]
    have vhigh : NativeDThreeBudget v := by
      have back := whigh.permute e.symm (native_fixed_symm e fixed)
      simpa only [w,Equiv.apply_symm_apply] using back
    exact one_pad_high_complete h one rank' upper vhigh
  · apply unpermute_goods_complete_efx e
    exact one_pad_upper_below_high_sorted wn wo wc ws wa d87 d76 d65
      (lt_of_not_ge high)

end Pro211HigherCap
