import Pro211HigherCap.NativeThreeFour
import Pro211HigherCap.NativeTwoFive
import Pro211HigherCap.NativeWeakReverse

/-!
Complete weak-D / C-one-atom higher-cap branch. The native top pair and
all D rank choices use the original physical tie order before the goods
bijection is formed. The three rank bands cover their equality boundaries.
The remaining strict rank gap uses the proved reverse native cut.

Unchecked source for Lean 4.36.0 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
-/

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation
set_option maxHeartbeats 0

theorem native_rank_max {v : Valuation}
    (r87 : v 3 8 ≤ v 3 7)
    (r76 : v 3 7 ≤ v 3 6)
    (r65 : v 3 6 ≤ v 3 5) :
    ∀ t : Good, 5 ≤ t.val → v 3 t ≤ v 3 5 := by
  intro t ht

  have names : ∀ a : Good, 5≤a.val → a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by decide
  rcases names t ht with rfl|rfl|rfl|rfl
  · exact le_rfl
  · exact r65
  · exact r76.trans r65
  · exact (r87.trans r76).trans r65

/-- D's complete all-margin weak rank router, including both literal
types of C omission in 3/4 and 2/5, and the strict reverse-cut gap. -/
theorem native_weak_rank_complete
    {v : Valuation} (h : NativeNumeric v)
    (cOrd : ∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1)
    (r87 : v 3 8 ≤ v 3 7)
    (r76 : v 3 7 ≤ v 3 6)
    (r65 : v 3 6 ≤ v 3 5)
    (weak : v 3 3 + v 3 4 - v 3 2 < v 3 5) :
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
  have gMax := native_rank_max r87 r76 r65
  by_cases low : v 3 5 - (v 3 3 + v 3 4 - v 3 2) ≤ v 3 7 + v 3 8
  · have scalar : ScalarIsEFX v 3
        ({2,5,6} : Finset Good) ({3,4,7,8} : Finset Good) := by
      constructor
      · intro t ht
        simp only [Finset.mem_insert,Finset.mem_singleton] at ht
        rcases ht with rfl|rfl|rfl <;> simp [value] <;> linarith
      · intro t ht
        simp only [Finset.mem_insert,Finset.mem_singleton] at ht
        rcases ht with rfl|rfl|rfl|rfl <;> simp [value] <;> linarith
    exact native_three_four_scalar_complete h cOrd gMax scalar
  by_cases high : v 3 6 + v 3 7 ≤ v 3 5 - (v 3 3 + v 3 4 - v 3 2)
  · have dGuard : ∀ t ∈ ({3,4,6,7,8} : Finset Good),
        value v 3 (({3,4,6,7,8} : Finset Good).erase t) ≤ v 3 2 + v 3 5 := by
      intro t ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl|rfl|rfl|rfl|rfl <;> simp [value] <;> linarith
    exact native_two_five_scalar_complete h cOrd gMax dGuard
  by_cases middle : v 3 6 - v 3 7 ≤ v 3 5 - (v 3 3 + v 3 4 - v 3 2)
  · by_cases first : v 3 5 - (v 3 3 + v 3 4 - v 3 2) ≤ v 3 6 + v 3 8
    · let e : Equiv.Perm Good := Equiv.swap 6 7
      have fixed : ∀ t : Good, t.val < 5 → e t = t := by
        dsimp [e]
        decide
      have hw := h.permute e fixed
      have ordinary := native_ordinary_permute cOrd e fixed
      have maximum : ∀ t : Good, 5 ≤ t.val → v 3 (e t) ≤ v 3 (e 5) := by
        intro t ht
        have e5 : e 5=5 := by dsimp [e]; decide
        have h' := gMax (e t) (native_index_ge e fixed (by decide) t ht)
        simpa only [e5] using h'
      have scalar : ScalarIsEFX (fun i t => v i (e t)) 3
          ({2,5,6} : Finset Good) ({3,4,7,8} : Finset Good) := by
        constructor
        · intro t ht
          simp only [Finset.mem_insert,Finset.mem_singleton] at ht
          rcases ht with rfl|rfl|rfl <;>
            simp [value,e,Equiv.swap_apply_def] <;> linarith
        · intro t ht
          simp only [Finset.mem_insert,Finset.mem_singleton] at ht
          rcases ht with rfl|rfl|rfl|rfl <;>
            simp [value,e,Equiv.swap_apply_def] <;> linarith
      exact unpermute_goods_complete_efx e
        (native_three_four_scalar_complete hw ordinary maximum scalar)
    · let e : Equiv.Perm Good := Equiv.swap 6 8
      have fixed : ∀ t : Good, t.val < 5 → e t = t := by
        dsimp [e]
        decide
      have hw := h.permute e fixed
      have ordinary := native_ordinary_permute cOrd e fixed
      have maximum : ∀ t : Good, 5 ≤ t.val → v 3 (e t) ≤ v 3 (e 5) := by
        intro t ht
        have e5 : e 5=5 := by dsimp [e]; decide
        have h' := gMax (e t) (native_index_ge e fixed (by decide) t ht)
        simpa only [e5] using h'
      have scalar : ScalarIsEFX (fun i t => v i (e t)) 3
          ({2,5,6} : Finset Good) ({3,4,7,8} : Finset Good) := by
        constructor
        · intro t ht
          simp only [Finset.mem_insert,Finset.mem_singleton] at ht
          rcases ht with rfl|rfl|rfl <;>
            simp [value,e,Equiv.swap_apply_def] <;> linarith
        · intro t ht
          simp only [Finset.mem_insert,Finset.mem_singleton] at ht
          rcases ht with rfl|rfl|rfl|rfl <;>
            simp [value,e,Equiv.swap_apply_def] <;> linarith
      exact unpermute_goods_complete_efx e
        (native_three_four_scalar_complete hw ordinary maximum scalar)
  · exact native_weak_reverse_complete h cOrd r87 r76 r65 weak
      (lt_of_not_ge low) (lt_of_not_ge middle)

/-- Exact physical higher-cap weak-one-atom endpoint. C buys every pure
pair and every outside native mixed pair; D need only have one outside
atom strictly above the native deficit. No replacement margin, B raw-P
purchase, or positive-value deletion assumption is imposed. -/
theorem higher_cap_weak_one_atom_complete
    {v : Valuation} {x y z p q : Good}
    (h : HigherCapNative v x y z p q)
    (_noHall : NoShiftedHall v x y z)
    (weak : ∃ s ∈ higherOutside x y z p q, higherDelta v z p q < v 3 s)
    (ordinary : ∀ s ∈ higherOutside x y z p q, v 2 s ≤ higherGamma v y z) :
    HasCompleteEFX v := by
  classical
  obtain ⟨e,e0,e1,e2,e3,e4,outside,prices,r87,r76,r65⟩ :=
    exists_native_numeric h 3
  let w : Valuation := fun i t => v i (e t)
  have cOrd : ∀ t : Good, 5 ≤ t.val → w 2 2 + w 2 t ≤ w 2 1 := by
    intro t ht
    have raw := ordinary (e t) ((outside t).mpr ht)
    change v 2 (e 2) + v 2 (e t) ≤ v 2 (e 1)
    rw [e2,e1]
    unfold higherGamma at raw
    linarith
  have margin : w 3 3 + w 3 4 - w 3 2 = higherDelta v z p q := by
    dsimp [w,higherDelta]
    rw [e3,e4,e2,value_physical_pair v 3 h.topD.distinct]
  obtain ⟨s,hs,paid⟩ := weak
  have ts : 5 ≤ (e.symm s).val :=
    (outside (e.symm s)).mp (by simpa using hs)
  have maximum : v 3 s ≤ w 3 5 := by
    simpa [w] using
      (native_rank_max (v := w) r87 r76 r65 (e.symm s) ts)
  have weak' : w 3 3 + w 3 4 - w 3 2 < w 3 5 := by
    rw [margin]
    exact paid.trans_le maximum
  exact unpermute_goods_complete_efx e
    (native_weak_rank_complete prices cOrd r87 r76 r65 weak')

end Pro211HigherCap

