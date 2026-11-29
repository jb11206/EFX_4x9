import EFXFourThird.LowerCapYQuartetCMax

/-! Literal recut of the y-quartet and the fixed z+q: D spends its actual
refused mixed triple, and its old quartet omissum joins the old bank. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem complete_recut_last_two
    {A B C D S U V : Finset Good}
    (h0 : Complete (![A,B,C,D] : Agent → Finset Good))
    (stock0 : ScalarStock S C D) (stock1 : ScalarStock S U V) :
    Complete (![A,B,U,V] : Agent → Finset Good) := by
  let e : Equiv.Perm Agent :=
    (Equiv.swap (0 : Agent) 2).trans (Equiv.swap (1 : Agent) 3)
  have h1 : Complete (![C,D,A,B] : Agent → Finset Good) := by
    refine shifted_hall_strong_D_permute h0 e ?_
    intro j
    fin_cases j <;> rfl
  have h2 := complete_recut_first_two h1 stock0 stock1
  refine shifted_hall_strong_D_permute h2 e ?_
  intro j
  fin_cases j <;> rfl

set_option maxHeartbeats 2400000 in
theorem lower_cap_y_quartet_D_scalar_after_refusal
    {v : Valuation} {x y z q : Good} {P K : Finset Good}
    (ctx : OrientedThreeAnchors v x y z) (cut : LowerCapYQuartet v x y z q P K)
    (qL : q ∈ threeTails x y z) (qMax : ∀ g ∈ threeTails x y z, v 3 g ≤ v 3 q)
    (dCap : NativePurePairCap v 3 z (threeTails x y z))
    (pureD : ∀ H : Finset Good, H ⊆ (threeTails x y z).erase q →
      H.card = 3 → value v 3 H ≤ v 3 z + v 3 q)
    (debt : ∃ g ∈ insert y K, v 3 z + v 3 q < value v 3 ((insert y K).erase g)) :
    ∃ t ∈ K,
      let Y := insert y (K.erase t)
      let Z := insert t ({z,q} : Finset Good)
      Complete (![({x} : Finset Good),P,Y,Z] : Agent → Finset Good) ∧
      v 3 z + v 3 q < value v 3 Y ∧
      ScalarIsEFX v 3 Y Z ∧ v 3 z ≤ value v 3 Z := by
  let L := threeTails x y z
  have kL := cut.kPure.trans (Finset.erase_subset q L)
  obtain ⟨t,ht,debt⟩ := debt
  rcases Finset.mem_insert.mp ht with he | ht
  · subst t
    rw [Finset.erase_insert cut.k_ne_y] at debt
    exact (not_lt_of_ge (pureD K cut.kPure cut.kCard) debt).elim
  let Y := insert y (K.erase t)
  let old := ({z,q} : Finset Good)
  let Z := insert t old
  have tnY : t ≠ y := fun h => cut.k_ne_y (h ▸ ht)
  have ee : (insert y K).erase t = Y := Finset.erase_insert_of_ne tnY.symm
  have nq := (Finset.mem_erase.mp (cut.kPure ht)).1
  obtain ⟨_,_,qz⟩ := threeTails_avoids qL
  obtain ⟨_,_,tz⟩ := threeTails_avoids (kL ht)
  have oldc : old.card = 2 := by simp [old,Finset.card_insert_of_notMem,qz.symm]
  have tn : t ∉ old := by simp [old,tz,nq]
  have tv := qMax t (kL ht)
  have zt : v 3 t ≤ v 3 z := ctx.favorites 3 t
  have zv : v 3 q ≤ v 3 z := ctx.favorites 3 q
  have oldv : value v 3 old = v 3 z + v 3 q := value_physical_pair v 3 qz.symm
  have nZ : ∀ g ∈ Z, value v 3 (Z.erase g) ≤ v 3 z + v 3 q := by
    refine literal_insert_pair_heads 3 old t _ oldc tn (le_of_eq oldv) ?_
    intro g hg
    rcases Finset.mem_insert.mp hg with h | h
    · subst g; linarith
    · rw [Finset.mem_singleton.mp h]; linarith
  have noYE : y ∉ K.erase t := fun h => cut.k_ne_y (Finset.mem_of_mem_erase h)
  have yc : Y.card = 3 := by
    change (insert y (K.erase t)).card = 3
    rw [Finset.card_insert_of_notMem noYE,Finset.card_erase_of_mem ht,cut.kCard]
  have ySub : Y ⊆ insert y L :=
    Finset.insert_subset_insert _ ((Finset.erase_subset _ _).trans kL)
  have bg : v 3 z + v 3 q ≤ value v 3 Z := by
    rw [← oldv]
    exact value_subset_monotone ctx.nonnegative 3 (Finset.subset_insert _ _)
  have hScalar : ScalarIsEFX v 3 Y Z := by
    constructor
    · intro g hg
      apply le_trans _ bg
      exact lower_cap_D_guard_small_active_head ctx qL qMax dCap _
        ((Finset.erase_subset _ _).trans ySub) (by rw [Finset.card_erase_of_mem hg,yc])
    · intro g hg
      exact (nZ g hg).trans (by rw [ee] at debt; exact debt.le)
  have bank0 := complete_padded_native_cut ctx.xy ctx.xz ctx.yz qL cut.stock
  have oy : y ∉ old := by
    have qny := (threeTails_avoids qL).2.1
    simp [old,ctx.yz,qny.symm]
  have dif : Disjoint old (insert y K) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    rcases Finset.mem_insert.mp hb with eq | h
    · exact oy (eq ▸ ha)
    · rcases Finset.mem_insert.mp ha with eq | eq
      · subst a
        exact (threeTails_avoids (kL h)).2.2 rfl
      · have eq' := Finset.mem_singleton.mp eq
        subst a
        exact (Finset.mem_erase.mp (cut.kPure h)).1 rfl
  let S := old ∪ (insert y K)
  have s0 : ScalarStock S old (insert y K) := ⟨dif,rfl⟩
  have s1 := s0.transfer (Finset.mem_insert_of_mem ht)
  rw [ee] at s1
  have done : Complete (![({x} : Finset Good),P,Y,Z] : Agent → Finset Good) :=
    complete_recut_last_two bank0 s0.symm s1.symm
  refine ⟨t,ht,done,?_,hScalar,?_⟩
  · rwa [ee] at debt
  · exact (le_add_of_nonneg_right (ctx.nonnegative 3 q)).trans bg

end EFXFourThird
