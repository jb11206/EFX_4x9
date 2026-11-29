import EFXFourThird.WeakBQuartetMixedScalar

/-! The promoted native D pad leaves an actual pure quartet.
A can spend its maximum refusal, with both detached guards retained. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 3400000 in
theorem weak_B_promoted_pad_pure_quartet
    {v : Valuation} {x y z s k : Good} (ctx : OrientedThreeAnchors v x y z)
    (sL : s ∈ threeTails x y z) (kF : k ∈ (threeTails x y z).erase s)
    (U : Finset Good) (us : U ⊆ (threeTails x y z).erase s) (uc : U.card = 4)
    (st : ScalarStock (insert y ((threeTails x y z).erase s)) ({y,k} : Finset Good) U)
    (bp : ∀ T : Finset Good, T ⊆ (threeTails x y z).erase s →
      T.card = 3 → value v 1 T ≤ v 1 y)
    (dp : ∀ T : Finset Good, T ⊆ (threeTails x y z).erase s →
      T.card = 3 → value v 3 T ≤ v 3 z + v 3 s)
    (cPaid : v 2 y ≤ value v 2 U)
    (cp : ∀ T : Finset Good, T ⊆ U → T.card = 2 → value v 2 T ≤ v 2 y + v 2 k) :
    HasCompleteEFX v := by
  let Y : Finset Good := {y,k}
  have kL := Finset.mem_of_mem_erase kF
  have yk := (threeTails_avoids kL).2.1.symm
  have yc : Y.card = 2 := by simp [Y,Finset.card_insert_of_notMem,yk]
  have bf : v 1 y ≤ value v 1 Y :=
    atom_le_whole_of_member ctx.nonnegative 1 _ (Finset.mem_insert_self _ _)
  have dt (g : Good) (hg : g ∈ U) : value v 3 (U.erase g) ≤ v 3 z + v 3 s :=
    dp _ ((Finset.erase_subset _ _).trans us) (by rw [Finset.card_erase_of_mem hg,uc])
  by_cases aPay : ∀ g ∈ U, value v 0 (U.erase g) ≤ v 0 x
  · have aY := small_bundle_head_le_favorite v ctx.nonnegative 0 x (ctx.favorites 0) Y yc.le
    have dY := fun g hg =>
      (small_bundle_head_le_favorite v ctx.nonnegative 3 z (ctx.favorites 3) Y yc.le g hg).trans
        (le_add_of_nonneg_right (ctx.nonnegative 3 s))
    have bU := fun g hg => (bp (U.erase g) ((Finset.erase_subset _ _).trans us)
      (by rw [Finset.card_erase_of_mem hg,uc])).trans bf
    have cY := fun g hg => (small_bundle_head_le_favorite v ctx.nonnegative 2 y (ctx.favorites 2)
      Y yc.le g hg).trans cPaid
    exact shifted_hall_guarded_active_same_width ctx sL Y U st aY aPay dY dt bf cPaid bU cY
  push Not at aPay
  obtain ⟨g,hg,debt⟩ := aPay
  have bank := complete_padded_native_cut ctx.xy ctx.xz ctx.yz sL st
  apply shifted_hall_A_spend_from_stock (p := k) (q := s) ctx U uc
    (us.trans (Finset.erase_subset _ _)) kL sL bank dt hg debt
  intro g' hg'
  exact cp _ ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
    (by rw [Finset.card_erase_of_mem hg',Finset.card_erase_of_mem hg,uc])

end EFXFourThird
