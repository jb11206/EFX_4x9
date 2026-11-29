import EFXFourThird.ShiftedHallStrongDChoice
import EFXFourThird.PaddedNativeAWideSpend

/-! Complete the final strong-gap D refusal when the expensive
deletion leaves the physical mixed y+(J−t). -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem shifted_hall_strong_C_atom_price
    {v : Valuation} {x y z p q r s : Good} (ctx : OrientedThreeAnchors v x y z)
    (gap : ShiftedHallStrongCGap v x y z p q r s)
    {t : Good} (ht : t ∈ shiftedHallJ q r s) :
    v 2 t < value v 2 (shiftedHallPair x y z p q r s) - v 2 y := by
  simp only [shiftedHallJ,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with he | he | he
  · rw [he]; linarith [gap.qr_low,ctx.nonnegative 2 r]
  · rw [he]; linarith [gap.qr_low,ctx.nonnegative 2 q]
  · rw [he]; linarith [gap.s_low,le_max_left (v 2 q) (v 2 r),ctx.nonnegative 2 q]

set_option maxHeartbeats 3000000 in
theorem shifted_hall_strong_D_mixed_complete
    {v : Valuation} {x y z p q r s t : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (pGreat : ∀ t ∈ shiftedHallJ q r s, v 3 t ≤ v 3 p)
    (gap : ShiftedHallStrongCGap v x y z p q r s)
    (guards : ∀ i : Agent, i = 0 ∨ i = 1 → ∀ t ∈ insert y (shiftedHallJ q r s),
      value v i ((insert y (shiftedHallJ q r s)).erase t) ≤ v i x)
    (ht : t ∈ shiftedHallJ q r s)
    (fee : v 3 z + v 3 p < value v 3 (insert y ((shiftedHallJ q r s).erase t))) :
    HasCompleteEFX v := by
  let L := threeTails x y z
  let P := shiftedHallPair x y z p q r s
  let J := shiftedHallJ q r s
  let W := insert y J
  let A : Finset Good := {x}
  let K := J.erase t
  let U := insert y K
  let Z := insert t ({z,p} : Finset Good)
  let H : Finset Good := {p,t}
  let C3 : Finset Good := {z,p}
  obtain ⟨st,jc,jsub⟩ := shifted_hall_greatest_p_stock ctx h bad
  obtain ⟨pc,pl,_,_,_⟩ := shifted_hall_paid_P_guard ctx h bad
  have jL : J ⊆ L := jsub.trans (Finset.erase_subset _ _)
  have tL := jL ht
  have pL := Finset.mem_of_mem_erase h.p_mem
  have ⟨tx,ty,tz⟩ := threeTails_avoids tL
  have ⟨px,py,pz⟩ := threeTails_avoids pL
  have tp : t ≠ p := (Finset.mem_erase.mp (jsub ht)).1
  have kCard : K.card = 2 := by
    change ((shiftedHallJ q r s).erase t).card = 2
    rw [Finset.card_erase_of_mem ht,jc]
  have yK : y ∉ K := fun hh => (threeTails_avoids (jL (Finset.mem_of_mem_erase hh))).2.1 rfl
  have hCard : H.card = 2 := by simp [H,Finset.card_insert_of_notMem,tp.symm]
  have zH : z ∉ H := by simp [H,pz.symm,tz.symm]
  have zEq : Z = insert z H := by
    ext g
    simp only [Z,H,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro (e | e | e)
      · exact Or.inr (Or.inr e)
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    · rintro (e | e | e)
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
      · exact Or.inl e
  have tW : t ∈ W := Finset.mem_insert_of_mem ht
  have uCrop : W.erase t = U := by
    change (insert y J).erase t = insert y (J.erase t)
    rw [Finset.erase_insert_of_ne ty.symm]
  have pp := (value_physical_pair v 3 pz.symm : value v 3 C3 = v 3 z + v 3 p)
  have dZ : v 3 z + v 3 p ≤ value v 3 Z := by
    rw [← pp]; exact value_subset_monotone ctx.nonnegative 3 (Finset.subset_insert _ _)
  have dUF : v 3 z ≤ value v 3 U := by linarith [ctx.nonnegative 3 p]
  have dZF : v 3 z ≤ value v 3 Z := by linarith [ctx.nonnegative 3 p]
  have uGuards (i : Agent) (hi : i = 0 ∨ i = 1) : value v i U ≤ v i x := by
    have hh := guards i hi t tW
    change value v i (W.erase t) ≤ _ at hh
    rwa [uCrop] at hh
  have cU : value v 2 U ≤ value v 2 P := by
    have hh := shifted_hall_own_p_strong_C_wide_budget ctx h bad gap t tW
    change value v 2 (W.erase t) ≤ _ at hh
    rwa [uCrop] at hh
  have dFav : Favorite v 3 z := ctx.favorites 3
  have cFav : Favorite v 2 y := ctx.favorites 2
  have dK : value v 3 K ≤ v 3 z + v 3 p := by
    obtain ⟨a,b,ab,ee⟩ := Finset.card_eq_two.mp kCard
    have aa : a ∈ K := by rw [ee]; simp
    rw [ee,value_physical_pair v 3 ab]
    linarith [dFav b,pGreat a (Finset.mem_of_mem_erase aa)]
  have dPaysU : ∀ g ∈ U, value v 3 (U.erase g) ≤ value v 3 Z := by
    refine literal_insert_pair_heads 3 K y _ kCard yK (dK.trans dZ) ?_
    intro g hg
    linarith [dFav y,pGreat g (Finset.mem_of_mem_erase hg)]
  have dPaysZ : ∀ g ∈ Z, value v 3 (Z.erase g) ≤ value v 3 U := by
    rw [zEq]
    have pure : value v 3 H ≤ value v 3 U := by
      rw [value_physical_pair v 3 tp.symm]
      linarith [dFav t]
    refine literal_insert_pair_heads 3 H z _ hCard zH pure ?_
    intro g hg
    rcases Finset.mem_insert.mp hg with e | e
    · rw [e]; exact fee.le
    · rw [Finset.mem_singleton.mp e]; linarith [pGreat t ht]
  have cFloor : v 2 y ≤ value v 2 P := by
    have pPaid : v 2 y + v 2 p < value v 2 P := bad.c_expensive
    linarith [ctx.nonnegative 2 p]
  have cPaysZ : ∀ g ∈ Z, value v 2 (Z.erase g) ≤ value v 2 P := by
    rw [zEq]
    have pStrong : v 2 y + v 2 p < value v 2 P := bad.c_expensive
    have tStrong : v 2 t < value v 2 P - v 2 y :=
      shifted_hall_strong_C_atom_price ctx gap ht
    have cpure : value v 2 H ≤ value v 2 P := by
      rw [value_physical_pair v 2 tp.symm]
      linarith [cFav p]
    refine literal_insert_pair_heads 2 H z _ hCard zH cpure ?_
    intro g hg
    rcases Finset.mem_insert.mp hg with e | e
    · rw [e]; linarith [cFav z]
    · rw [Finset.mem_singleton.mp e]; linarith [cFav z]
  have mounted := padded_native_mount_inventory ctx.xy ctx.xz ctx.yz pL st.symm tW
  have stock : Complete (![A,U,P,Z] : Agent → Finset Good) := by
    change Complete (![A,W.erase t,P,Z] : Agent → Finset Good) at mounted
    rwa [uCrop] at mounted
  have aPure : value v 0 H ≤ v 0 x :=
    (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz ctx.no_seed
      0 (Or.inl rfl) H (Finset.insert_subset_iff.mpr ⟨pL,Finset.singleton_subset_iff.mpr tL⟩) hCard).le
  by_cases capA : ∀ g ∈ H, v 0 z + v 0 g ≤ v 0 x
  · have finalStock : Complete (![A,P,U,Z] : Agent → Finset Good) := by
      refine shifted_hall_strong_D_permute stock (Equiv.swap (1 : Agent) 2) ?_
      intro j
      fin_cases j <;> rfl
    refine shifted_hall_strong_D_fixed_choice ctx U P Z finalStock pc.le cFloor
      (fun g hg => ctx.pure_ceiling g (pl hg))
      (fun g hg => (value_erase_le v ctx.nonnegative 0 U g hg).trans (uGuards 0 (Or.inl rfl)))
      ?_ (fun g hg => (value_erase_le v ctx.nonnegative 2 U g hg).trans cU)
      cPaysZ dPaysU dPaysZ dUF dZF (Or.inl ?_)
    · rw [zEq]; exact literal_insert_pair_heads 0 H z _ hCard zH aPure capA
    · exact atom_le_whole_of_member ctx.nonnegative 1 U (Finset.mem_insert_self _ _)
  push Not at capA
  obtain ⟨u,hu,invoice⟩ := capA
  have spend (u w : Good)
      (anchor : ({u,w} : Finset Good) = H)
      (uw : u ≠ w)
      (uL : u ∈ L) (wL : w ∈ L)
      (budget : v 0 x < v 0 z + v 0 u) : HasCompleteEFX v := by
    let M : Finset Good := {z,u}
    let N : Finset Good := {x,w}
    have zu := (threeTails_avoids uL).2.2.symm
    have zw := (threeTails_avoids wL).2.2.symm
    have xu := (threeTails_avoids uL).1.symm
    have xw := (threeTails_avoids wL).1.symm
    have sh : Complete (![A,Z,P,U] : Agent → Finset Good) := by
      refine shifted_hall_strong_D_permute stock (Equiv.swap (1 : Agent) 3) ?_
      intro j
      fin_cases j <;> rfl
    have hOld : ScalarStock (insert x Z) A Z := by
      refine ⟨Finset.disjoint_singleton_left.mpr ?_,by simp [A]⟩
      rw [zEq,← anchor]
      simp [ctx.xz,xu,xw]
    have hNew : ScalarStock (insert x Z) M N := by
      constructor
      · simp [M,N,ctx.xz,ctx.xz.symm,zw,zw.symm,xu,xu.symm,uw,uw.symm]
      · rw [zEq,← anchor]
        ext g
        simp only [M,N,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
        tauto
    have result := complete_recut_first_two sh hOld hNew
    have af : v 0 x ≤ value v 0 M := by rw [value_physical_pair v 0 zu]; exact budget.le
    have bf : v 1 x ≤ value v 1 N := atom_le_whole_of_member ctx.nonnegative 1 N (by simp [N])
    exact shifted_hall_strong_D_finish_one_wide ctx M N P U result
      (by simp [M,Finset.card_insert_of_notMem,zu]) (by simp [N,Finset.card_insert_of_notMem,xw])
      pc.le af bf cFloor dUF
      (fun g hg => (value_erase_le v ctx.nonnegative 0 U g hg).trans ((uGuards 0 (Or.inl rfl)).trans af))
      (fun g hg => (value_erase_le v ctx.nonnegative 1 U g hg).trans ((uGuards 1 (Or.inr rfl)).trans bf))
      (fun g hg => (value_erase_le v ctx.nonnegative 2 U g hg).trans cU)
  rcases Finset.mem_insert.mp hu with e | e
  · subst u
    exact spend p t rfl tp.symm pL tL invoice
  · have e' := Finset.mem_singleton.mp e
    subst u
    exact spend t p (Finset.pair_comm t p) tp tL pL invoice

end EFXFourThird
