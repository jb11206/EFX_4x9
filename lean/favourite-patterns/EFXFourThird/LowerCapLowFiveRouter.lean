import EFXFourThird.LowerCapHighBDAActual

/-! The exact early high-B five-block split. The only surviving input is
the original low-five price residue, with the initial greatest D coupon. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 3500000 in
theorem lower_cap_high_B_five_reduction
    {v : Valuation} {x y z q : Good} (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z)
    (qMax : ∀ g ∈ threeTails x y z, v 3 g ≤ v 3 q)
    (bLow : ∀ H : Finset Good, H ⊆ (threeTails x y z).erase q →
      H.card = 4 → value v 1 H < v 1 y)
    (pureD : ∀ H : Finset Good, H ⊆ (threeTails x y z).erase q →
      H.card = 3 → value v 3 H ≤ v 3 z + v 3 q) :
    HasCompleteEFX v ∨ LowerCapLowFive v x y z q := by
  let L := threeTails x y z
  let M := L.erase q
  by_cases cLow : ∀ H : Finset Good, H ⊆ M → H.card = 4 → value v 2 H < v 2 y
  swap
  · left
    push Not at cLow
    obtain ⟨T,ts,tc,paid⟩ := cLow
    exact lower_cap_high_B_C_quartet ctx qL bLow pureD T ts tc paid
  by_cases aPay : ∀ g ∈ M, value v 0 (M.erase g) ≤ v 0 x
  swap
  · left
    push Not at aPay
    obtain ⟨g,hg,fee⟩ := aPay
    exact lower_cap_high_B_A_four_head_spend ctx qL bLow cLow pureD hg fee
  by_cases dPay : ∀ g ∈ M, value v 3 (M.erase g) ≤ v 3 z + v 3 q
  · exact lower_cap_high_B_guarded_five ctx qL bLow cLow aPay dPay
  left
  push Not at dPay
  obtain ⟨t,ht,debt⟩ := dPay
  obtain ⟨bank,ds⟩ := lower_cap_high_B_D_five_scalar ctx qL qMax pureD ht debt
  let U := M.erase t
  let P := ({z,q} : Finset Good)
  let Z := insert t P
  by_cases cAccept : ∀ g ∈ Z, value v 2 (Z.erase g) ≤ v 2 y
  swap
  · push Not at cAccept
    obtain ⟨r,hr,cd⟩ := cAccept
    exact lower_cap_high_B_D_five_C_spend ctx qL ht bLow cLow (aPay t ht) debt hr cd bank
  by_cases aQ : v 0 x < v 0 z + v 0 q
  · exact lower_cap_high_B_D_five_A_spend ctx qL ht bLow cLow (aPay t ht) debt
      (Or.inl ⟨rfl,rfl⟩) aQ bank
  by_cases aT : v 0 x < v 0 z + v 0 t
  · exact lower_cap_high_B_D_five_A_spend ctx qL ht bLow cLow (aPay t ht) debt
      (Or.inr ⟨rfl,rfl⟩) aT bank
  have uc : U.card = 4 := by
    change ((threeTails x y z).erase q |>.erase t).card = 4
    rw [Finset.card_erase_of_mem ht,Finset.card_erase_of_mem qL,
      threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  have uh := (cLow U (Finset.erase_subset _ _) uc).le
  have tl := Finset.mem_of_mem_erase ht
  have zn := (threeTails_avoids qL).2.2.symm
  have tq := (Finset.mem_erase.mp ht).1
  have pc : P.card = 2 := by simp [P,Finset.card_insert_of_notMem,zn]
  have tnp : t ∉ P := by simp [P,(threeTails_avoids tl).2.2,tq]
  have ap : value v 0 P ≤ v 0 x := by
    rw [show P = ({z,q} : Finset Good) from rfl,value_physical_pair v 0 zn]
    exact le_of_not_gt aQ
  have az : ∀ g ∈ Z, value v 0 (Z.erase g) ≤ v 0 x := by
    refine literal_insert_pair_heads 0 P t _ pc tnp ap ?_
    intro p hp
    rcases Finset.mem_insert.mp hp with he | he
    · subst p; linarith [le_of_not_gt aT]
    · rw [Finset.mem_singleton.mp he]
      have sub : ({t,q} : Finset Good) ⊆ L :=
        Finset.insert_subset tl (Finset.singleton_subset_iff.mpr qL)
      have cc : ({t,q} : Finset Good).card = 2 := by simp [Finset.card_insert_of_notMem,tq]
      have hb := three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz
        ctx.no_seed 0 (Or.inl rfl) _ sub cc
      rw [value_physical_pair v 0 tq] at hb
      exact hb.le
  exact lower_cap_high_B_two_bare_D_cut ctx U Z bank ds
    (fun g hg => (value_erase_le v ctx.nonnegative 0 U g hg).trans (aPay t ht))
    az (fun g hg => (value_erase_le v ctx.nonnegative 2 U g hg).trans uh) cAccept

theorem lower_cap_complete_or_low_five
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    (dCap : NativePurePairCap v 3 z (threeTails x y z)) :
    HasCompleteEFX v ∨
      ∃ q ∈ threeTails x y z,
        (∀ t ∈ threeTails x y z, v 3 t ≤ v 3 q) ∧
        LowerCapLowFive v x y z q := by
  obtain ⟨q,qL,qMax,pureD⟩ := lower_cap_greatest_pad_pays_pure_three ctx dCap
  by_cases b : ∃ T : Finset Good, T ⊆ (threeTails x y z).erase q ∧ T.card = 4 ∧ v 1 y ≤ value v 1 T
  · exact Or.inl (lower_cap_low_B_complete ctx qL qMax dCap pureD b)
  have bLow (T : Finset Good) (ts : T ⊆ (threeTails x y z).erase q) (tc : T.card = 4) :
      value v 1 T < v 1 y := by
    by_contra! hc
    exact b ⟨T,ts,tc,hc⟩
  rcases lower_cap_high_B_five_reduction ctx qL qMax bLow pureD with hd | hd
  · exact Or.inl hd
  · exact Or.inr ⟨q,qL,qMax,hd⟩

end EFXFourThird
