import EFXFourThird.LowerCapHighBGuardedFive

/-! Old D's actual four-head debt in the high-B lower-cap five-block,
retaining its two literal scalar inequalities after the physical cut. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 2400000 in
theorem lower_cap_high_B_D_five_scalar
    {v : Valuation} {x y z q t : Good} (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z)
    (qMax : ∀ h ∈ threeTails x y z, v 3 h ≤ v 3 q)
    (pureD : ∀ H : Finset Good, H ⊆ (threeTails x y z).erase q →
      H.card = 3 → value v 3 H ≤ v 3 z + v 3 q)
    (ht : t ∈ (threeTails x y z).erase q)
    (debt : v 3 z + v 3 q < value v 3 (((threeTails x y z).erase q).erase t)) :
    let U := ((threeTails x y z).erase q).erase t
    let Z := insert t ({z,q} : Finset Good)
    Complete (![({x} : Finset Good),{y},U,Z] : Agent → Finset Good) ∧
      ScalarIsEFX v 3 U Z := by
  let L := threeTails x y z
  let M := L.erase q
  let U := M.erase t
  let P : Finset Good := {z,q}
  let Z := insert t P
  have tl := Finset.mem_of_mem_erase ht
  have ntq := (Finset.mem_erase.mp ht).1
  have nto := (threeTails_avoids tl).2.2
  have nqz := (threeTails_avoids qL).2.2.symm
  have pC : P.card = 2 := by simp [P,Finset.card_insert_of_notMem,nqz]
  have tNot : t ∉ P := by simp [P,nto,ntq]
  have uC : U.card = 4 := by
    change ((threeTails x y z).erase q |>.erase t).card = 4
    rw [Finset.card_erase_of_mem ht,Finset.card_erase_of_mem qL,
      threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  have Pval : value v 3 P = v 3 z + v 3 q := value_physical_pair v 3 nqz
  have PZ : value v 3 P ≤ value v 3 Z :=
    value_subset_monotone ctx.nonnegative 3 (Finset.subset_insert _ _)
  have yM : y ∉ M := fun h => (threeTails_avoids (Finset.mem_of_mem_erase h)).2.1 rfl
  have s0 : ScalarStock (insert y M) M ({y} : Finset Good) :=
    ⟨Finset.disjoint_singleton_right.mpr yM,by simp [Finset.union_comm]⟩
  have old := complete_padded_native_cut ctx.xy ctx.xz ctx.yz qL s0
  have before : Complete (![({x} : Finset Good),{y},M,P] : Agent → Finset Good) := by
    refine shifted_hall_strong_D_permute old (Equiv.swap (1 : Agent) 2) ?_
    intro i; fin_cases i <;> rfl
  have pDis : Disjoint P M := by
    apply Finset.disjoint_left.mpr
    intro g gp gm
    rcases Finset.mem_insert.mp gp with he | he
    · subst g; exact (threeTails_avoids (Finset.mem_of_mem_erase gm)).2.2 rfl
    · have heq := Finset.mem_singleton.mp he
      subst g
      exact (Finset.mem_erase.mp gm).1 rfl
  have s1 : ScalarStock (P ∪ M) P M := ⟨pDis,rfl⟩
  have new := complete_recut_last_two before s1.symm (s1.transfer ht).symm
  refine ⟨new,?_,?_⟩
  · intro g hg
    have hh := pureD (U.erase g) ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
      (by rw [Finset.card_erase_of_mem hg,uC])
    exact hh.trans (le_trans (le_of_eq Pval.symm) PZ)
  · refine literal_insert_pair_heads 3 P t (value v 3 U) pC tNot (Pval.le.trans debt.le) ?_
    intro g hg
    rcases Finset.mem_insert.mp hg with he | he
    · subst g
      exact (show v 3 t + v 3 z ≤ v 3 z + v 3 q by linarith [qMax t tl]).trans debt.le
    · rw [Finset.mem_singleton.mp he]
      exact (add_le_add (show v 3 t ≤ v 3 z from ctx.favorites 3 t) le_rfl).trans debt.le

end EFXFourThird
