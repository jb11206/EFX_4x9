import EFXFourThird.LowerCapLowBComplete

/-! The original high-B lower-cap five-block entrance. A C-funded
physical quartet runs the completed Hall transfer; otherwise A's
actual refused pure four-head is spent, with B, C, and D guards. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem lower_cap_high_B_C_quartet
    {v : Valuation} {x y z q : Good} (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z)
    (bLow : ∀ T : Finset Good, T ⊆ (threeTails x y z).erase q →
      T.card = 4 → value v 1 T < v 1 y)
    (pureD : ∀ H : Finset Good, H ⊆ (threeTails x y z).erase q →
      H.card = 3 → value v 3 H ≤ v 3 z + v 3 q)
    (T : Finset Good) (tSub : T ⊆ (threeTails x y z).erase q)
    (tc : T.card = 4) (paid : v 2 y ≤ value v 2 T) :
    HasCompleteEFX v := by
  obtain ⟨p,hp,eq⟩ := shifted_hall_pure_quartet_omission ctx qL T tSub tc
  refine shifted_hall_complete ctx (p := p) (q := q) ⟨qL,hp,?_,?_,?_⟩
  · rw [eq]
    exact paid
  · intro g hg
    rw [eq] at hg ⊢
    exact (value_erase_le v ctx.nonnegative 1 T g hg).trans
      ((bLow T tSub tc).le.trans (le_add_of_nonneg_right (ctx.nonnegative 1 p)))
  · intro g hg
    rw [eq] at hg ⊢
    exact pureD _ ((Finset.erase_subset _ _).trans tSub)
      (by rw [Finset.card_erase_of_mem hg,tc])

set_option maxHeartbeats 2600000 in
theorem lower_cap_high_B_A_four_head_spend
    {v : Valuation} {x y z q g : Good} (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z)
    (bLow : ∀ T : Finset Good, T ⊆ (threeTails x y z).erase q →
      T.card = 4 → value v 1 T < v 1 y)
    (cLow : ∀ T : Finset Good, T ⊆ (threeTails x y z).erase q →
      T.card = 4 → value v 2 T < v 2 y)
    (pureD : ∀ H : Finset Good, H ⊆ (threeTails x y z).erase q →
      H.card = 3 → value v 3 H ≤ v 3 z + v 3 q)
    (hg : g ∈ (threeTails x y z).erase q)
    (aDebt : v 0 x < value v 0 (((threeTails x y z).erase q).erase g)) :
    HasCompleteEFX v := by
  let L := threeTails x y z
  let M := L.erase q
  let U := M.erase g
  let B : Finset Good := {x,g}
  let D : Finset Good := {z,q}
  have gc := Finset.mem_of_mem_erase hg
  have nx := (threeTails_avoids gc).1.symm
  have nz := (threeTails_avoids qL).2.2.symm
  have xM : x ∉ M := fun h => (threeTails_avoids (Finset.mem_of_mem_erase h)).1 rfl
  have yM : y ∉ M := fun h => (threeTails_avoids (Finset.mem_of_mem_erase h)).2.1 rfl
  have stock0 : ScalarStock (insert y M) M ({y} : Finset Good) :=
    ⟨Finset.disjoint_singleton_right.mpr yM,by simp [Finset.union_comm]⟩
  have old := complete_padded_native_cut ctx.xy ctx.xz ctx.yz qL stock0
  have sx : ScalarStock (insert x M) ({x} : Finset Good) M :=
    ⟨Finset.disjoint_singleton_left.mpr xM,by simp⟩
  have sn : ScalarStock (insert x M) B U := by
    simpa [B,U,Finset.pair_comm g x] using sx.transfer hg
  have mid := complete_recut_first_two old sx sn
  let X : Agent → Finset Good := ![U,B,{y},D]
  have bank : Complete X := by
    refine shifted_hall_strong_D_permute mid (Equiv.swap (0 : Agent) 1) ?_
    intro i
    fin_cases i <;> rfl
  have bCard : B.card = 2 := by simp [B,Finset.card_insert_of_notMem,nx]
  have dCard : D.card = 2 := by simp [D,Finset.card_insert_of_notMem,nz]
  have bV : value v 1 B = v 1 x + v 1 g := value_physical_pair v 1 nx
  have dV : value v 3 D = v 3 z + v 3 q := value_physical_pair v 3 nz
  have bF : v 1 x ≤ value v 1 B := by rw [bV]; exact le_add_of_nonneg_right (ctx.nonnegative 1 g)
  have uc : U.card = 4 := by
    change ((threeTails x y z).erase q |>.erase g).card = 4
    rw [Finset.card_erase_of_mem hg,Finset.card_erase_of_mem qL,
      threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  have uM : U ⊆ M := Finset.erase_subset _ _
  have capB := (bLow U uM uc).le.trans ((show v 1 y ≤ v 1 x from ctx.favorites 1 y).trans bF)
  have capC := (cLow U uM uc).le
  refine finish_native_one_wide ctx.nonnegative ctx.favorites X bank 0 ?_ ?_ ?_
  · intro i ni
    fin_cases i
    · exact (ni rfl).elim
    · exact bCard.le
    · simp [X]
    · exact dCard.le
  · intro i
    fin_cases i
    · exact aDebt.le
    · exact bF
    · simp [X,value]
    · change v 3 z ≤ value v 3 D
      rw [dV]
      exact le_add_of_nonneg_right (ctx.nonnegative 3 q)
  · intro i ni t ht
    change t ∈ U at ht
    fin_cases i
    · exact (ni rfl).elim
    · exact (value_erase_le v ctx.nonnegative 1 U t ht).trans capB
    · simpa [X,value] using (value_erase_le v ctx.nonnegative 2 U t ht).trans capC
    · change value v 3 (U.erase t) ≤ value v 3 D
      rw [dV]
      exact pureD _ ((Finset.erase_subset _ _).trans uM) (by rw [Finset.card_erase_of_mem ht,uc])

end EFXFourThird
