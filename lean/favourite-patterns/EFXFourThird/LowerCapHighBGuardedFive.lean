import EFXFourThird.LowerCapHighBEntrance

/-! The original high-B lower-cap five-block trial after both fixed
bare-head guards pass, and its exact unpaid-custody residual. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem finish_two_bare_one_pair_one_wide
    {v : Valuation} (hn : Nonnegative v)
    (X : Agent → Finset Good) (full : Complete X) (w p : Agent)
    (pc : (X p).card ≤ 2)
    (bare : ∀ j, j ≠ w → j ≠ p → (X j).card ≤ 1)
    (wide : ∀ i, i ≠ w → ∀ g ∈ X w, value v i ((X w).erase g) ≤ value v i (X i))
    (pair : ∀ i, i ≠ p → ∀ t ∈ X p, v i t ≤ value v i (X i)) :
    HasCompleteEFX v := by
  refine ⟨X,full,?_⟩
  intro i j g hg
  by_cases same : i = j
  · subst j
    exact value_erase_le v hn i _ g hg
  by_cases jw : j = w
  · subst j
    exact wide i same g hg
  by_cases jp : j = p
  · subst j
    exact literal_small_packet_head_from_atom_caps hn i _ _ pc
      (value_nonnegative v hn i _) (pair i same) g hg
  have hZero : ((X j).erase g).card = 0 := by
    have hb := bare j jw jp
    rw [Finset.card_erase_of_mem hg]
    omega
  rw [Finset.card_eq_zero.mp hZero]
  simpa [value] using value_nonnegative v hn i (X i)

def LowerCapLowFive (v : Valuation) (x y z q : Good) : Prop :=
  let M := (threeTails x y z).erase q
  (∀ g ∈ M, value v 0 (M.erase g) ≤ v 0 x) ∧
  (∀ g ∈ M, value v 3 (M.erase g) ≤ v 3 z + v 3 q) ∧
  value v 0 M < max (v 0 z) (v 0 q) ∧
  value v 1 M < max (v 1 z) (v 1 q) ∧
  value v 2 M < max (v 2 z) (v 2 q) ∧
  value v 3 M < v 3 z

set_option maxHeartbeats 3900000 in
theorem lower_cap_high_B_guarded_five
    {v : Valuation} {x y z q : Good} (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z)
    (bLow : ∀ T : Finset Good, T ⊆ (threeTails x y z).erase q →
      T.card = 4 → value v 1 T < v 1 y)
    (cLow : ∀ T : Finset Good, T ⊆ (threeTails x y z).erase q →
      T.card = 4 → value v 2 T < v 2 y)
    (aPay : ∀ g ∈ (threeTails x y z).erase q,
      value v 0 (((threeTails x y z).erase q).erase g) ≤ v 0 x)
    (dPay : ∀ g ∈ (threeTails x y z).erase q,
      value v 3 (((threeTails x y z).erase q).erase g) ≤ v 3 z + v 3 q) :
    HasCompleteEFX v ∨ LowerCapLowFive v x y z q := by
  let L := threeTails x y z
  let M := L.erase q
  let P : Finset Good := {z,q}
  have nzq := (threeTails_avoids qL).2.2.symm
  have pc : P.card = 2 := by simp [P,Finset.card_insert_of_notMem,nzq]
  have pv (i : Agent) : value v i P = v i z + v i q := value_physical_pair v i nzq
  have mCard : M.card = 5 := by
    change ((threeTails x y z).erase q).card = 5
    rw [Finset.card_erase_of_mem qL,threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  have noY : y ∉ M := fun h => (threeTails_avoids (Finset.mem_of_mem_erase h)).2.1 rfl
  have seed : ScalarStock (insert y M) M ({y} : Finset Good) :=
    ⟨Finset.disjoint_singleton_right.mpr noY,by simp [Finset.union_comm]⟩
  have inv := complete_padded_native_cut ctx.xy ctx.xz ctx.yz qL seed
  have head (i : Agent) (hi : i = 1 ∨ i = 2) (g : Good) (hg : g ∈ M) :
      (i = 1 ∧ value v i (M.erase g) ≤ v i y) ∨
      (i = 2 ∧ value v i (M.erase g) ≤ v i y) := by
    have sz : (M.erase g).card = 4 := by rw [Finset.card_erase_of_mem hg,mCard]
    rcases hi with h | h
    · subst i; exact Or.inl ⟨rfl,(bLow _ (Finset.erase_subset _ _) sz).le⟩
    · subst i; exact Or.inr ⟨rfl,(cLow _ (Finset.erase_subset _ _) sz).le⟩
  have bp (g : Good) (hg : g ∈ M) : value v 1 (M.erase g) ≤ v 1 y := by
    exact (bLow _ (Finset.erase_subset _ _) (by rw [Finset.card_erase_of_mem hg,mCard])).le
  have cp (g : Good) (hg : g ∈ M) : value v 2 (M.erase g) ≤ v 2 y := by
    exact (cLow _ (Finset.erase_subset _ _) (by rw [Finset.card_erase_of_mem hg,mCard])).le
  have abare (g : Good) (hg : g ∈ P) : v 0 g ≤ value v 0 ({x} : Finset Good) := by
    simpa [value] using (show v 0 g ≤ v 0 x from ctx.favorites 0 g)
  have bbare (g : Good) (hg : g ∈ P) : v 1 g ≤ value v 1 ({y} : Finset Good) := by
    simp only [value, Finset.sum_singleton]
    rcases Finset.mem_insert.mp hg with h | h
    · subst g; exact ctx.anchor_order
    · rw [Finset.mem_singleton.mp h]; exact ctx.pure_ceiling q qL
  have cbare (g : Good) (hg : g ∈ P) : v 2 g ≤ value v 2 ({y} : Finset Good) := by
    simpa [value] using (show v 2 g ≤ v 2 y from ctx.favorites 2 g)
  have affords (i : Agent) (h : max (v i z) (v i q) ≤ value v i M) (g : Good) (hg : g ∈ P) :
      v i g ≤ value v i M := by
    rcases Finset.mem_insert.mp hg with he | he
    · subst g; exact (le_max_left _ _).trans h
    · rw [Finset.mem_singleton.mp he]; exact (le_max_right _ _).trans h
  by_cases fb : max (v 1 z) (v 1 q) ≤ value v 1 M
  · left
    let X : Agent → Finset Good := ![{x},M,{y},P]
    refine finish_two_bare_one_pair_one_wide ctx.nonnegative X inv 1 3 pc.le ?_ ?_ ?_
    · intro j hj hk
      fin_cases j
      · simp [X]
      · exact (hj rfl).elim
      · simp [X]
      · exact (hk rfl).elim
    · intro i hi g hg
      fin_cases i
      · simpa [X,value] using aPay g hg
      · exact (hi rfl).elim
      · simpa [X,value] using cp g hg
      · exact (dPay g hg).trans (le_of_eq (pv 3).symm)
    · intro i hi g hg
      fin_cases i
      · exact abare g hg
      · exact affords 1 fb g hg
      · exact cbare g hg
      · exact (hi rfl).elim
  by_cases fc : max (v 2 z) (v 2 q) ≤ value v 2 M
  · left
    let X : Agent → Finset Good := ![{x},{y},M,P]
    have stock : Complete X := by
      refine shifted_hall_strong_D_permute inv (Equiv.swap (1 : Agent) 2) ?_
      intro j; fin_cases j <;> rfl
    refine finish_two_bare_one_pair_one_wide ctx.nonnegative X stock 2 3 pc.le ?_ ?_ ?_
    · intro j hj hk
      fin_cases j
      · simp [X]
      · simp [X]
      · exact (hj rfl).elim
      · exact (hk rfl).elim
    · intro i hi g hg
      fin_cases i
      · simpa [X,value] using aPay g hg
      · simpa [X,value] using bp g hg
      · exact (hi rfl).elim
      · exact (dPay g hg).trans (le_of_eq (pv 3).symm)
    · intro i hi g hg
      fin_cases i
      · exact abare g hg
      · exact bbare g hg
      · exact affords 2 fc g hg
      · exact (hi rfl).elim
  by_cases fd : v 3 z ≤ value v 3 M
  · left
    let X : Agent → Finset Good := ![{x},P,{y},M]
    have stock : Complete X := by
      refine shifted_hall_strong_D_permute inv (Equiv.swap (1 : Agent) 3) ?_
      intro j; fin_cases j <;> rfl
    have bv : value v 1 M < value v 1 P := by
      apply (lt_of_not_ge fb).trans_le
      rw [pv 1]
      exact max_le (le_add_of_nonneg_right (ctx.nonnegative 1 q))
        (le_add_of_nonneg_left (ctx.nonnegative 1 z))
    refine finish_two_bare_one_pair_one_wide ctx.nonnegative X stock 3 1 pc.le ?_ ?_ ?_
    · intro j hj hk
      fin_cases j
      · simp [X]
      · exact (hk rfl).elim
      · simp [X]
      · exact (hj rfl).elim
    · intro i hi g hg
      fin_cases i
      · simpa [X,value] using aPay g hg
      · exact (value_erase_le v ctx.nonnegative 1 M g hg).trans bv.le
      · simpa [X,value] using cp g hg
      · exact (hi rfl).elim
    · intro i hi g hg
      fin_cases i
      · exact abare g hg
      · exact (hi rfl).elim
      · exact cbare g hg
      · exact (show v 3 g ≤ v 3 z from ctx.favorites 3 g).trans fd
  by_cases fa : max (v 0 z) (v 0 q) ≤ value v 0 M
  · left
    let X : Agent → Finset Good := ![M,{x},{y},P]
    have stock : Complete X := by
      refine shifted_hall_strong_D_permute inv (Equiv.swap (0 : Agent) 1) ?_
      intro j; fin_cases j <;> rfl
    refine finish_two_bare_one_pair_one_wide ctx.nonnegative X stock 0 3 pc.le ?_ ?_ ?_
    · intro j hj hk
      fin_cases j
      · exact (hj rfl).elim
      · simp [X]
      · simp [X]
      · exact (hk rfl).elim
    · intro i hi g hg
      fin_cases i
      · exact (hi rfl).elim
      · simpa [X,value] using (bp g hg).trans (show v 1 y ≤ v 1 x from ctx.favorites 1 y)
      · simpa [X,value] using cp g hg
      · exact (dPay g hg).trans (le_of_eq (pv 3).symm)
    · intro i hi g hg
      fin_cases i
      · exact affords 0 fa g hg
      · simpa [X,value] using (show v 1 g ≤ v 1 x from ctx.favorites 1 g)
      · exact cbare g hg
      · exact (hi rfl).elim
  exact Or.inr ⟨aPay,dPay,lt_of_not_ge fa,lt_of_not_ge fb,lt_of_not_ge fc,lt_of_not_ge fd⟩

end EFXFourThird
