import EFXFourThird.ShiftedHallGreatestPStrongGuard

/-! Spend a shared actual mixed wide head y+K in the strong C-gap
sector. Either shared observer is allowed to be the claimant. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

private theorem shifted_hall_strong_role_permutation
    {X Y : Agent → Finset Good} (h : Complete X) (perm : Equiv.Perm Agent)
    (eq : ∀ i, Y i = X (perm i)) : Complete Y := by
  intro g
  obtain ⟨i,hi,hu⟩ := h g
  refine ⟨perm.symm i,by change g ∈ Y (perm.symm i); rw [eq,perm.apply_symm_apply]; exact hi,?_⟩
  intro j hj
  apply perm.injective
  rw [perm.apply_symm_apply]
  change g ∈ Y j at hj
  rw [eq] at hj
  exact hu (perm j) hj

set_option maxHeartbeats 2600000 in
theorem shifted_hall_strong_shared_mixed_spend
    {v : Valuation} {x y z p q r s t : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (pGreat : ∀ t ∈ shiftedHallJ q r s, v 3 t ≤ v 3 p)
    (gap : ShiftedHallStrongCGap v x y z p q r s)
    (ht : t ∈ shiftedHallJ q r s)
    (i : Agent) (shared : i = 0 ∨ i = 1)
    (fee : v i x < value v i (insert y ((shiftedHallJ q r s).erase t))) :
    HasCompleteEFX v := by
  let L := threeTails x y z
  let P := shiftedHallPair x y z p q r s
  let J := shiftedHallJ q r s
  let K := J.erase t
  let F := insert t P
  let G := insert y K
  let D : Finset Good := {z,p}
  let O : Finset Good := {x}
  have pL := Finset.mem_of_mem_erase h.p_mem
  obtain ⟨start,jc,jsub⟩ := shifted_hall_greatest_p_stock ctx h bad
  obtain ⟨pc,pl,noMark,_,_⟩ := shifted_hall_paid_P_guard ctx h bad
  obtain ⟨stock,_,_,dF,dG⟩ := shifted_hall_greatest_p_triple_guards ctx h bad ht pGreat
  have jL : J ⊆ L := jsub.trans (Finset.erase_subset _ _)
  have kL : K ⊆ L := (Finset.erase_subset _ _).trans jL
  have hKc : K.card = 2 := by
    change ((shiftedHallJ q r s).erase t).card = 2
    rw [Finset.card_erase_of_mem ht,jc]
  have hyK : y ∉ K := fun hh => (threeTails_avoids (kL hh)).2.1 rfl
  have tP : t ∉ P := fun hP =>
    Finset.disjoint_left.mp start.disjoint hP (Finset.mem_insert_of_mem ht)
  have tL := jL ht
  have ty := (threeTails_avoids tL).2.1
  have fL : F ⊆ L := Finset.insert_subset_iff.mpr ⟨tL,pl⟩
  have fCard : F.card = 3 := by rw [Finset.card_insert_of_notMem tP,pc]
  have aPaidF (j : Agent) (sj : j = 0 ∨ j = 1) :
      ∀ d ∈ F, value v j (F.erase d) ≤ v j x := by
    intro d hd
    exact (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz
      ctx.no_seed j sj (F.erase d) ((Finset.erase_subset _ _).trans fL)
      (by rw [Finset.card_erase_of_mem hd,fCard])).le
  have aPaidG (j : Agent) (sj : j = 0 ∨ j = 1) :
      ∀ d ∈ G, value v j (G.erase d) ≤ v j x := by
    have ck : value v j K ≤ v j x :=
      (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz
        ctx.no_seed j sj K kL hKc).le
    refine literal_insert_pair_heads j K y _ hKc hyK ck ?_
    intro d hd
    have dn : d ∉ P := fun hh =>
      Finset.disjoint_left.mp start.disjoint hh (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hd))
    exact (noMark j sj d (kL hd) dn).le
  have cg : value v 2 G ≤ value v 2 P := by
    have old := shifted_hall_own_p_strong_C_wide_budget ctx h bad gap t (Finset.mem_insert_of_mem ht)
    rw [Finset.erase_insert_of_ne ty.symm] at old
    exact old
  have cPf : value v 2 P ≤ value v 2 F :=
    value_subset_monotone ctx.nonnegative 2 (Finset.subset_insert _ _)
  have cFloor : v 2 y ≤ value v 2 F := by
    have paid := bad.c_expensive
    change v 2 y + v 2 p < value v 2 P at paid
    linarith [ctx.nonnegative 2 p]
  have hzp := (threeTails_avoids pL).2.2.symm
  have dc : D.card = 2 := by simp [D,Finset.card_insert_of_notMem,hzp]
  have dTot : value v 3 D = v 3 z + v 3 p := value_physical_pair v 3 hzp
  have dFloor : v 3 z ≤ value v 3 D := by linarith [ctx.nonnegative 3 p]
  have hBase := complete_padded_native_cut ctx.xy ctx.xz ctx.yz pL stock
  have finish (A B : Finset Good)
      (side : (A = G ∧ B = O) ∨ (A = O ∧ B = G))
      (af : v 0 x ≤ value v 0 A) (bf : v 1 x ≤ value v 1 B) :
      HasCompleteEFX v := by
    let X : Agent → Finset Good := ![A,B,F,D]
    let H : Agent → Finset Good := ![O,F,G,D]
    have hStock : Complete X := by
      rcases side with e | e
      · let perm := (Equiv.swap (0 : Agent) 1).trans (Equiv.swap (1 : Agent) 2)
        refine shifted_hall_strong_role_permutation hBase perm ?_
        intro j
        fin_cases j
        · change A = G; exact e.1
        · change B = O; exact e.2
        · rfl
        · rfl
      · let perm := Equiv.swap (1 : Agent) 2
        refine shifted_hall_strong_role_permutation hBase perm ?_
        intro j
        fin_cases j
        · change A = O; exact e.1
        · change B = G; exact e.2
        · rfl
        · rfl
    have floor (j : Agent) : v j (threeAnchors x y z j) ≤ value v j (X j) := by
      fin_cases j
      · exact af
      · exact bf
      · exact cFloor
      · exact dFloor
    have sharedBudget (S : Finset Good) (hS : S = O ∨ S = G) :
        ∀ j d, d ∈ S → value v j (S.erase d) ≤ value v j (X j) := by
      rcases hS with e | e
      · subst S
        intro j d hd
        have he : d = x := Finset.mem_singleton.mp hd
        subst d
        simpa [O,value] using value_nonnegative v ctx.nonnegative j (X j)
      · subst S
        intro j d hd
        fin_cases j
        · exact (aPaidG 0 (Or.inl rfl) d hd).trans af
        · exact (aPaidG 1 (Or.inr rfl) d hd).trans bf
        · exact (value_erase_le v ctx.nonnegative 2 G d hd).trans (cg.trans cPf)
        · exact (dG d hd).trans (le_of_eq dTot.symm)
    refine ⟨X,hStock,?_⟩
    intro j l g hg
    fin_cases l
    · exact sharedBudget A (by rcases side with e | e; exact Or.inr e.1; exact Or.inl e.1) j g hg
    · exact sharedBudget B (by rcases side with e | e; exact Or.inl e.2; exact Or.inr e.2) j g hg
    · change g ∈ F at hg
      fin_cases j
      · exact (aPaidF 0 (Or.inl rfl) g hg).trans af
      · exact (aPaidF 1 (Or.inr rfl) g hg).trans bf
      · exact value_erase_le v ctx.nonnegative 2 F g hg
      · exact (dF g hg).trans (le_of_eq dTot.symm)
    · exact (small_bundle_head_le_favorite v ctx.nonnegative j _ (ctx.favorites j) D dc.le g hg).trans (floor j)
  rcases shared with e | e
  · subst i
    exact finish G O (Or.inl ⟨rfl,rfl⟩) fee.le (by simp [O,value])
  · subst i
    exact finish O G (Or.inr ⟨rfl,rfl⟩) (by simp [O,value]) fee.le

end EFXFourThird
