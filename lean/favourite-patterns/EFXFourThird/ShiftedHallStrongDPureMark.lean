import EFXFourThird.ShiftedHallStrongDMixed

/-! Spend an actual shared native z mark after the pure J D refusal. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 3000000 in
theorem shifted_hall_strong_D_pure_mark_spend
    {v : Valuation} {x y z p q r s w : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (pGreat : ∀ t ∈ shiftedHallJ q r s, v 3 t ≤ v 3 p)
    (gap : ShiftedHallStrongCGap v x y z p q r s)
    (fee : v 3 z + v 3 p < value v 3 (shiftedHallJ q r s))
    (hw : w ∈ shiftedHallJ q r s)
    (i : Agent) (shared : i = 0 ∨ i = 1)
    (debt : v i x ≤ v i z + v i w) :
    HasCompleteEFX v := by
  let L := threeTails x y z
  let P := shiftedHallPair x y z p q r s
  let J := shiftedHallJ q r s
  let K := J.erase w
  let M : Finset Good := {z,w}
  let N : Finset Good := {x,y}
  let D := insert p K
  obtain ⟨st,jc,jsub⟩ := shifted_hall_greatest_p_stock ctx h bad
  obtain ⟨pc,pl,_,_,delta⟩ := shifted_hall_paid_P_guard ctx h bad
  have pL := Finset.mem_of_mem_erase h.p_mem
  have jL : J ⊆ L := jsub.trans (Finset.erase_subset _ _)
  have wL := jL hw
  obtain ⟨wx,wy,wz⟩ := threeTails_avoids wL
  have wp : w ≠ p := (Finset.mem_erase.mp (jsub hw)).1
  have kL : K ⊆ L := (Finset.erase_subset _ _).trans jL
  have pcK : p ∉ K := fun hp => (Finset.mem_erase.mp (jsub (Finset.mem_of_mem_erase hp))).1 rfl
  have kCard : K.card = 2 := by
    change ((shiftedHallJ q r s).erase w).card = 2
    rw [Finset.card_erase_of_mem hw,jc]
  have dL : D ⊆ L := Finset.insert_subset_iff.mpr ⟨pL,kL⟩
  have dCard : D.card = 3 := by rw [Finset.card_insert_of_notMem pcK,kCard]
  have mCard : M.card = 2 := by simp [M,Finset.card_insert_of_notMem,wz.symm]
  have nCard : N.card = 2 := by simp [N,Finset.card_insert_of_notMem,ctx.xy]
  have pT : p ∉ P := by
    intro hp
    have pt : P ⊆ shiftedHallTails x y z p q :=
      (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    exact (Finset.mem_erase.mp (pt hp)).1 rfl
  have pd : Disjoint P D := by
    apply Finset.disjoint_left.mpr
    intro g hg hD
    rcases Finset.mem_insert.mp hD with e | e
    · exact pT (e ▸ hg)
    · exact Finset.disjoint_left.mp st.disjoint hg
        (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase e))
  have mn : Disjoint M N := by
    simp [M,N,wx.symm,wy.symm,ctx.xz,ctx.yz]
  have mp : Disjoint M P := by
    refine Finset.disjoint_insert_left.mpr ⟨?_,?_⟩
    · exact fun hh => (threeTails_avoids (pl hh)).2.2 rfl
    · exact Finset.disjoint_singleton_left.mpr
        (fun hh => Finset.disjoint_left.mp st.disjoint hh (Finset.mem_insert_of_mem hw))
  have md : Disjoint M D := by
    refine Finset.disjoint_insert_left.mpr ⟨?_,?_⟩
    · exact fun hh => (threeTails_avoids (dL hh)).2.2 rfl
    · refine Finset.disjoint_singleton_left.mpr ?_
      simp [D,K,wp]
  have np : Disjoint N P := by
    refine Finset.disjoint_insert_left.mpr ⟨?_,?_⟩
    · exact fun hh => (threeTails_avoids (pl hh)).1 rfl
    · exact Finset.disjoint_singleton_left.mpr (fun hh => (threeTails_avoids (pl hh)).2.1 rfl)
  have nd : Disjoint N D := by
    refine Finset.disjoint_insert_left.mpr ⟨?_,?_⟩
    · exact fun hh => (threeTails_avoids (dL hh)).1 rfl
    · exact Finset.disjoint_singleton_left.mpr (fun hh => (threeTails_avoids (dL hh)).2.1 rfl)
  have stock : Complete (![M,N,P,D] : Agent → Finset Good) := by
    apply complete_of_disjoint_card
    · intro a b ne
      fin_cases a <;> fin_cases b
      all_goals
        first
        | contradiction
        | exact mn
        | exact mn.symm
        | exact mp
        | exact mp.symm
        | exact md
        | exact md.symm
        | exact np
        | exact np.symm
        | exact nd
        | exact nd.symm
        | exact pd
        | exact pd.symm
    · rw [Fin.sum_univ_four]
      change M.card + N.card + P.card + D.card = 9
      exact (by rw [mCard,nCard,show P.card = 2 from pc,dCard])
  have swapped : Complete (![N,M,P,D] : Agent → Finset Good) := by
    refine shifted_hall_strong_D_permute stock (Equiv.swap (0 : Agent) 1) ?_
    intro a
    fin_cases a <;> rfl
  have dFloor : v 3 z ≤ value v 3 D := by
    have vd := value_insert v 3 p K pcK
    have vj := value_erase v 3 w J hw
    change v 3 z + v 3 p < value v 3 J at fee
    linarith [pGreat w hw,ctx.nonnegative 3 p]
  have pPaid : v 2 y + v 2 p < value v 2 P := bad.c_expensive
  have cFloor : v 2 y ≤ value v 2 P := by linarith [ctx.nonnegative 2 p]
  have cFav : Favorite v 2 y := ctx.favorites 2
  have deltaLo : value v 2 P - v 2 y ≤ v 2 y := by
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (by rw [show P.card = 2 from pc]; decide : 0 < P.card)
    linarith [delta a ha,cFav a]
  have atom (a : Good) (ha : a ∈ D) : v 2 a ≤ value v 2 P - v 2 y := by
    rcases Finset.mem_insert.mp ha with e | e
    · rw [e]; linarith
    · exact (shifted_hall_strong_C_atom_price ctx gap (Finset.mem_of_mem_erase e)).le
  have cBudget : ∀ g ∈ D, value v 2 (D.erase g) ≤ value v 2 P := by
    intro g hg
    have two : (D.erase g).card = 2 := by rw [Finset.card_erase_of_mem hg,dCard]
    obtain ⟨a,b,ab,eq⟩ := Finset.card_eq_two.mp two
    have ha : a ∈ D := Finset.mem_of_mem_erase (show a ∈ D.erase g by rw [eq]; simp)
    have hb : b ∈ D := Finset.mem_of_mem_erase (show b ∈ D.erase g by rw [eq]; simp)
    rw [eq,value_physical_pair v 2 ab]
    linarith [atom a ha,atom b hb]
  have sharedBudget (a : Agent) (ha : a = 0 ∨ a = 1) :
      ∀ g ∈ D, value v a (D.erase g) ≤ v a x := by
    intro g hg
    exact (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz ctx.no_seed
      a ha (D.erase g) ((Finset.erase_subset _ _).trans dL)
      (by rw [Finset.card_erase_of_mem hg,dCard])).le
  have fN (j : Agent) : v j x ≤ value v j N :=
    atom_le_whole_of_member ctx.nonnegative j N (by simp [N])
  have fM : v i x ≤ value v i M := by rw [value_physical_pair v i wz.symm]; exact debt
  rcases shared with hi | hi
  · subst i
    exact shifted_hall_strong_D_finish_one_wide ctx M N P D stock mCard.le nCard.le pc.le
      fM (fN 1) cFloor dFloor
      (fun g hg => (sharedBudget 0 (Or.inl rfl) g hg).trans fM)
      (fun g hg => (sharedBudget 1 (Or.inr rfl) g hg).trans (fN 1)) cBudget
  · subst i
    exact shifted_hall_strong_D_finish_one_wide ctx N M P D swapped nCard.le mCard.le pc.le
      (fN 0) fM cFloor dFloor
      (fun g hg => (sharedBudget 0 (Or.inl rfl) g hg).trans (fN 0))
      (fun g hg => (sharedBudget 1 (Or.inr rfl) g hg).trans fM) cBudget

end EFXFourThird
