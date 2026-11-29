import EFXFourThird.ShiftedHallStrongMixed

/-! The other shared wide-head refusal in the strong C-gap branch:
A can spend an expensive pure J. A pure B refusal is already mixed. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem shifted_hall_strong_B_pure_gives_mixed
    {v : Valuation} {x y z p q r s : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (debt : v 1 x < value v 1 (shiftedHallJ q r s)) :
    ∃ t ∈ shiftedHallJ q r s,
      v 1 x < value v 1 (insert y ((shiftedHallJ q r s).erase t)) := by
  let J := shiftedHallJ q r s
  have qJ : q ∈ J := by simp [J,shiftedHallJ]
  refine ⟨q,qJ,?_⟩
  have hq := ctx.pure_ceiling q h.q_mem
  have qp := value_erase v 1 q J qJ
  obtain ⟨_,_,sub⟩ := shifted_hall_greatest_p_stock ctx h bad
  have hy : y ∉ J.erase q := fun hh =>
    (threeTails_avoids (Finset.mem_of_mem_erase (sub (Finset.mem_of_mem_erase hh)))).2.1 rfl
  rw [value_insert v 1 y _ hy]
  linarith

private theorem shifted_hall_strong_pure_role_permutation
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

set_option maxHeartbeats 2800000 in
theorem shifted_hall_strong_A_pure_spend
    {v : Valuation} {x y z p q r s : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (pGreat : ∀ t ∈ shiftedHallJ q r s, v 3 t ≤ v 3 p)
    (gap : ShiftedHallStrongCGap v x y z p q r s)
    (debt : v 0 x < value v 0 (shiftedHallJ q r s)) :
    HasCompleteEFX v := by
  let L := threeTails x y z
  let P := shiftedHallPair x y z p q r s
  let J := shiftedHallJ q r s
  let Y := insert y J
  let D : Finset Good := {z,p}
  have pL := Finset.mem_of_mem_erase h.p_mem
  obtain ⟨stock,jc,sub⟩ := shifted_hall_greatest_p_stock ctx h bad
  obtain ⟨pc,pl,_,_,delta⟩ := shifted_hall_paid_P_guard ctx h bad
  obtain ⟨a,b,ab,pp⟩ := Finset.card_eq_two.mp pc
  have pp' : P = ({a,b} : Finset Good) := pp
  let B : Finset Good := {x,a}
  let C : Finset Good := {y,b}
  let X : Agent → Finset Good := ![J,B,C,D]
  have aP : a ∈ P := by rw [pp']; simp
  have bP : b ∈ P := by rw [pp']; simp
  have ax := (threeTails_avoids (pl aP)).1
  have ay := (threeTails_avoids (pl aP)).2.1
  have bx := (threeTails_avoids (pl bP)).1
  have byy := (threeTails_avoids (pl bP)).2.1
  have xY : x ∉ Y := by
    intro hh
    rcases Finset.mem_insert.mp hh with he | he
    · exact ctx.xy he
    · exact (threeTails_avoids (Finset.mem_of_mem_erase (sub he))).1 rfl
  have yJ : y ∉ J := fun hh => (threeTails_avoids (Finset.mem_of_mem_erase (sub hh))).2.1 rfl
  have old0 : ScalarStock (insert x Y) ({x} : Finset Good) Y :=
    ⟨Finset.disjoint_singleton_left.mpr xY,by simp⟩
  have new0 : ScalarStock (insert x Y) J ({x,y} : Finset Good) := by
    have mv := old0.transfer (show y ∈ Y from Finset.mem_insert_self _ _)
    change ScalarStock (insert x Y) ({y,x} : Finset Good) ((insert y J).erase y) at mv
    rw [Finset.erase_insert yJ,show ({y,x} : Finset Good) = {x,y} from Finset.pair_comm y x] at mv
    exact mv.symm
  have actual := complete_recut_first_two (complete_padded_native_cut ctx.xy ctx.xz ctx.yz pL stock.symm) old0 new0
  let E : Finset Good := {x,y}
  have twoBefore : Complete (![E,P,J,D] : Agent → Finset Good) := by
    let e := (Equiv.swap (0 : Agent) 1).trans (Equiv.swap (0 : Agent) 2)
    refine shifted_hall_strong_pure_role_permutation actual e ?_
    intro j
    fin_cases j <;> rfl
  have old1 : ScalarStock (E ∪ P) E P := by
    refine ⟨?_,rfl⟩
    simp only [E,Finset.disjoint_insert_left,Finset.disjoint_singleton_left]
    exact ⟨fun hh => (threeTails_avoids (pl hh)).1 rfl,fun hh => (threeTails_avoids (pl hh)).2.1 rfl⟩
  have new1 : ScalarStock (E ∪ P) B C := by
    constructor
    · simp [B,C,ctx.xy,ctx.xy.symm,bx,bx.symm,ay,ay.symm,ab,ab.symm]
    · ext g
      rw [pp']
      simp only [B,C,E,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
      tauto
  have twoAfter := complete_recut_first_two twoBefore old1 new1
  have finalStock : Complete X := by
    let e := (Equiv.swap (0 : Agent) 2).trans (Equiv.swap (0 : Agent) 1)
    refine shifted_hall_strong_pure_role_permutation twoAfter e ?_
    intro j
    fin_cases j <;> rfl
  have hB : B.card = 2 := by simp [B,Finset.card_insert_of_notMem,ax.symm]
  have hC : C.card = 2 := by simp [C,Finset.card_insert_of_notMem,byy.symm]
  have hzp := (threeTails_avoids pL).2.2.symm
  have hD : D.card = 2 := by simp [D,Finset.card_insert_of_notMem,hzp]
  have dTot : value v 3 D = v 3 z + v 3 p := value_physical_pair v 3 hzp
  have bFloor : v 1 x ≤ value v 1 B := atom_le_whole_of_member ctx.nonnegative 1 B (by simp [B])
  have cFloor : v 2 y ≤ value v 2 C := atom_le_whole_of_member ctx.nonnegative 2 C (by simp [C])
  have dFloor : v 3 z ≤ value v 3 D := atom_le_whole_of_member ctx.nonnegative 3 D (by simp [D])
  have cFav : Favorite v 2 y := ctx.favorites 2
  have dFav : Favorite v 3 z := ctx.favorites 3
  have cHead : value v 2 P - v 2 y ≤ v 2 y := by linarith [delta a aP,cFav a]
  have floor (i : Agent) : v i (threeAnchors x y z i) ≤ value v i (X i) := by
    fin_cases i
    · exact debt.le
    · exact bFloor
    · exact cFloor
    · exact dFloor
  refine ⟨X,finalStock,?_⟩
  intro i j t ht
  fin_cases j
  · change t ∈ J at ht
    have jc' : J.card = 3 := jc
    have hc : (J.erase t).card = 2 := by rw [Finset.card_erase_of_mem ht,jc']
    have small : J.erase t ⊆ J := Finset.erase_subset _ _
    fin_cases i
    · exact value_erase_le v ctx.nonnegative 0 J t ht
    · exact (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz ctx.no_seed
        1 (Or.inr rfl) (J.erase t) (small.trans (sub.trans (Finset.erase_subset _ _))) hc).le.trans bFloor
    · exact (((shifted_hall_own_p_strong_pair_budget ctx h bad gap (J.erase t) small hc).le).trans cHead).trans cFloor
    · obtain ⟨g,k,gk,eq⟩ := Finset.card_eq_two.mp hc
      have gJ := small (show g ∈ J.erase t by rw [eq]; simp)
      have kJ := small (show k ∈ J.erase t by rw [eq]; simp)
      change value v 3 (J.erase t) ≤ value v 3 D
      rw [eq,value_physical_pair v 3 gk,dTot]
      linarith [dFav g,pGreat k kJ]
  · exact (small_bundle_head_le_favorite v ctx.nonnegative i _ (ctx.favorites i) B hB.le t ht).trans (floor i)
  · exact (small_bundle_head_le_favorite v ctx.nonnegative i _ (ctx.favorites i) C hC.le t ht).trans (floor i)
  · exact (small_bundle_head_le_favorite v ctx.nonnegative i _ (ctx.favorites i) D hD.le t ht).trans (floor i)

/-- All shared refusals of the original strong-gap wide packet are
dispatched. The callback only handles a real D refusal with both
shared bare x prices guarding all the old heads. -/
theorem shifted_hall_strong_only_D_veto_remains
    {v : Valuation} {x y z p q r s : Good} (ctx : OrientedThreeAnchors v x y z)
    (h : ShiftedHallPaid v x y z p q) (bad : ShiftedHallRefusal v x y z p q r s)
    (pGreat : ∀ t ∈ shiftedHallJ q r s, v 3 t ≤ v 3 p)
    (gap : ShiftedHallStrongCGap v x y z p q r s)
    (last : (∀ i : Agent, i = 0 ∨ i = 1 → ∀ t ∈ insert y (shiftedHallJ q r s),
      value v i ((insert y (shiftedHallJ q r s)).erase t) ≤ v i x) →
      ∀ t ∈ insert y (shiftedHallJ q r s), v 3 z + v 3 p <
        value v 3 ((insert y (shiftedHallJ q r s)).erase t) → HasCompleteEFX v) :
    HasCompleteEFX v := by
  let J := shiftedHallJ q r s
  let W := insert y J
  obtain ⟨_,_,sub⟩ := shifted_hall_greatest_p_stock ctx h bad
  have hy : y ∉ J := fun hm =>
    (threeTails_avoids (Finset.mem_of_mem_erase (sub hm))).2.1 rfl
  by_cases mixed : ∀ i : Agent, i = 0 ∨ i = 1 → ∀ t ∈ J,
    value v i (insert y (J.erase t)) ≤ v i x
  · by_cases a : v 0 x < value v 0 J
    · exact shifted_hall_strong_A_pure_spend ctx h bad pGreat gap a
    have b : value v 1 J ≤ v 1 x := by
      by_contra! fail
      obtain ⟨t,ht,f⟩ := shifted_hall_strong_B_pure_gives_mixed ctx h bad fail
      exact (not_lt_of_ge (mixed 1 (Or.inr rfl) t ht)) f
    have guard : ∀ i : Agent, i = 0 ∨ i = 1 → ∀ t ∈ W,
        value v i (W.erase t) ≤ v i x := by
      intro i hi t ht
      by_cases e : t = y
      · subst t
        change value v i ((insert y J).erase y) ≤ v i x
        rw [Finset.erase_insert hy]
        rcases hi with he | he
        · rw [he]; exact le_of_not_gt a
        · rw [he]; exact b
      have tj : t ∈ J := (Finset.mem_insert.mp ht).resolve_left e
      change value v i ((insert y J).erase t) ≤ _
      rw [Finset.erase_insert_of_ne (Ne.symm e)]
      exact mixed i hi t tj
    by_cases dd : ∀ t ∈ W, value v 3 (W.erase t) ≤ v 3 z + v 3 p
    · exact shifted_hall_own_p_strong_guarded_direct ctx h bad gap
        (guard 0 (Or.inl rfl)) dd
    push Not at dd
    obtain ⟨t,ht,fee⟩ := dd
    exact last guard t ht fee
  push Not at mixed
  obtain ⟨i,hi,t,ht,fee⟩ := mixed
  exact shifted_hall_strong_shared_mixed_spend ctx h bad pGreat gap ht i hi fee

end EFXFourThird
