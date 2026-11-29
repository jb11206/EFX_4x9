import EFXFourThird.WeakBQuartetDOnly

/-! Exact weak-B pure A veto with a native pad rotation back to D's
greatest q. The C-paid head protects both alternate y pads. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 3000000 in
theorem weak_B_quartet_pure_A_refusal
    {v : Valuation} {x y z p q : Good} {P K : Finset Good}
    (ctx : OrientedThreeAnchors v x y z) (cut : LowerCapYQuartet v x y z p P K)
    (pLarg : p ∈ threeTails x y z) (qP : q ∈ P)
    (qMax : ∀ g ∈ threeTails x y z, v 3 g ≤ v 3 q)
    (low : value v 1 ((threeTails x y z).erase q) < v 1 y)
    (dCap : NativePurePairCap v 3 z (threeTails x y z))
    (aDebt : v 0 x < value v 0 K) : HasCompleteEFX v := by
  let L := threeTails x y z
  have pL : P ⊆ L := cut.pPure.trans (Finset.erase_subset _ _)
  have kL : K ⊆ L := cut.kPure.trans (Finset.erase_subset _ _)
  have dis : Disjoint P K := cut.stock.disjoint.mono_right (Finset.subset_insert _ _)
  obtain ⟨b,hb,bMax⟩ := Finset.exists_max_image P (v 2) (Finset.card_pos.mp
    (by rw [cut.pCard]; decide : 0 < P.card))
  have one : (P.erase b).card = 1 := by rw [Finset.card_erase_of_mem hb,cut.pCard]
  obtain ⟨a,he⟩ := Finset.card_eq_one.mp one
  have hae : a ∈ P.erase b := by simp [he]
  have ha := Finset.mem_of_mem_erase hae
  have nab := (Finset.mem_erase.mp hae).1
  have pEq : P = {a,b} := by
    have e := Finset.insert_erase hb
    rw [he] at e
    exact e.symm.trans (Finset.pair_comm b a)
  have aL := pL ha
  have bL := pL hb
  obtain ⟨ax,ay,az⟩ := threeTails_avoids aL
  obtain ⟨bx,by',bz⟩ := threeTails_avoids bL
  obtain ⟨qx,qy,qz⟩ := threeTails_avoids pLarg
  have aq := (Finset.mem_erase.mp (cut.pPure ha)).1
  have bq := (Finset.mem_erase.mp (cut.pPure hb)).1
  let B : Finset Good := {x,a}
  let C : Finset Good := {y,b}
  let D : Finset Good := {z,p}
  have bc : B.card = 2 := by simp [B,Finset.card_insert_of_notMem,ax.symm]
  have cc : C.card = 2 := by simp [C,Finset.card_insert_of_notMem,by'.symm]
  have dc : D.card = 2 := by simp [D,Finset.card_insert_of_notMem,qz.symm]
  have bv : value v 1 B = v 1 x + v 1 a := value_physical_pair v 1 ax.symm
  have cv : value v 2 C = v 2 y + v 2 b := value_physical_pair v 2 by'.symm
  have dv : value v 3 D = v 3 z + v 3 p := value_physical_pair v 3 qz.symm
  have bf : v 1 x ≤ value v 1 B := by linarith [ctx.nonnegative 1 a]
  have cf : v 2 y ≤ value v 2 C := by linarith [ctx.nonnegative 2 b]
  have df : v 3 z ≤ value v 3 D := by linarith [ctx.nonnegative 3 p]
  have noX : x ∉ K := fun h => (threeTails_avoids (kL h)).1 rfl
  have noZ : z ∉ K := fun h => (threeTails_avoids (kL h)).2.2 rfl
  have naK : a ∉ K := Finset.disjoint_left.mp dis ha
  have nbK : b ∉ K := Finset.disjoint_left.mp dis hb
  have nqK : p ∉ K := fun h => (Finset.mem_erase.mp (cut.kPure h)).1 rfl
  have pureA : NativePurePairCap v 0 x L := fun S hs sc =>
    (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz ctx.no_seed
      0 (Or.inl rfl) S hs sc).le
  have pureB : NativePurePairCap v 1 x L := fun S hs sc =>
    (three_anchors_shared_pure_pair_caps ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz ctx.no_seed
      1 (Or.inr rfl) S hs sc).le
  have comp : ∀ g ∈ K, (K.erase g).card = 2 := fun g hg => by
    rw [Finset.card_erase_of_mem hg,cut.kCard]
  by_cases cAccept : ∀ g ∈ K, value v 2 (K.erase g) ≤ value v 2 C
  · have dKB : Disjoint K B := by simp [B,Finset.disjoint_insert_right,noX,naK]
    have dKC : Disjoint K C := by simp [C,Finset.disjoint_insert_right,cut.k_ne_y,nbK]
    have dKD : Disjoint K D := by simp [D,Finset.disjoint_insert_right,noZ,nqK]
    have dBC : Disjoint B C := by
      simp [B,C,Finset.disjoint_insert_right,Finset.disjoint_insert_left,ctx.xy,ctx.xy.symm,
        bx,bx.symm,ay,ay.symm,nab,nab.symm]
    have dBD : Disjoint B D := by
      simp [B,D,Finset.disjoint_insert_right,Finset.disjoint_insert_left,ctx.xz,ctx.xz.symm,
        qx,qx.symm,az,az.symm,aq,aq.symm]
    have dCD : Disjoint C D := by
      simp [C,D,Finset.disjoint_insert_right,Finset.disjoint_insert_left,ctx.yz,ctx.yz.symm,
        qy,qy.symm,bz,bz.symm,bq,bq.symm]
    let X : Agent → Finset Good := ![K,B,C,D]
    have bank : Complete X := by
      apply complete_of_disjoint_card
      · intro i j ij
        fin_cases i <;> fin_cases j
        all_goals
          first
          | contradiction
          | exact dKB
          | exact dKB.symm
          | exact dKC
          | exact dKC.symm
          | exact dKD
          | exact dKD.symm
          | exact dBC
          | exact dBC.symm
          | exact dBD
          | exact dBD.symm
          | exact dCD
          | exact dCD.symm
      · rw [Fin.sum_univ_four]
        simp [X,cut.kCard,bc,cc,dc]
    refine finish_native_one_wide ctx.nonnegative ctx.favorites X bank 0 ?_ ?_ ?_
    · intro j hj
      fin_cases j
      · exact (hj rfl).elim
      · exact bc.le
      · exact cc.le
      · exact dc.le
    · intro i
      fin_cases i
      · exact aDebt.le
      · exact bf
      · exact cf
      · exact df
    · intro i hi g hg
      change g ∈ K at hg
      have sub := (Finset.erase_subset g K).trans kL
      fin_cases i
      · exact (hi rfl).elim
      · exact (pureB _ sub (comp g hg)).trans bf
      · exact cAccept g hg
      · exact (dCap _ sub (comp g hg)).trans df
  push Not at cAccept
  obtain ⟨g,hg,cDebt⟩ := cAccept
  let Q := K.erase g
  have qvC : v 2 y < value v 2 Q := by linarith [cv,ctx.nonnegative 2 b]
  have qL := pL qP
  have qNotK : q ∉ K := Finset.disjoint_left.mp dis qP
  have qnp := (Finset.mem_erase.mp (cut.pPure qP)).1
  have pNotK : p ∉ K := fun h => (Finset.mem_erase.mp (cut.kPure h)).1 rfl
  have pNotQ : p ∉ Q := fun h => pNotK (Finset.mem_of_mem_erase h)
  have one : (P.erase q).card = 1 := by rw [Finset.card_erase_of_mem qP,cut.pCard]
  obtain ⟨r,rr⟩ := Finset.card_eq_one.mp one
  have rE : r ∈ P.erase q := by simp [rr]
  have rP := Finset.mem_of_mem_erase rE
  have rL := pL rP
  have rNQ := (Finset.mem_erase.mp rE).1
  have rNP := (Finset.mem_erase.mp (cut.pPure rP)).1
  have rK : r ∉ K := Finset.disjoint_left.mp dis rP
  have payerA (a0 : Good) (aL : a0 ∈ L) (aK : a0 ∉ K) :
      v 0 y + v 0 a0 ≤ v 0 x := by
    by_contra! debt
    have contains := three_anchors_paid_pair_contains_paid_pad ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz
      ctx.no_seed (i := 0) (j := 2) (Or.inl rfl) (Or.inl rfl) aL debt.le
      Q ((Finset.erase_subset _ _).trans kL) (comp g hg) qvC.le
    exact aK (Finset.mem_of_mem_erase contains)
  let S := ({r,p} : Finset Good)
  let E := insert y S
  let N := ({z,q} : Finset Good)
  have sPure : S ⊆ L.erase q :=
    Finset.insert_subset (Finset.mem_erase.mpr ⟨rNQ,rL⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨qnp.symm,pLarg⟩))
  have kPure : K ⊆ L.erase q := fun t ht =>
    Finset.mem_erase.mpr ⟨fun e => qNotK (e ▸ ht),kL ht⟩
  have sc : S.card = 2 := by simp [S,Finset.card_insert_of_notMem,rNP]
  have ds : Disjoint S K := by simp [S,Finset.disjoint_insert_left,rK,pNotK]
  have dTail : ScalarStock (L.erase q) S K := by
    refine ⟨ds,Finset.eq_of_subset_of_card_le (Finset.union_subset sPure kPure) ?_⟩
    rw [Finset.card_union_of_disjoint ds,sc,cut.kCard,Finset.card_erase_of_mem qL,
      show L.card = (threeTails x y z).card from rfl,threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  have nyK : y ∉ K := cut.k_ne_y
  have nyS : y ∉ S := fun h => (threeTails_avoids (Finset.mem_of_mem_erase (sPure h))).2.1 rfl
  have cut2 : ScalarStock (insert y (L.erase q)) E K := by
    refine ⟨?_,?_⟩
    · simp [E,Finset.disjoint_insert_left,nyK,ds]
    · change insert y S ∪ K = insert y (L.erase q)
      rw [Finset.insert_union,dTail.union_eq]
  have old := complete_padded_native_cut ctx.xy ctx.xz ctx.yz qL cut2
  have zq := (threeTails_avoids qL).2.2.symm
  have nCard : N.card = 2 := by simp [N,Finset.card_insert_of_notMem,zq]
  have nVal : value v 3 N = v 3 z + v 3 q := value_physical_pair v 3 zq
  have nyP := (threeTails_avoids pLarg).2.1.symm
  have lowerC : v 2 y + v 2 r ≤ value v 2 K := by
    have h1 := bMax r rP
    have h2 := value_erase_le v ctx.nonnegative 2 K g hg
    linarith [cv,cDebt]
  by_cases highC : v 2 y + v 2 p ≤ value v 2 K
  · have aActive : ∀ t ∈ E, value v 0 (E.erase t) ≤ v 0 x := by
      refine literal_insert_pair_heads 0 S y _ sc nyS
        (pureA S (sPure.trans (Finset.erase_subset _ _)) sc) ?_
      intro t ht
      rcases Finset.mem_insert.mp ht with h | h
      · rw [h]; exact payerA r rL rK
      · rw [Finset.mem_singleton.mp h]; exact payerA p pLarg pNotK
    have aOther : ∀ t ∈ K, value v 0 (K.erase t) ≤ v 0 x := fun t ht =>
      pureA _ ((Finset.erase_subset _ _).trans kL) (comp t ht)
    have bFloor : v 1 y ≤ value v 1 E :=
      atom_le_whole_of_member ctx.nonnegative 1 _ (Finset.mem_insert_self _ _)
    have bK : ∀ t ∈ K, value v 1 (K.erase t) ≤ value v 1 E := fun t ht =>
      ((value_subset_monotone ctx.nonnegative 1 ((Finset.erase_subset _ _).trans kPure)).trans low.le).trans bFloor
    have cFloor : v 2 y ≤ value v 2 K :=
      (le_add_of_nonneg_right (ctx.nonnegative 2 p)).trans highC
    have cE : ∀ t ∈ E, value v 2 (E.erase t) ≤ value v 2 K := by
      refine literal_insert_pair_heads 2 S y _ sc nyS ?_ ?_
      · rw [show S = ({r,p} : Finset Good) from rfl,value_physical_pair v 2 rNP]
        exact (add_le_add (show v 2 r ≤ v 2 y from ctx.favorites 2 r) le_rfl).trans highC
      · intro t ht
        rcases Finset.mem_insert.mp ht with h | h
        · rw [h]; exact lowerC
        · rw [Finset.mem_singleton.mp h]; exact highC
    have eCard : E.card = 3 := by change (insert y S).card = 3; rw [Finset.card_insert_of_notMem nyS,sc]
    have dE : ∀ t ∈ E, value v 3 (E.erase t) ≤ v 3 z + v 3 q := fun t ht =>
      lower_cap_D_guard_small_active_head ctx qL qMax dCap _
        ((Finset.erase_subset _ _).trans (Finset.insert_subset_insert _ (sPure.trans (Finset.erase_subset _ _))))
        (by rw [Finset.card_erase_of_mem ht,eCard])
    have dK : ∀ t ∈ K, value v 3 (K.erase t) ≤ v 3 z + v 3 q := fun t ht =>
      (dCap _ ((Finset.erase_subset _ _).trans kL) (comp t ht)).trans
        (le_add_of_nonneg_right (ctx.nonnegative 3 q))
    exact shifted_hall_guarded_active_same_width ctx qL E K cut2 aActive aOther dE dK
      bFloor cFloor bK cE
  let Xp := ({x,r} : Finset Good)
  let Yp := ({y,p} : Finset Good)
  have nrx := (threeTails_avoids rL).1.symm
  have notE : x ∉ E := by
    simp [E,S,ctx.xy,nrx,(threeTails_avoids pLarg).1.symm]
  have rm : r ∈ E := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have rb : E.erase r = Yp := by
    change (insert y (insert r ({p} : Finset Good))).erase r = {y,p}
    have rnY := (threeTails_avoids rL).2.1.symm
    rw [Finset.erase_insert_of_ne rnY,Finset.erase_insert (by simp [rNP])]
  have st1 : ScalarStock (insert x E) ({x} : Finset Good) E :=
    ⟨Finset.disjoint_singleton_left.mpr notE,by simp⟩
  have st2 : ScalarStock (insert x E) Xp Yp := by
    have h := st1.transfer rm
    rw [rb,show insert r ({x} : Finset Good) = Xp from Finset.pair_comm r x] at h
    exact h
  have mid := complete_recut_first_two old st1 st2
  let X : Agent → Finset Good := ![K,Xp,Yp,N]
  have bank : Complete X := by
    let e := (Equiv.swap (0 : Agent) 2).trans (Equiv.swap (0 : Agent) 1)
    refine shifted_hall_strong_D_permute mid e ?_
    intro i; fin_cases i <;> rfl
  have xc : Xp.card = 2 := by simp [Xp,Finset.card_insert_of_notMem,nrx]
  have yc : Yp.card = 2 := by simp [Yp,Finset.card_insert_of_notMem,nyP]
  have xp : v 1 x ≤ value v 1 Xp := atom_le_whole_of_member ctx.nonnegative 1 _ (Finset.mem_insert_self _ _)
  have yp : v 2 y ≤ value v 2 Yp := atom_le_whole_of_member ctx.nonnegative 2 _ (Finset.mem_insert_self _ _)
  have np : v 3 z ≤ value v 3 N := atom_le_whole_of_member ctx.nonnegative 3 _ (Finset.mem_insert_self _ _)
  have cp : value v 2 K ≤ value v 2 Yp := by rw [show value v 2 Yp = _ from value_physical_pair v 2 nyP]; exact (lt_of_not_ge highC).le
  refine finish_native_one_wide ctx.nonnegative ctx.favorites X bank 0 ?_ ?_ ?_
  · intro i ni; fin_cases i
    · exact (ni rfl).elim
    · exact xc.le
    · exact yc.le
    · exact nCard.le
  · intro i; fin_cases i
    · exact aDebt.le
    · exact xp
    · exact yp
    · exact np
  · intro i ni t ht
    have sub := (Finset.erase_subset t K).trans kL
    fin_cases i
    · exact (ni rfl).elim
    · exact (pureB _ sub (comp t ht)).trans xp
    · exact (value_erase_le v ctx.nonnegative 2 K t ht).trans cp
    · exact (dCap _ sub (comp t ht)).trans np

end EFXFourThird
