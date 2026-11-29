import EFXFourThird.LowerCapYQuartetCore

/-! Exact pure-head A refusal of the original lower-cap y-quartet.
The two genuine exits are paid-triplet spend and C's physical paid pair. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 3000000 in
theorem lower_cap_y_quartet_pure_A_refusal
    {v : Valuation} {x y z q : Good} {P K : Finset Good}
    (ctx : OrientedThreeAnchors v x y z) (cut : LowerCapYQuartet v x y z q P K)
    (qL : q ∈ threeTails x y z) (qMax : ∀ g ∈ threeTails x y z, v 3 g ≤ v 3 q)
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
  obtain ⟨qx,qy,qz⟩ := threeTails_avoids qL
  have aq := (Finset.mem_erase.mp (cut.pPure ha)).1
  have bq := (Finset.mem_erase.mp (cut.pPure hb)).1
  let B : Finset Good := {x,a}
  let C : Finset Good := {y,b}
  let D : Finset Good := {z,q}
  have bc : B.card = 2 := by simp [B,Finset.card_insert_of_notMem,ax.symm]
  have cc : C.card = 2 := by simp [C,Finset.card_insert_of_notMem,by'.symm]
  have dc : D.card = 2 := by simp [D,Finset.card_insert_of_notMem,qz.symm]
  have bv : value v 1 B = v 1 x + v 1 a := value_physical_pair v 1 ax.symm
  have cv : value v 2 C = v 2 y + v 2 b := value_physical_pair v 2 by'.symm
  have dv : value v 3 D = v 3 z + v 3 q := value_physical_pair v 3 qz.symm
  have bf : v 1 x ≤ value v 1 B := by linarith [ctx.nonnegative 1 a]
  have cf : v 2 y ≤ value v 2 C := by linarith [ctx.nonnegative 2 b]
  have df : v 3 z ≤ value v 3 D := by linarith [ctx.nonnegative 3 q]
  have noX : x ∉ K := fun h => (threeTails_avoids (kL h)).1 rfl
  have noZ : z ∉ K := fun h => (threeTails_avoids (kL h)).2.2 rfl
  have naK : a ∉ K := Finset.disjoint_left.mp dis ha
  have nbK : b ∉ K := Finset.disjoint_left.mp dis hb
  have nqK : q ∉ K := fun h => (Finset.mem_erase.mp (cut.kPure h)).1 rfl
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
  have qv : v 2 y < value v 2 Q := by linarith [cv,ctx.nonnegative 2 b]
  have yGuard (t : Good) (ht : t ∈ P) : v 0 y + v 0 t ≤ v 0 x := by
    by_contra! hPay
    have req := three_anchors_paid_pair_contains_paid_pad ctx.nonnegative x y z ctx.xy ctx.xz ctx.yz
      ctx.no_seed (i := 0) (j := 2) (Or.inl rfl) (Or.inl rfl) (pL ht) hPay.le
      Q ((Finset.erase_subset _ _).trans kL) (comp g hg) qv.le
    exact Finset.disjoint_left.mp dis ht (Finset.mem_of_mem_erase req)
  have noYP : y ∉ P := fun h => (threeTails_avoids (pL h)).2.1 rfl
  have yPC : (insert y P).card = 3 := by rw [Finset.card_insert_of_notMem noYP,cut.pCard]
  have active : ScalarStock (insert y (L.erase q)) (insert y P) K := by
    have hNew := cut.stock.transfer (Finset.mem_insert_self y K)
    rw [Finset.erase_insert cut.k_ne_y] at hNew
    exact hNew
  have bFloor : v 1 y ≤ value v 1 (insert y P) :=
    atom_le_whole_of_member ctx.nonnegative 1 _ (Finset.mem_insert_self _ _)
  have cFloor : v 2 y ≤ value v 2 K :=
    qv.le.trans (value_erase_le v ctx.nonnegative 2 K g hg)
  have bPay : ∀ t ∈ K, value v 1 (K.erase t) ≤ value v 1 (insert y P) := by
    intro t ht
    obtain ⟨r,s,nrs,ers⟩ := Finset.card_eq_two.mp (comp t ht)
    have hr : r ∈ K.erase t := by simp [ers]
    have hs : s ∈ K.erase t := by simp [ers]
    rw [ers,value_physical_pair v 1 nrs]
    calc
      v 1 r + v 1 s ≤ v 1 y + v 1 s :=
        add_le_add (ctx.pure_ceiling r (kL (Finset.mem_of_mem_erase hr))) le_rfl
      _ ≤ value v 1 P := cut.b_single_tariff ctx (Finset.mem_of_mem_erase hs)
      _ ≤ value v 1 (insert y P) := value_subset_monotone ctx.nonnegative 1 (Finset.subset_insert _ _)
  have cP : value v 2 P ≤ value v 2 K := by
    rw [pEq,value_physical_pair v 2 nab]
    have h : v 2 a ≤ v 2 y := ctx.favorites 2 a
    linarith [cv,cDebt,value_erase_le v ctx.nonnegative 2 K g hg]
  have cMix : ∀ t ∈ P, v 2 y + v 2 t ≤ value v 2 K := by
    intro t ht
    linarith [bMax t ht,cv,cDebt,value_erase_le v ctx.nonnegative 2 K g hg]
  have dY : ∀ t ∈ insert y P, value v 3 ((insert y P).erase t) ≤ v 3 z + v 3 q := by
    intro t ht
    exact lower_cap_D_guard_small_active_head ctx qL qMax dCap _
      ((Finset.erase_subset _ _).trans (Finset.insert_subset_insert _ pL))
      (by rw [Finset.card_erase_of_mem ht,yPC])
  have dK : ∀ t ∈ K, value v 3 (K.erase t) ≤ v 3 z + v 3 q := by
    intro t ht
    exact (dCap _ ((Finset.erase_subset _ _).trans kL) (comp t ht)).trans
      (le_add_of_nonneg_right (ctx.nonnegative 3 q))
  exact shifted_hall_guarded_active_same_width ctx qL (insert y P) K active
    (literal_insert_pair_heads 0 P y _ cut.pCard noYP (pureA P pL cut.pCard) yGuard)
    (fun t ht => pureA _ ((Finset.erase_subset _ _).trans kL) (comp t ht))
    dY dK bFloor cFloor bPay (literal_insert_pair_heads 2 P y _ cut.pCard noYP cP cMix)

end EFXFourThird
