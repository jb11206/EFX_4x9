import EFXFourThird.LowerCapPreciseFrontier

/-! One of the exact final strong-B three-mandatory exits: a shared
observer is actually paid by G. No degree of rank alignment is assumed. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 3000000 in
theorem lower_cap_mandatory_shared_paid_G
    {v : Valuation} {x y z q m n : Good} (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z)
    (hm : m ∈ (threeTails x y z).erase q)
    (hn : n ∈ ((threeTails x y z).erase q).erase m)
    (below : ∀ (i : Agent) (H : Finset Good), H ⊆ threeTails x y z →
      (q ∉ H ∨ m ∉ H ∨ n ∉ H) → value v i H < v i z)
    (paid : v 0 x ≤ value v 0 ({q,m,n} : Finset Good) ∨
      v 1 x ≤ value v 1 ({q,m,n} : Finset Good)) : HasCompleteEFX v := by
  let L := threeTails x y z
  let G : Finset Good := {q,m,n}
  let R := L \ G
  have mL := Finset.mem_of_mem_erase hm
  have nL := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hn)
  have qm := (Finset.mem_erase.mp hm).1.symm
  have qn := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hn)).1.symm
  have mn := (Finset.mem_erase.mp hn).1.symm
  have gL : G ⊆ L :=
    Finset.insert_subset qL (Finset.insert_subset mL (Finset.singleton_subset_iff.mpr nL))
  have gc : G.card = 3 := by simp [G,Finset.card_insert_of_notMem,qm,qn,mn]
  have rc : R.card = 3 := by
    rw [Finset.card_sdiff_of_subset gL,threeTails_card x y z ctx.xy ctx.xz ctx.yz,gc]
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by rw [rc]; decide : 0 < R.card)
  have rest : (R.erase a).card = 2 := by rw [Finset.card_erase_of_mem ha,rc]
  obtain ⟨b,c,nbc,rs⟩ := Finset.card_eq_two.mp rest
  have bO : b ∈ R.erase a := by simp [rs]
  have cO : c ∈ R.erase a := by simp [rs]
  have hb := Finset.mem_of_mem_erase bO
  have hc := Finset.mem_of_mem_erase cO
  have nab := (Finset.mem_erase.mp bO).1.symm
  have nac := (Finset.mem_erase.mp cO).1.symm
  obtain ⟨aL,naG⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨bL,nbG⟩ := Finset.mem_sdiff.mp hb
  obtain ⟨cL,ncG⟩ := Finset.mem_sdiff.mp hc
  obtain ⟨ax,ay,az⟩ := threeTails_avoids aL
  obtain ⟨bx,by',bz⟩ := threeTails_avoids bL
  obtain ⟨cx,cy,cz⟩ := threeTails_avoids cL
  let P : Finset Good := {x,a}
  let Q : Finset Good := {y,b}
  let S : Finset Good := {z,c}
  have pc : P.card = 2 := by simp [P,Finset.card_insert_of_notMem,ax.symm]
  have qc : Q.card = 2 := by simp [Q,Finset.card_insert_of_notMem,by'.symm]
  have sc : S.card = 2 := by simp [S,Finset.card_insert_of_notMem,cz.symm]
  have noX : x ∉ G := fun h => (threeTails_avoids (gL h)).1 rfl
  have noY : y ∉ G := fun h => (threeTails_avoids (gL h)).2.1 rfl
  have noZ : z ∉ G := fun h => (threeTails_avoids (gL h)).2.2 rfl
  have gP : Disjoint G P := by simp [P,Finset.disjoint_insert_right,noX,naG]
  have gQ : Disjoint G Q := by simp [Q,Finset.disjoint_insert_right,noY,nbG]
  have gS : Disjoint G S := by simp [S,Finset.disjoint_insert_right,noZ,ncG]
  have pq : Disjoint P Q := by
    simp [P,Q,Finset.disjoint_insert_right,Finset.disjoint_insert_left,ctx.xy.symm,bx,ay.symm,nab.symm]
  have ps : Disjoint P S := by
    simp [P,S,Finset.disjoint_insert_right,Finset.disjoint_insert_left,ctx.xz.symm,cx,az.symm,nac.symm]
  have qs : Disjoint Q S := by
    simp [Q,S,Finset.disjoint_insert_right,Finset.disjoint_insert_left,ctx.yz.symm,cy,bz.symm,nbc.symm]
  have st : Complete (![G,P,Q,S] : Agent → Finset Good) := by
    apply complete_of_disjoint_card
    · intro i j neq
      fin_cases i <;> fin_cases j
      all_goals
        first
        | contradiction
        | exact gP
        | exact gP.symm
        | exact gQ
        | exact gQ.symm
        | exact gS
        | exact gS.symm
        | exact pq
        | exact pq.symm
        | exact ps
        | exact ps.symm
        | exact qs
        | exact qs.symm
    · rw [Fin.sum_univ_four]
      simp [gc,pc,qc,sc]
  have tariff (i : Agent) (g : Good) (hg : g ∈ G) : value v i (G.erase g) ≤ v i z := by
    apply (below i (G.erase g) ((Finset.erase_subset _ _).trans gL) ?_).le
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with he | he | he
    · subst g; exact Or.inl (Finset.notMem_erase _ _)
    · subst g; exact Or.inr (Or.inl (Finset.notMem_erase _ _))
    · subst g; exact Or.inr (Or.inr (Finset.notMem_erase _ _))
  have af : ∀ i, v i x ≤ value v i P := fun i =>
    atom_le_whole_of_member ctx.nonnegative i P (Finset.mem_insert_self _ _)
  have cf : v 2 y ≤ value v 2 Q :=
    atom_le_whole_of_member ctx.nonnegative 2 Q (Finset.mem_insert_self _ _)
  have df : v 3 z ≤ value v 3 S :=
    atom_le_whole_of_member ctx.nonnegative 3 S (Finset.mem_insert_self _ _)
  rcases paid with aF | bF
  · let X : Agent → Finset Good := ![G,P,Q,S]
    refine finish_native_one_wide ctx.nonnegative ctx.favorites X st 0 ?_ ?_ ?_
    · intro i ni
      fin_cases i
      · exact (ni rfl).elim
      · exact pc.le
      · exact qc.le
      · exact sc.le
    · intro i
      fin_cases i
      · exact aF
      · exact af 1
      · exact cf
      · exact df
    · intro i ni g hg
      fin_cases i
      · exact (ni rfl).elim
      · exact (tariff 1 g hg).trans ((show v 1 z ≤ v 1 x from ctx.favorites 1 z).trans (af 1))
      · exact (tariff 2 g hg).trans ((show v 2 z ≤ v 2 y from ctx.favorites 2 z).trans cf)
      · exact (tariff 3 g hg).trans df
  · let X : Agent → Finset Good := ![P,G,Q,S]
    have ss : Complete X := by
      refine shifted_hall_strong_D_permute st (Equiv.swap (0 : Agent) 1) ?_
      intro i; fin_cases i <;> rfl
    refine finish_native_one_wide ctx.nonnegative ctx.favorites X ss 1 ?_ ?_ ?_
    · intro i ni
      fin_cases i
      · exact pc.le
      · exact (ni rfl).elim
      · exact qc.le
      · exact sc.le
    · intro i
      fin_cases i
      · exact af 0
      · exact bF
      · exact cf
      · exact df
    · intro i ni g hg
      fin_cases i
      · exact (tariff 0 g hg).trans ((show v 0 z ≤ v 0 x from ctx.favorites 0 z).trans (af 0))
      · exact (ni rfl).elim
      · exact (tariff 2 g hg).trans ((show v 2 z ≤ v 2 y from ctx.favorites 2 z).trans cf)
      · exact (tariff 3 g hg).trans df

end EFXFourThird
