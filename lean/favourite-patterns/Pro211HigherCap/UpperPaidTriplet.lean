import Pro211HigherCap.OnePadUpperTools

/-!
The common literal proof of the twenty paid-triplet returns in the
original upper-C one-pad market.  It uses the original actual prices,
not numerical exhaustion of valuation profiles.
-/
namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

def upperStock : Finset Good := {2,5,6,7,8}

def upperFloor (v : Valuation) (i : Agent) : ℝ :=
  if i=3 then v 3 3+v 3 4 else v i (threeAnchors 0 1 2 i)

theorem upper_stock_labels :
    ∀ t : Good, t∈upperStock → t=2 ∨ 5≤t.val := by
  unfold upperStock
  decide

theorem upper_stock_avoids :
    ∀ t : Good, t∈upperStock → t≠0 ∧ t≠1 ∧ t≠3 ∧ t≠4 := by
  unfold upperStock
  decide

theorem upper_pair_invoice {v : Valuation} (h : NativeNumeric v)
    (one : NativeOnePad v)
    (ordinary : ∀ t : Good, 5≤t.val → v 2 2+v 2 t≤v 2 1)
    (i : Agent) (p q : Good) (hp : p∈upperStock) (hq : q∈upperStock)
    (hne : p≠q) :
    v i p+v i q≤upperFloor v i := by
  have mixed (a : Good) (ha : 5≤a.val) :
      v i 2+v i a≤upperFloor v i := by
    fin_cases i
    · change v 0 2+v 0 a≤v 0 0
      exact h.shared_outside 0 (Or.inl rfl) a ha
    · change v 1 2+v 1 a≤v 1 0
      exact h.shared_outside 1 (Or.inr rfl) a ha
    · change v 2 2+v 2 a≤v 2 1
      exact ordinary a ha
    · change v 3 2+v 3 a≤v 3 3+v 3 4
      linarith [one a ha]
  rcases upper_stock_labels p hp with pe | po
  · subst p
    exact mixed q ((upper_stock_labels q hq).resolve_left (Ne.symm hne))
  rcases upper_stock_labels q hq with qe | qo
  · subst q
    simpa [add_comm] using mixed p po
  have pl : 3≤p.val := by omega
  have ql : 3≤q.val := by omega
  fin_cases i
  · change v 0 p+v 0 q≤v 0 0
    exact h.shared_pure 0 (Or.inl rfl) p q pl ql hne
  · change v 1 p+v 1 q≤v 1 0
    exact h.shared_pure 1 (Or.inr rfl) p q pl ql hne
  · change v 2 p+v 2 q≤v 2 1
    exact h.c_pure p q pl ql hne
  · change v 3 p+v 3 q≤v 3 3+v 3 4
    exact h.d_top p q pl ql hne

theorem upper_paid_triplet {v : Valuation} (h : NativeNumeric v)
    (one : NativeOnePad v)
    (ordinary : ∀ t : Good, 5≤t.val → v 2 2+v 2 t≤v 2 1)
    (i j : Agent) (hi : i=0 ∨ i=1) (hj : j=0 ∨ j=1) (ij : i≠j)
    (T : Finset Good) (sub : T⊆upperStock) (tc : T.card=3)
    (paid : v i 0<value v i T) :
    HasCompleteEFX v := by
  classical
  have phys : ∀ a b : Agent, (a=0 ∨ a=1) → (b=0 ∨ b=1) → a≠b →
      ∀ k : Agent, k=a ∨ k=b ∨ k=2 ∨ k=3 := by decide
  have rows := phys i j hi hj ij
  have i2 : i≠2 := by rcases hi with rfl|rfl <;> decide
  have j2 : j≠2 := by rcases hj with rfl|rfl <;> decide
  have i3 : i≠3 := by rcases hi with rfl|rfl <;> decide
  have j3 : j≠3 := by rcases hj with rfl|rfl <;> decide
  have stockCard : upperStock.card=5 := by unfold upperStock; decide
  have remCard : (upperStock\T).card=2 := by
    rw [Finset.card_sdiff_of_subset sub,stockCard,tc]
  obtain ⟨r,s,rs,spares⟩ := Finset.card_eq_two.mp remCard
  have rM : r∈upperStock\T := by rw [spares]; simp
  have sM : s∈upperStock\T := by rw [spares]; simp
  obtain ⟨rK,rN⟩ := Finset.mem_sdiff.mp rM
  obtain ⟨sK,sN⟩ := Finset.mem_sdiff.mp sM
  obtain ⟨r0,r1,r3,r4⟩ := upper_stock_avoids r rK
  obtain ⟨s0,s1,s3,s4⟩ := upper_stock_avoids s sK
  have T0 : 0∉T := fun hh => (upper_stock_avoids 0 (sub hh)).1 rfl
  have T1 : 1∉T := fun hh => (upper_stock_avoids 1 (sub hh)).2.1 rfl
  have T3 : 3∉T := fun hh => (upper_stock_avoids 3 (sub hh)).2.2.1 rfl
  have T4 : 4∉T := fun hh => (upper_stock_avoids 4 (sub hh)).2.2.2 rfl
  let A : Finset Good := {0,r}
  let C : Finset Good := {1,s}
  let D : Finset Good := {3,4}
  let X : Agent → Finset Good := fun k =>
    if k=i then T else if k=j then A else if k=2 then C else D
  have Xi : X i=T := by simp [X]
  have Xj : X j=A := by simp [X,Ne.symm ij]
  have X2 : X 2=C := by simp [X,Ne.symm i2,Ne.symm j2]
  have X3 : X 3=D := by simp [X,Ne.symm i3,Ne.symm j3]
  have dTA : Disjoint T A := by simp [A,Finset.disjoint_insert_right,T0,rN]
  have dTC : Disjoint T C := by simp [C,Finset.disjoint_insert_right,T1,sN]
  have dTD : Disjoint T D := by simp [D,Finset.disjoint_insert_right,T3,T4]
  have dAC : Disjoint A C := by
    simp [A,C,Finset.disjoint_insert_right,Ne.symm r1,s0,Ne.symm rs]
  have dAD : Disjoint A D := by
    simp [A,D,Finset.disjoint_insert_right,Ne.symm r3,Ne.symm r4]
  have dCD : Disjoint C D := by
    simp [C,D,Finset.disjoint_insert_right,Ne.symm s3,Ne.symm s4]
  have cA : A.card=2 := by simp [A,Ne.symm r0]
  have cC : C.card=2 := by simp [C,Ne.symm s1]
  have cD : D.card=2 := by decide
  have hcomplete : Complete X := by
    apply complete_of_disjoint_card
    · intro a b ab
      rcases rows a with ar|ar|ar|ar <;> rcases rows b with br|br|br|br
      all_goals first | exact (ab (ar.trans br.symm)).elim | rw [ar,br]
      all_goals
        simp only [Xi,Xj,X2,X3]
        first | exact dTA | exact dTA.symm | exact dTC | exact dTC.symm |
          exact dTD | exact dTD.symm | exact dAC | exact dAC.symm |
          exact dAD | exact dAD.symm | exact dCD | exact dCD.symm
    · have pair : (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) := by
        rcases hi with h0|h1
        · exact Or.inl ⟨h0,hj.resolve_left (fun q => ij (h0.trans q.symm))⟩
        · exact Or.inr ⟨h1,hj.resolve_right (fun q => ij (h1.trans q.symm))⟩
      rw [Fin.sum_univ_four]
      rcases pair with ⟨i0,j1⟩ | ⟨i1,j0⟩
      · have z0 : X 0=T := i0 ▸ Xi
        have z1 : X 1=A := j1 ▸ Xj
        simp [z0,z1,X2,X3,tc,cA,cC,cD]
      · have z0 : X 0=A := j0 ▸ Xj
        have z1 : X 1=T := i1 ▸ Xi
        simp [z0,z1,X2,X3,tc,cA,cC,cD]
  have favFloor (a : Agent) : v a (threeAnchors 0 1 2 a)≤upperFloor v a := by
    by_cases aa : a=3
    · subst a
      change v 3 2≤v 3 3+v 3 4
      exact h.d_paid.le
    · simp [upperFloor,aa]
  have paysFloor (a : Agent) : upperFloor v a≤value v a (X a) := by
    rcases rows a with ar|ar|ar|ar
    · rw [ar,Xi]
      have hPrice : upperFloor v i=v i 0 := by
        rcases hi with rfl|rfl <;> rfl
      exact hPrice.trans_le paid.le
    · rw [ar,Xj]
      have hPrice : upperFloor v j=v j 0 := by
        rcases hj with rfl|rfl <;> rfl
      rw [hPrice,show value v j A=v j 0+v j r from value_physical_pair v j (Ne.symm r0)]
      linarith [h.nonnegative j r]
    · rw [ar,X2]
      change v 2 1≤value v 2 C
      rw [show value v 2 C=v 2 1+v 2 s from value_physical_pair v 2 (Ne.symm s1)]
      linarith [h.nonnegative 2 s]
    · rw [ar,X3]
      change v 3 3+v 3 4≤value v 3 D
      rw [show value v 3 D=v 3 3+v 3 4 from value_physical_pair v 3 (by decide)]
  refine ⟨X,hcomplete,?_⟩
  intro a b g hg
  by_cases bi : b=i
  · subst b
    rw [Xi] at hg ⊢
    have ec : (T.erase g).card=2 := by rw [Finset.card_erase_of_mem hg,tc]
    obtain ⟨p,q,pq,ee⟩ := Finset.card_eq_two.mp ec
    have pp : p∈T.erase g := by rw [ee]; simp
    have qq : q∈T.erase g := by rw [ee]; simp
    rw [ee,value_physical_pair v a pq]
    exact (upper_pair_invoice h one ordinary a p q
      (sub (Finset.mem_of_mem_erase pp)) (sub (Finset.mem_of_mem_erase qq)) pq).trans (paysFloor a)
  have bc : (X b).card≤2 := by
    rcases rows b with ar|ar|ar|ar
    · exact (bi ar).elim
    · rw [ar,Xj,cA]
    · rw [ar,X2,cC]
    · rw [ar,X3,cD]
  exact (small_bundle_head_le_favorite v h.nonnegative a _ (h.favorites a) (X b) bc g hg).trans
    ((favFloor a).trans (paysFloor a))

end Pro211HigherCap
