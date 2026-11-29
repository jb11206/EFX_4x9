import EFXFourThird.LowerCapMandatoryDMargin

/-! The physical outer stock in the strong-B three-mandatory endgame.
The fixed pure triple G can be frozen with bare x, or three remaining
physical pads can be placed on the actual x,y,z labels. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

structure MandatoryGStocks (x y z : Good) (G R : Finset Good) : Prop where
  gSub : G ⊆ threeTails x y z
  rSub : R ⊆ threeTails x y z
  gCard : G.card = 3
  rCard : R.card = 3
  dis : Disjoint G R

theorem mandatory_G_stocks
    {v : Valuation} {x y z q m n : Good} (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z)
    (hm : m ∈ (threeTails x y z).erase q)
    (hn : n ∈ ((threeTails x y z).erase q).erase m) :
    MandatoryGStocks x y z ({q,m,n} : Finset Good) (threeTails x y z \ {q,m,n}) := by
  let L := threeTails x y z
  let G := ({q,m,n} : Finset Good)
  have mL := Finset.mem_of_mem_erase hm
  have nL := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hn)
  have qm := (Finset.mem_erase.mp hm).1.symm
  have qn := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hn)).1.symm
  have mn := (Finset.mem_erase.mp hn).1.symm
  have gc : G.card = 3 := by simp [G,Finset.card_insert_of_notMem,qm,qn,mn]
  have gs : G ⊆ L :=
    Finset.insert_subset qL (Finset.insert_subset mL (Finset.singleton_subset_iff.mpr nL))
  refine ⟨gs,Finset.sdiff_subset,gc,?_,?_⟩
  · rw [Finset.card_sdiff_of_subset gs,threeTails_card x y z ctx.xy ctx.xz ctx.yz,gc]
  · exact Finset.disjoint_left.mpr (fun _ hg hr => (Finset.mem_sdiff.mp hr).2 hg)

theorem mandatory_G_physical_head_caps
    {v : Valuation} {x y z q m n : Good}
    (gs : ({q,m,n} : Finset Good) ⊆ threeTails x y z)
    (below : ∀ (i : Agent) (H : Finset Good), H ⊆ threeTails x y z →
      (q ∉ H ∨ m ∉ H ∨ n ∉ H) → value v i H < v i z) :
    ∀ i (g : Good), g ∈ ({q,m,n} : Finset Good) →
      value v i (({q,m,n} : Finset Good).erase g) ≤ v i z := by
  intro i g hg
  apply (below i _ ((Finset.erase_subset _ _).trans gs) ?_).le
  simp only [Finset.mem_insert,Finset.mem_singleton] at hg
  rcases hg with eq | eq | eq
  · subst g; exact Or.inl (Finset.notMem_erase _ _)
  · subst g; exact Or.inr (Or.inl (Finset.notMem_erase _ _))
  · subst g; exact Or.inr (Or.inr (Finset.notMem_erase _ _))

theorem mandatory_R_physical_atom_caps
    {v : Valuation} {x y z q m n : Good}
    (below : ∀ (i : Agent) (H : Finset Good), H ⊆ threeTails x y z →
      (q ∉ H ∨ m ∉ H ∨ n ∉ H) → value v i H < v i z) :
    ∀ i (g : Good), g ∈ (threeTails x y z \ {q,m,n}) → v i g ≤ v i z := by
  intro i g hg
  have hl := (Finset.mem_sdiff.mp hg).1
  have nh := (Finset.mem_sdiff.mp hg).2
  have hq : q ∉ ({g} : Finset Good) := by
    intro he
    have eq := Finset.mem_singleton.mp he
    exact nh (eq.symm ▸ Finset.mem_insert_self q {m,n})
  have h := below i {g} (Finset.singleton_subset_iff.mpr hl) (Or.inl hq)
  simpa [value] using h.le

set_option maxHeartbeats 2100000 in
theorem mandatory_G_bare_x_stock
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    {G R U V : Finset Good} (g : MandatoryGStocks x y z G R)
    (u : ScalarStock (insert y (insert z R)) U V) :
    Complete (![({x} : Finset Good),U,V,G] : Agent → Finset Good) := by
  let S := insert y (insert z R)
  have pureNot (a : Good) (ha : a ∈ G) : a ≠ x ∧ a ≠ y ∧ a ≠ z :=
    threeTails_avoids (g.gSub ha)
  have xS : x ∉ S := by
    have xr : x ∉ R := fun h => (threeTails_avoids (g.rSub h)).1 rfl
    simp [S,ctx.xy,ctx.xz,xr]
  have sxG : Disjoint ({x} : Finset Good) G := by
    have nx : x ∉ G := fun h => (pureNot _ h).1 rfl
    exact Finset.disjoint_singleton_left.mpr nx
  have sU : Disjoint ({x} : Finset Good) U :=
    Finset.disjoint_singleton_left.mpr (fun h => xS (u.left_subset h))
  have sV : Disjoint ({x} : Finset Good) V :=
    Finset.disjoint_singleton_left.mpr (fun h => xS (u.right_subset h))
  have sg : Disjoint S G := by
    apply Finset.disjoint_left.mpr
    intro a aS aG
    simp only [S,Finset.mem_insert] at aS
    rcases aS with h | h | h
    · exact (pureNot a aG).2.1 h
    · exact (pureNot a aG).2.2 h
    · exact Finset.disjoint_left.mp g.dis aG h
  have gu : Disjoint U G := sg.mono_left u.left_subset
  have gv : Disjoint V G := sg.mono_left u.right_subset
  have nrY : y ∉ R := fun h => (threeTails_avoids (g.rSub h)).2.1 rfl
  have nrZ : z ∉ R := fun h => (threeTails_avoids (g.rSub h)).2.2 rfl
  have sc : S.card = 5 := by
    have h : y ∉ insert z R := by simp [ctx.yz,nrY]
    change (insert y (insert z R)).card = 5
    rw [Finset.card_insert_of_notMem h,Finset.card_insert_of_notMem nrZ,g.rCard]
  have uv : U.card + V.card = 5 := by
    rw [← Finset.card_union_of_disjoint u.disjoint,u.union_eq]
    exact sc
  apply complete_of_disjoint_card
  · intro i j ij
    fin_cases i <;> fin_cases j
    all_goals
      first
      | contradiction
      | exact sU
      | exact sU.symm
      | exact sV
      | exact sV.symm
      | exact sxG
      | exact sxG.symm
      | exact u.disjoint
      | exact u.disjoint.symm
      | exact gu
      | exact gu.symm
      | exact gv
      | exact gv.symm
  · rw [Fin.sum_univ_four]
    change ({x} : Finset Good).card + U.card + V.card + G.card = 9
    rw [Finset.card_singleton,g.gCard]
    omega

theorem mandatory_bare_x_cut_literal_finish
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    {G R U V : Finset Good} (gs : MandatoryGStocks x y z G R)
    (stock : ScalarStock (insert y (insert z R)) U V)
    (hA : ∀ W : Finset Good, (W = U ∨ W = V) → ∀ h ∈ W, value v 0 (W.erase h) ≤ v 0 x)
    (hD : ∀ W : Finset Good, (W = U ∨ W = V) → ∀ h ∈ W, value v 3 (W.erase h) ≤ value v 3 G)
    (gCaps : ∀ i (h : Good), h ∈ G → value v i (G.erase h) ≤ v i z)
    (bG : v 1 z ≤ value v 1 U) (cG : v 2 z ≤ value v 2 V)
    (bAct : ∀ h ∈ V, value v 1 (V.erase h) ≤ value v 1 U)
    (cAct : ∀ h ∈ U, value v 2 (U.erase h) ≤ value v 2 V) :
    HasCompleteEFX v := by
  let X : Agent → Finset Good := ![{x},U,V,G]
  refine ⟨X,mandatory_G_bare_x_stock ctx gs stock,?_⟩
  intro i j t ht
  fin_cases j
  · have ht' : t = x := by simpa [X] using ht
    subst t
    simpa [X,value] using value_nonnegative v ctx.nonnegative i (X i)
  · change t ∈ U at ht
    fin_cases i
    · simpa [X,value] using hA U (Or.inl rfl) t ht
    · exact value_erase_le v ctx.nonnegative 1 U t ht
    · exact cAct t ht
    · exact hD U (Or.inl rfl) t ht
  · change t ∈ V at ht
    fin_cases i
    · simpa [X,value] using hA V (Or.inr rfl) t ht
    · exact bAct t ht
    · exact value_erase_le v ctx.nonnegative 2 V t ht
    · exact hD V (Or.inr rfl) t ht
  · change t ∈ G at ht
    fin_cases i
    · simpa [X,value] using (gCaps 0 t ht).trans (show v 0 z ≤ v 0 x from ctx.favorites 0 z)
    · exact (gCaps 1 t ht).trans bG
    · exact (gCaps 2 t ht).trans cG
    · exact value_erase_le v ctx.nonnegative 3 G t ht

end EFXFourThird
