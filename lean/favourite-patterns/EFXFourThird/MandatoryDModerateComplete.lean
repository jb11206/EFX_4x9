import EFXFourThird.MandatoryDModeratePorts

/-! In the D-only mandatory sector, any actual R pair whose mounted z
exceeds G gives the original two-pad D scalar. The construction retains
the C pure guard, and if C refuses the mixed side it spends that head. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem mandatory_D_two_pad_complete_stock
    {v : Valuation} {x y z t : Good} (ctx : OrientedThreeAnchors v x y z)
    {G R T : Finset Good} (gs : MandatoryGStocks x y z G R)
    (tr : t ∈ R) (split : ScalarStock R ({t} : Finset Good) T) :
    Complete (![({x} : Finset Good),{y},insert t G,insert z T] : Agent → Finset Good) := by
  let Y : Finset Good := {y,t}
  let Z := insert z T
  have nrY : y ∉ R := fun h => (threeTails_avoids (gs.rSub h)).2.1 rfl
  have nrZ : z ∉ R := fun h => (threeTails_avoids (gs.rSub h)).2.2 rfl
  have old : Complete (![({x} : Finset Good),Y,Z,G] : Agent → Finset Good) :=
    mandatory_G_bare_x_stock ctx gs (mandatory_anchored_cut_stock ctx.yz nrY nrZ split)
  have jumble : Complete (![G,Y,({x} : Finset Good),Z] : Agent → Finset Good) := by
    let e := (Equiv.swap (0 : Agent) 3).trans (Equiv.swap (0 : Agent) 2)
    refine shifted_hall_strong_D_permute old e ?_
    intro i; fin_cases i <;> rfl
  have gY : Disjoint G Y := by
    have yy : y ∉ G := fun h => (threeTails_avoids (gs.gSub h)).2.1 rfl
    have tt : t ∉ G := fun h => Finset.disjoint_left.mp gs.dis h tr
    simp [Y,Finset.disjoint_insert_right,yy,tt]
  have base : ScalarStock (G ∪ Y) G Y := ⟨gY,rfl⟩
  have tm : t ∈ Y := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have eq : Y.erase t = ({y} : Finset Good) := by
    have hh := (threeTails_avoids (gs.rSub tr)).2.1
    change ({y,t} : Finset Good).erase t = {y}
    rw [Finset.erase_insert_of_ne hh.symm,Finset.erase_singleton]
    rfl
  have new := base.transfer tm
  rw [eq] at new
  have bank := complete_recut_first_two jumble base new
  refine shifted_hall_strong_D_permute bank (Equiv.swap (0 : Agent) 2) ?_
  intro i; fin_cases i <;> rfl

set_option maxHeartbeats 3900000 in
theorem mandatory_D_two_pad_scalar_exit
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    {G R : Finset Good} (gs : MandatoryGStocks x y z G R)
    (rBelow : ∀ (i : Agent) (W : Finset Good), W ⊆ R → value v i W ≤ v i z)
    (aZ : ∀ t ∈ R, v 0 z + v 0 t ≤ v 0 x)
    (dMargin : ∀ t ∈ R, v 3 z + v 3 t < value v 3 G)
    (top : ∀ r ∈ R, ∀ g ∈ G, v 3 r ≤ v 3 g)
    (a3 : ∀ T : Finset Good, T ⊆ threeTails x y z → T.card = 3 → value v 0 T ≤ v 0 x)
    (b3 : ∀ T : Finset Good, T ⊆ threeTails x y z → T.card = 3 → value v 1 T ≤ v 1 y)
    (c3 : ∀ T : Finset Good, T ⊆ threeTails x y z → T.card = 3 → value v 2 T ≤ v 2 y)
    (fee : ∃ T : Finset Good, T ⊆ R ∧ T.card = 2 ∧ value v 3 G < v 3 z + value v 3 T) :
    HasCompleteEFX v := by
  obtain ⟨T,tR,tc,price⟩ := fee
  let R₁ := R \ T
  have r1 : R₁.card = 1 := by change (R \ T).card = 1; rw [Finset.card_sdiff_of_subset tR,gs.rCard,tc]
  obtain ⟨t,rt⟩ := Finset.card_eq_one.mp r1
  have tR' : t ∈ R₁ := by simp [rt]
  have tR0 := (Finset.mem_sdiff.mp tR').1
  have nt := (Finset.mem_sdiff.mp tR').2
  have tails : ScalarStock R ({t} : Finset Good) T := by
    rw [← rt]
    refine ⟨Finset.disjoint_left.mpr (fun _ hU hT => (Finset.mem_sdiff.mp hU).2 hT),?_⟩
    ext d
    by_cases e : d ∈ T
    · simp [R₁,e,tR e]
    · simp [R₁,e]
  let U := insert t G
  let Z := insert z T
  have tNot : t ∉ G := fun hm => Finset.disjoint_left.mp gs.dis hm tR0
  have uc : U.card = 4 := by change (insert t G).card = 4; rw [Finset.card_insert_of_notMem tNot,gs.gCard]
  have us := Finset.insert_subset (gs.rSub tR0) gs.gSub
  have du : value v 3 G ≤ value v 3 U :=
    value_subset_monotone ctx.nonnegative 3 (Finset.subset_insert _ _)
  have zp : value v 3 G < value v 3 Z := by
    have nz : z ∉ T := fun h => (threeTails_avoids (gs.rSub (tR h))).2.2 rfl
    change value v 3 G < value v 3 (insert z T)
    rw [value_insert v 3 z _ nz]
    exact price
  have aU : ∀ g ∈ U, value v 0 (U.erase g) ≤ v 0 x := by
    intro g hg
    exact a3 _ ((Finset.erase_subset _ _).trans us) (by rw [Finset.card_erase_of_mem hg,uc])
  have cU : ∀ g ∈ U, value v 2 (U.erase g) ≤ v 2 y := by
    intro g hg
    exact c3 _ ((Finset.erase_subset _ _).trans us) (by rw [Finset.card_erase_of_mem hg,uc])
  have guard := mandatory_G_pays_anchored_head ctx gs tR tc.le (Or.inr rfl) rBelow aZ
    (fun r hr => (dMargin r hr).le)
  have ds : ScalarIsEFX v 3 U Z := by
    constructor
    · intro g hg
      have size : (U.erase g).card = 3 := by rw [Finset.card_erase_of_mem hg,uc]
      apply le_trans _ zp.le
      refine pure_equal_card_exchange_bound 3 G (U.erase g) (gs.gCard.trans size.symm) (v 3 t) ?_ ?_
      · intro a ha
        exact top t tR0 a (Finset.mem_sdiff.mp ha).1
      · intro a ha
        obtain ⟨u,n⟩ := Finset.mem_sdiff.mp ha
        rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase u) with e | e
        · rw [e]
        · exact (n e).elim
    · intro g hg
      exact (guard.2 g hg).trans du
  have bank := mandatory_D_two_pad_complete_stock ctx gs tR0 tails
  by_cases cZ : ∀ g ∈ Z, value v 2 (Z.erase g) ≤ v 2 y
  · exact lower_cap_high_B_two_bare_D_cut ctx U Z bank ds aU guard.1 cU cZ
  push Not at cZ
  obtain ⟨r,hr,debt⟩ := cZ
  obtain ⟨a,b,nab,pair⟩ := Finset.card_eq_two.mp tc
  have aa : a ∈ T := by simp [pair]
  have bb : b ∈ T := by simp [pair]
  have al := gs.rSub (tR aa)
  have bl := gs.rSub (tR bb)
  have aNot : a ∉ G := fun h => Finset.disjoint_left.mp gs.dis h (tR aa)
  have bNot : b ∉ G := fun h => Finset.disjoint_left.mp gs.dis h (tR bb)
  have pEq : (((threeTails x y z).erase a).erase b) = U := by
    symm
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro g hg
      have ga : g ≠ a := by
        intro e
        subst g
        exact (Finset.mem_insert.mp hg).elim (fun ex => nt (ex ▸ aa)) aNot
      have gb : g ≠ b := by
        intro e
        subst g
        exact (Finset.mem_insert.mp hg).elim (fun ex => nt (ex ▸ bb)) bNot
      exact Finset.mem_erase.mpr ⟨gb,Finset.mem_erase.mpr ⟨ga,us hg⟩⟩
    · have inA : b ∈ (threeTails x y z).erase a := Finset.mem_erase.mpr ⟨nab.symm,bl⟩
      rw [Finset.card_erase_of_mem inA,Finset.card_erase_of_mem al,threeTails_card x y z ctx.xy ctx.xz ctx.yz,uc]
  have zEq : insert b ({z,a} : Finset Good) = Z := by
    ext d
    simp [Z,pair,or_comm,or_left_comm,or_assoc]
  have md : v 3 z + v 3 a < value v 3 U := (dMargin a (tR aa)).trans_le du
  have bank0 : Complete (![({x} : Finset Good),{y},((threeTails x y z).erase a).erase b,insert b {z,a}] :
    Agent → Finset Good) := by rw [pEq,zEq]; exact bank
  have lb : b ∈ (threeTails x y z).erase a := Finset.mem_erase.mpr ⟨nab.symm,bl⟩
  refine mandatory_D_mixed_C_head_spend (r := r) ctx al lb b3 ?_ ?_ ?_ ?_ ?_ bank0
  · rw [pEq]; exact cU
  · rw [pEq]; exact aU
  · rw [pEq]; exact md
  · rw [zEq]; exact hr
  · rw [zEq]; exact debt

end EFXFourThird
