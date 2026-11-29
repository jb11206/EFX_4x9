import EFXFourThird.MandatoryDModerateComplete

/-! Strong-D two empty T-sets: the exact old z-quartet and its
literal mixed A-head spend, still respecting the three mandatory labels. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem mandatory_D_strong_cap_z_quartet
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    {G R : Finset Good} (gs : MandatoryGStocks x y z G R)
    (below : ∀ (i : Agent) (T : Finset Good), T ⊆ R → value v i T ≤ v i z)
    (dFloor : v 3 z ≤ value v 3 G)
    (strong : ∀ T : Finset Good, T ⊆ R → T.card = 2 → v 3 z + value v 3 T ≤ value v 3 G) :
    ∀ g ∈ insert z R, value v 3 ((insert z R).erase g) ≤ value v 3 G := by
  intro g hg
  have nz : z ∉ R := fun h => (threeTails_avoids (gs.rSub h)).2.2 rfl
  rcases Finset.mem_insert.mp hg with e | eg
  · subst g; rw [Finset.erase_insert nz]
    exact (below 3 R Finset.Subset.rfl).trans dFloor
  have gn : g ≠ z := fun e => nz (e ▸ eg)
  have hn : z ∉ R.erase g := fun h => nz (Finset.mem_of_mem_erase h)
  have rc : (R.erase g).card = 2 := by rw [Finset.card_erase_of_mem eg,gs.rCard]
  rw [Finset.erase_insert_of_ne gn.symm,value_insert v 3 z _ hn]
  exact strong _ (Finset.erase_subset _ _) rc

theorem mandatory_gap_z_quartet_heads
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    {G R : Finset Good} (gs : MandatoryGStocks x y z G R)
    (i : Agent) (rPoll : ∀ (T : Finset Good), T ⊆ R → value v i T ≤ v i z)
    (zy : v i z ≤ v i y)
    (gap : ∀ T : Finset Good, T ⊆ R → T.card = 2 → v i z + value v i T < v i y) :
    ∀ g ∈ insert z R, value v i ((insert z R).erase g) ≤ v i y := by
  intro g hg
  have nz : z ∉ R := fun h => (threeTails_avoids (gs.rSub h)).2.2 rfl
  rcases Finset.mem_insert.mp hg with e | eg
  · subst g; rw [Finset.erase_insert nz]
    exact (rPoll R Finset.Subset.rfl).trans zy
  have gn : g ≠ z := fun e => nz (e ▸ eg)
  have hn : z ∉ R.erase g := fun h => nz (Finset.mem_of_mem_erase h)
  have rc : (R.erase g).card = 2 := by rw [Finset.card_erase_of_mem eg,gs.rCard]
  rw [Finset.erase_insert_of_ne gn.symm,value_insert v i z _ hn]
  exact (gap _ (Finset.erase_subset _ _) rc).le

set_option maxHeartbeats 3600000 in
theorem mandatory_D_strong_two_empty_gap_complete
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    {G R : Finset Good} (gs : MandatoryGStocks x y z G R)
    (gCaps : ∀ i (h : Good), h ∈ G → value v i (G.erase h) ≤ v i z)
    (below : ∀ (i : Agent) (T : Finset Good), T ⊆ R → value v i T ≤ v i z)
    (dFloor : v 3 z ≤ value v 3 G)
    (strong : ∀ T : Finset Good, T ⊆ R → T.card = 2 → v 3 z + value v 3 T ≤ value v 3 G)
    (gapB : ∀ T : Finset Good, T ⊆ R → T.card = 2 → v 1 z + value v 1 T < v 1 y)
    (gapC : ∀ T : Finset Good, T ⊆ R → T.card = 2 → v 2 z + value v 2 T < v 2 y)
    (bNoZ : ∀ t ∈ R, v 1 z + v 1 t ≤ v 1 x) :
    HasCompleteEFX v := by
  let Z := insert z R
  have nrY : y ∉ R := fun h => (threeTails_avoids (gs.rSub h)).2.1 rfl
  have nrZ : z ∉ R := fun h => (threeTails_avoids (gs.rSub h)).2.2 rfl
  have tails : ScalarStock R (∅ : Finset Good) R := ⟨by simp,by simp⟩
  have old0 := mandatory_G_bare_x_stock ctx gs (mandatory_anchored_cut_stock ctx.yz nrY nrZ tails)
  have old : Complete (![({x} : Finset Good),Z,{y},G] : Agent → Finset Good) := by
    have start : Complete (![({x} : Finset Good),{y},Z,G] : Agent → Finset Good) := old0
    refine shifted_hall_strong_D_permute start (Equiv.swap (1 : Agent) 2) ?_
    intro i; fin_cases i <;> rfl
  have cGuard := mandatory_gap_z_quartet_heads ctx gs 2 (below 2)
    (show v 2 z ≤ v 2 y from ctx.favorites 2 z) gapC
  have dGuard := mandatory_D_strong_cap_z_quartet ctx gs below dFloor strong
  by_cases aGuard : ∀ g ∈ Z, value v 0 (Z.erase g) ≤ v 0 x
  · let X : Agent → Finset Good := ![{x},Z,{y},G]
    have bFloor : v 1 z ≤ value v 1 Z :=
      atom_le_whole_of_member ctx.nonnegative 1 _ (Finset.mem_insert_self _ _)
    refine ⟨X,old,?_⟩
    intro i j g hg
    fin_cases j
    · have h : g = x := by simpa [X] using hg
      subst g
      simpa [X,value] using value_nonnegative v ctx.nonnegative i (X i)
    · change g ∈ Z at hg
      fin_cases i
      · simpa [X,value] using aGuard g hg
      · exact value_erase_le v ctx.nonnegative 1 Z g hg
      · simpa [X,value] using cGuard g hg
      · exact dGuard g hg
    · have h : g = y := by simpa [X] using hg
      subst g
      simpa [X,value] using value_nonnegative v ctx.nonnegative i (X i)
    · change g ∈ G at hg
      fin_cases i
      · simpa [X,value] using (gCaps 0 g hg).trans (show v 0 z ≤ v 0 x from ctx.favorites 0 z)
      · exact (gCaps 1 g hg).trans bFloor
      · simpa [X,value] using (gCaps 2 g hg).trans (show v 2 z ≤ v 2 y from ctx.favorites 2 z)
      · exact value_erase_le v ctx.nonnegative 3 G g hg
  push Not at aGuard
  obtain ⟨t,ht,debt⟩ := aGuard
  rcases Finset.mem_insert.mp ht with eq | ht
  · subst t
    change v 0 x < value v 0 ((insert z R).erase z) at debt
    rw [Finset.erase_insert nrZ] at debt
    exact (not_lt_of_ge ((below 0 R Finset.Subset.rfl).trans (show v 0 z ≤ v 0 x from ctx.favorites 0 z)) debt).elim
  let T := R.erase t
  let U := insert z T
  let B := ({x,t} : Finset Good)
  have nx := (threeTails_avoids (gs.rSub ht)).1
  have nz := (threeTails_avoids (gs.rSub ht)).2.2
  have tx : x ∉ Z := by
    have h : x ∉ R := fun hx => (threeTails_avoids (gs.rSub hx)).1 rfl
    simp [Z,ctx.xz,h]
  have uEq : Z.erase t = U := Finset.erase_insert_of_ne nz.symm
  have s0 : ScalarStock (insert x Z) ({x} : Finset Good) Z :=
    ⟨Finset.disjoint_singleton_left.mpr tx,by simp⟩
  have s1 : ScalarStock (insert x Z) B U := by
    have st := s0.transfer (Finset.mem_insert_of_mem ht)
    rw [uEq,show insert t ({x} : Finset Good) = B from Finset.pair_comm t x] at st
    exact st
  have mid := complete_recut_first_two old s0 s1
  let X : Agent → Finset Good := ![U,B,{y},G]
  have bank : Complete X := by
    refine shifted_hall_strong_D_permute mid (Equiv.swap (0 : Agent) 1) ?_
    intro i; fin_cases i <;> rfl
  have bc : B.card = 2 := by simp [B,Finset.card_insert_of_notMem,nx.symm]
  have af : v 0 x ≤ value v 0 U := by rw [← uEq]; exact debt.le
  have bf : v 1 x ≤ value v 1 B :=
    atom_le_whole_of_member ctx.nonnegative 1 _ (Finset.mem_insert_self _ _)
  have zs : z ∉ T := fun h => nrZ (Finset.mem_of_mem_erase h)
  have tc : T.card = 2 := by change (R.erase t).card = 2; rw [Finset.card_erase_of_mem ht,gs.rCard]
  have bU : ∀ g ∈ U, value v 1 (U.erase g) ≤ value v 1 B :=
    literal_insert_pair_heads 1 T z _ tc zs
      (((below 1 T (Finset.erase_subset _ _)).trans (show v 1 z ≤ v 1 x from ctx.favorites 1 z)).trans bf)
      (fun r hr => (bNoZ r (Finset.mem_of_mem_erase hr)).trans bf)
  refine finish_native_with_wide_tests ctx.nonnegative ctx.favorites X bank ?_ ?_
  · intro i; fin_cases i
    · exact af
    · exact bf
    · simp [X,value]
    · exact dFloor
  · intro i j neq wide g hg
    fin_cases j
    · change g ∈ U at hg
      fin_cases i
      · exact (neq rfl).elim
      · exact bU g hg
      · have cc : value v 2 U ≤ v 2 y := by rw [← uEq]; exact cGuard t (Finset.mem_insert_of_mem ht)
        simpa [X,value] using (value_erase_le v ctx.nonnegative 2 U g hg).trans cc
      · have dd : value v 3 U ≤ value v 3 G := by rw [← uEq]; exact dGuard t (Finset.mem_insert_of_mem ht)
        exact (value_erase_le v ctx.nonnegative 3 U g hg).trans dd
    · change 2 < B.card at wide
      rw [bc] at wide
      exact (lt_irrefl _ wide).elim
    · change 2 < ({y} : Finset Good).card at wide
      simp at wide
    · change g ∈ G at hg
      fin_cases i
      · exact (gCaps 0 g hg).trans ((show v 0 z ≤ v 0 x from ctx.favorites 0 z).trans af)
      · exact (gCaps 1 g hg).trans ((show v 1 z ≤ v 1 x from ctx.favorites 1 z).trans bf)
      · simpa [X,value] using (gCaps 2 g hg).trans (show v 2 z ≤ v 2 y from ctx.favorites 2 z)
      · exact (neq rfl).elim

end EFXFourThird
