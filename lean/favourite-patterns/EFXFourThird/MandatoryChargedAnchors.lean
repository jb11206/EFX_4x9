import EFXFourThird.MandatoryCTwoGaps

/-! The paid shared y/r or z/r transfer with G at the detached row
whose physical favorite is spent. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem mandatory_stock_of_three_distinct_pad_roles
    {v : Valuation} {x y z a b c : Good} (ctx : OrientedThreeAnchors v x y z)
    {G R : Finset Good} (gs : MandatoryGStocks x y z G R)
    (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
    (nab : a ≠ b) (nac : a ≠ c) (nbc : b ≠ c) :
    Complete (![G,{x,a},{y,b},{z,c}] : Agent → Finset Good) := by
  let Y := ({y,b} : Finset Good)
  let W := insert z ({a,c} : Finset Good)
  have bSub : ({a,c} : Finset Good) ⊆ R.erase b :=
    Finset.insert_subset (Finset.mem_erase.mpr ⟨nab,ha⟩)
      (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨nbc.symm,hc⟩))
  have eq : R.erase b = ({a,c} : Finset Good) := by
    symm
    refine Finset.eq_of_subset_of_card_le bSub ?_
    rw [Finset.card_erase_of_mem hb,gs.rCard]
    simp [Finset.card_insert_of_notMem,nac]
  have tails : ScalarStock R ({b} : Finset Good) {a,c} := by
    rw [← eq]
    exact scalar_stock_single_erase hb
  have ny : y ∉ R := fun h => (threeTails_avoids (gs.rSub h)).2.1 rfl
  have nz : z ∉ R := fun h => (threeTails_avoids (gs.rSub h)).2.2 rfl
  have old : Complete (![({x} : Finset Good),Y,W,G] : Agent → Finset Good) :=
    mandatory_G_bare_x_stock ctx gs (mandatory_anchored_cut_stock ctx.yz ny nz tails)
  have old' : Complete (![({x} : Finset Good),W,Y,G] : Agent → Finset Good) := by
    refine shifted_hall_strong_D_permute old (Equiv.swap (1 : Agent) 2) ?_
    intro i; fin_cases i <;> rfl
  have aW : a ∈ W := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have nx : x ∉ W := by
    have ax := (threeTails_avoids (gs.rSub ha)).1
    have cx := (threeTails_avoids (gs.rSub hc)).1
    simp [W,ctx.xz,ax.symm,cx.symm]
  have oldStock : ScalarStock (insert x W) ({x} : Finset Good) W :=
    ⟨Finset.disjoint_singleton_left.mpr nx,by simp⟩
  have cropped : W.erase a = ({z,c} : Finset Good) := by
    have az := (threeTails_avoids (gs.rSub ha)).2.2
    change (insert z ({a,c} : Finset Good)).erase a = {z,c}
    rw [Finset.erase_insert_of_ne az.symm,Finset.erase_insert (by simpa using nac)]
  have newStock : ScalarStock (insert x W) ({x,a} : Finset Good) {z,c} := by
    have new := oldStock.transfer aW
    rw [cropped,show insert a ({x} : Finset Good) = {x,a} from Finset.pair_comm a x] at new
    exact new
  have mid := complete_recut_first_two old' oldStock newStock
  let e := (Equiv.swap (0 : Agent) 3).trans (Equiv.swap (0 : Agent) 1)
  refine shifted_hall_strong_D_permute mid e ?_
  intro i; fin_cases i <;> rfl

theorem mandatory_pick_two_other_pads {R : Finset Good} {r : Good}
    (rc : R.card = 3) (hr : r ∈ R) :
    ∃ a b : Good, a ∈ R ∧ b ∈ R ∧ a ≠ r ∧ b ≠ r ∧ a ≠ b := by
  have rest : (R.erase r).card = 2 := by rw [Finset.card_erase_of_mem hr,rc]
  obtain ⟨a,b,nab,h⟩ := Finset.card_eq_two.mp rest
  have aRest : a ∈ R.erase r := by simp [h]
  have bRest : b ∈ R.erase r := by simp [h]
  exact ⟨a,b,Finset.mem_of_mem_erase aRest,Finset.mem_of_mem_erase bRest,
    (Finset.mem_erase.mp aRest).1,(Finset.mem_erase.mp bRest).1,nab⟩

set_option maxHeartbeats 3000000 in
theorem mandatory_paid_G_charged_y
    {v : Valuation} {x y z r : Good} (ctx : OrientedThreeAnchors v x y z)
    {G R : Finset Good} (gs : MandatoryGStocks x y z G R)
    (gCaps : ∀ i (h : Good), h ∈ G → value v i (G.erase h) ≤ v i z)
    (hr : r ∈ R) (cf : v 2 y ≤ value v 2 G)
    (charged : v 0 x < v 0 y + v 0 r ∨ v 1 x < v 1 y + v 1 r) :
    HasCompleteEFX v := by
  obtain ⟨a,b,ha,hb,an,bn,nab⟩ := mandatory_pick_two_other_pads gs.rCard hr
  let P := ({x,a} : Finset Good)
  let Y := ({y,r} : Finset Good)
  let Z := ({z,b} : Finset Good)
  have px := (threeTails_avoids (gs.rSub ha)).1.symm
  have yy := (threeTails_avoids (gs.rSub hr)).2.1.symm
  have zz := (threeTails_avoids (gs.rSub hb)).2.2.symm
  have pc : P.card = 2 := by simp [P,Finset.card_insert_of_notMem,px]
  have yc : Y.card = 2 := by simp [Y,Finset.card_insert_of_notMem,yy]
  have zc : Z.card = 2 := by simp [Z,Finset.card_insert_of_notMem,zz]
  have pf (i : Agent) : v i x ≤ value v i P :=
    atom_le_whole_of_member ctx.nonnegative i P (Finset.mem_insert_self _ _)
  have zf : v 3 z ≤ value v 3 Z :=
    atom_le_whole_of_member ctx.nonnegative 3 Z (Finset.mem_insert_self _ _)
  have orig := mandatory_stock_of_three_distinct_pad_roles ctx gs ha hr hb an nab bn.symm
  rcases charged with pay | pay
  · let X : Agent → Finset Good := ![Y,P,G,Z]
    have stk : Complete X := by
      refine shifted_hall_strong_D_permute orig (Equiv.swap (0 : Agent) 2) ?_
      intro i; fin_cases i <;> rfl
    have af : v 0 x ≤ value v 0 Y := by rw [show value v 0 Y = _ from value_physical_pair v 0 yy]; exact pay.le
    refine finish_native_one_wide ctx.nonnegative ctx.favorites X stk 2 ?_ ?_ ?_
    · intro i ni; fin_cases i
      · exact yc.le
      · exact pc.le
      · exact (ni rfl).elim
      · exact zc.le
    · intro i; fin_cases i
      · exact af
      · exact pf 1
      · exact cf
      · exact zf
    · intro i ni g hg
      fin_cases i
      · exact (gCaps 0 g hg).trans ((show v 0 z ≤ v 0 x from ctx.favorites 0 z).trans af)
      · exact (gCaps 1 g hg).trans ((show v 1 z ≤ v 1 x from ctx.favorites 1 z).trans (pf 1))
      · exact (ni rfl).elim
      · exact (gCaps 3 g hg).trans zf
  · let X : Agent → Finset Good := ![P,Y,G,Z]
    have stk : Complete X := by
      let e := (Equiv.swap (0 : Agent) 1).trans (Equiv.swap (0 : Agent) 2)
      refine shifted_hall_strong_D_permute orig e ?_
      intro i; fin_cases i <;> rfl
    have bf : v 1 x ≤ value v 1 Y := by rw [show value v 1 Y = _ from value_physical_pair v 1 yy]; exact pay.le
    refine finish_native_one_wide ctx.nonnegative ctx.favorites X stk 2 ?_ ?_ ?_
    · intro i ni; fin_cases i
      · exact pc.le
      · exact yc.le
      · exact (ni rfl).elim
      · exact zc.le
    · intro i; fin_cases i
      · exact pf 0
      · exact bf
      · exact cf
      · exact zf
    · intro i ni g hg
      fin_cases i
      · exact (gCaps 0 g hg).trans ((show v 0 z ≤ v 0 x from ctx.favorites 0 z).trans (pf 0))
      · exact (gCaps 1 g hg).trans ((show v 1 z ≤ v 1 x from ctx.favorites 1 z).trans bf)
      · exact (ni rfl).elim
      · exact (gCaps 3 g hg).trans zf

set_option maxHeartbeats 3000000 in
theorem mandatory_paid_G_charged_z
    {v : Valuation} {x y z r : Good} (ctx : OrientedThreeAnchors v x y z)
    {G R : Finset Good} (gs : MandatoryGStocks x y z G R)
    (gCaps : ∀ i (h : Good), h ∈ G → value v i (G.erase h) ≤ v i z)
    (hr : r ∈ R) (df : v 3 z ≤ value v 3 G)
    (charged : v 0 x < v 0 z + v 0 r ∨ v 1 x < v 1 z + v 1 r) :
    HasCompleteEFX v := by
  obtain ⟨a,b,ha,hb,an,bn,nab⟩ := mandatory_pick_two_other_pads gs.rCard hr
  let P := ({x,a} : Finset Good)
  let Y := ({y,b} : Finset Good)
  let Z := ({z,r} : Finset Good)
  have px := (threeTails_avoids (gs.rSub ha)).1.symm
  have yy := (threeTails_avoids (gs.rSub hb)).2.1.symm
  have zz := (threeTails_avoids (gs.rSub hr)).2.2.symm
  have pc : P.card = 2 := by simp [P,Finset.card_insert_of_notMem,px]
  have yc : Y.card = 2 := by simp [Y,Finset.card_insert_of_notMem,yy]
  have zc : Z.card = 2 := by simp [Z,Finset.card_insert_of_notMem,zz]
  have pf (i : Agent) : v i x ≤ value v i P :=
    atom_le_whole_of_member ctx.nonnegative i P (Finset.mem_insert_self _ _)
  have yf : v 2 y ≤ value v 2 Y :=
    atom_le_whole_of_member ctx.nonnegative 2 Y (Finset.mem_insert_self _ _)
  have orig := mandatory_stock_of_three_distinct_pad_roles ctx gs ha hb hr nab an bn
  rcases charged with pay | pay
  · let X : Agent → Finset Good := ![Z,P,Y,G]
    have stk : Complete X := by
      refine shifted_hall_strong_D_permute orig (Equiv.swap (0 : Agent) 3) ?_
      intro i; fin_cases i <;> rfl
    have af : v 0 x ≤ value v 0 Z := by rw [show value v 0 Z = _ from value_physical_pair v 0 zz]; exact pay.le
    refine finish_native_one_wide ctx.nonnegative ctx.favorites X stk 3 ?_ ?_ ?_
    · intro i ni; fin_cases i
      · exact zc.le
      · exact pc.le
      · exact yc.le
      · exact (ni rfl).elim
    · intro i; fin_cases i
      · exact af
      · exact pf 1
      · exact yf
      · exact df
    · intro i ni g hg
      fin_cases i
      · exact (gCaps 0 g hg).trans ((show v 0 z ≤ v 0 x from ctx.favorites 0 z).trans af)
      · exact (gCaps 1 g hg).trans ((show v 1 z ≤ v 1 x from ctx.favorites 1 z).trans (pf 1))
      · exact (gCaps 2 g hg).trans ((show v 2 z ≤ v 2 y from ctx.favorites 2 z).trans yf)
      · exact (ni rfl).elim
  · let X : Agent → Finset Good := ![P,Z,Y,G]
    have stk : Complete X := by
      let e := (Equiv.swap (0 : Agent) 1).trans (Equiv.swap (0 : Agent) 3)
      refine shifted_hall_strong_D_permute orig e ?_
      intro i; fin_cases i <;> rfl
    have bf : v 1 x ≤ value v 1 Z := by rw [show value v 1 Z = _ from value_physical_pair v 1 zz]; exact pay.le
    refine finish_native_one_wide ctx.nonnegative ctx.favorites X stk 3 ?_ ?_ ?_
    · intro i ni; fin_cases i
      · exact pc.le
      · exact zc.le
      · exact yc.le
      · exact (ni rfl).elim
    · intro i; fin_cases i
      · exact pf 0
      · exact bf
      · exact yf
      · exact df
    · intro i ni g hg
      fin_cases i
      · exact (gCaps 0 g hg).trans ((show v 0 z ≤ v 0 x from ctx.favorites 0 z).trans (pf 0))
      · exact (gCaps 1 g hg).trans ((show v 1 z ≤ v 1 x from ctx.favorites 1 z).trans bf)
      · exact (gCaps 2 g hg).trans ((show v 2 z ≤ v 2 y from ctx.favorites 2 z).trans yf)
      · exact (ni rfl).elim

end EFXFourThird
