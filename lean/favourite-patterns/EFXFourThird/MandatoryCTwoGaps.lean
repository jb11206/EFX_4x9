import EFXFourThird.MandatoryAnchorCases

/-! Exact C-paid G exit in the strict two-gap case. The D anchor is
padded by two actual R labels and physical x remains bare. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 2600000 in
theorem mandatory_C_paid_at_two_strict_gaps
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    {G R : Finset Good} (gs : MandatoryGStocks x y z G R)
    (gCaps : ∀ i (h : Good), h ∈ G → value v i (G.erase h) ≤ v i z)
    (rBelow : ∀ (i : Agent) (W : Finset Good), W ⊆ R → value v i W ≤ v i z)
    (aZ : ∀ t ∈ R, v 0 z + v 0 t ≤ v 0 x)
    (gapB : ∀ T : Finset Good, T ⊆ R → T.card = 2 → v 1 z + value v 1 T < v 1 y)
    (gapC : ∀ T : Finset Good, T ⊆ R → T.card = 2 → v 2 z + value v 2 T < v 2 y)
    (paidC : v 2 y ≤ value v 2 G) :
    HasCompleteEFX v := by
  obtain ⟨d,hd⟩ := Finset.card_pos.mp (show 0 < R.card by rw [gs.rCard]; decide)
  let S : Finset Good := {d}
  let T := R.erase d
  let Y := insert y S
  let Z := insert z T
  have tails : ScalarStock R S T := scalar_stock_single_erase hd
  have ny : y ∉ R := fun h => (threeTails_avoids (gs.rSub h)).2.1 rfl
  have nz : z ∉ R := fun h => (threeTails_avoids (gs.rSub h)).2.2 rfl
  have nzT : z ∉ T := fun h => nz (Finset.mem_of_mem_erase h)
  have ys : y ∉ S := fun h => ny (tails.left_subset h)
  have tc : T.card = 2 := by change (R.erase d).card = 2; rw [Finset.card_erase_of_mem hd,gs.rCard]
  have yc : Y.card = 2 := by change (insert y S).card = 2; rw [Finset.card_insert_of_notMem ys]; simp [S]
  have stock0 := mandatory_G_bare_x_stock ctx gs (mandatory_anchored_cut_stock ctx.yz ny nz tails)
  let X : Agent → Finset Good := ![{x},Y,G,Z]
  have stock : Complete X := by
    refine shifted_hall_strong_D_permute stock0 (Equiv.swap (2 : Agent) 3) ?_
    intro i; fin_cases i <;> rfl
  have bFloor : v 1 y ≤ value v 1 Y :=
    atom_le_whole_of_member ctx.nonnegative 1 _ (Finset.mem_insert_self _ _)
  have dFloor : v 3 z ≤ value v 3 Z :=
    atom_le_whole_of_member ctx.nonnegative 3 _ (Finset.mem_insert_self _ _)
  have ba : value v 1 Z ≤ value v 1 Y := by
    change value v 1 (insert z T) ≤ value v 1 Y
    rw [value_insert v 1 z _ nzT]
    exact (gapB T tails.right_subset tc).le.trans bFloor
  have ca : value v 2 Z ≤ value v 2 G := by
    change value v 2 (insert z T) ≤ value v 2 G
    rw [value_insert v 2 z _ nzT]
    exact (gapC T tails.right_subset tc).le.trans paidC
  have za : ∀ g ∈ Z, value v 0 (Z.erase g) ≤ v 0 x :=
    literal_insert_pair_heads 0 T z _ tc nzT
      ((rBelow 0 T tails.right_subset).trans (show v 0 z ≤ v 0 x from ctx.favorites 0 z))
      (fun r hr => aZ r (tails.right_subset hr))
  refine ⟨X,stock,?_⟩
  intro i j g hg
  fin_cases j
  · have e : g = x := by simpa [X] using hg
    subst g
    simpa [X,value] using value_nonnegative v ctx.nonnegative i (X i)
  · change g ∈ Y at hg
    fin_cases i
    · simpa [X,value] using small_bundle_head_le_favorite v ctx.nonnegative 0 x (ctx.favorites 0) Y yc.le g hg
    · exact value_erase_le v ctx.nonnegative 1 Y g hg
    · exact (small_bundle_head_le_favorite v ctx.nonnegative 2 y (ctx.favorites 2) Y yc.le g hg).trans paidC
    · exact (small_bundle_head_le_favorite v ctx.nonnegative 3 z (ctx.favorites 3) Y yc.le g hg).trans dFloor
  · change g ∈ G at hg
    fin_cases i
    · simpa [X,value] using (gCaps 0 g hg).trans (show v 0 z ≤ v 0 x from ctx.favorites 0 z)
    · exact (gCaps 1 g hg).trans (ctx.anchor_order.trans bFloor)
    · exact value_erase_le v ctx.nonnegative 2 G g hg
    · exact (gCaps 3 g hg).trans dFloor
  · change g ∈ Z at hg
    fin_cases i
    · simpa [X,value] using za g hg
    · exact (value_erase_le v ctx.nonnegative 1 Z g hg).trans ba
    · exact (value_erase_le v ctx.nonnegative 2 Z g hg).trans ca
    · exact value_erase_le v ctx.nonnegative 3 Z g hg

end EFXFourThird
