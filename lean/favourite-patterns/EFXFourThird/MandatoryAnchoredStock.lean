import EFXFourThird.MandatoryGStocks

/-! Anchored literal cuts around the three-mandatory pure block. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem mandatory_R_whole_below_z
    {v : Valuation} {x y z q m n : Good}
    (below : ∀ (i : Agent) (H : Finset Good), H ⊆ threeTails x y z →
      (q ∉ H ∨ m ∉ H ∨ n ∉ H) → value v i H < v i z)
    (i : Agent) (T : Finset Good) (s : T ⊆ threeTails x y z \ {q,m,n}) :
    value v i T < v i z := by
  refine below i T (s.trans Finset.sdiff_subset) (Or.inl ?_)
  intro h
  exact (Finset.mem_sdiff.mp (s h)).2 (Finset.mem_insert_self _ _)

theorem mandatory_literal_anchor_guards
    {v : Valuation} (i : Agent) (w : Good) (T : Finset Good) (r : ℝ)
    (wn : w ∉ T) (tc : T.card ≤ 2)
    (nn : Nonnegative v) (rn : 0 ≤ r)
    (atW : v i w ≤ r) (atoms : ∀ a ∈ T, v i a ≤ r)
    (raw : value v i T ≤ r) (mix : ∀ a ∈ T, v i w + v i a ≤ r) :
    ∀ g ∈ insert w T, value v i ((insert w T).erase g) ≤ r := by
  by_cases ht : T.card = 2
  · exact literal_insert_pair_heads i T w r ht wn raw mix
  have card : (insert w T).card ≤ 2 := by
    rw [Finset.card_insert_of_notMem wn]
    omega
  apply literal_small_packet_head_from_atom_caps nn i (insert w T) r card rn
  intro a ha
  rcases Finset.mem_insert.mp ha with eq | ha
  · rw [eq]; exact atW
  · exact atoms a ha

theorem mandatory_anchored_cut_stock
    {y z : Good} (yz : y ≠ z) {R S T : Finset Good} (yr : y ∉ R) (zr : z ∉ R)
    (tails : ScalarStock R S T) :
    ScalarStock (insert y (insert z R)) (insert y S) (insert z T) := by
  have noYs : y ∉ S := fun h => yr (tails.left_subset h)
  have noYt : y ∉ T := fun h => yr (tails.right_subset h)
  have noZs : z ∉ S := fun h => zr (tails.left_subset h)
  refine ⟨?_,?_⟩
  · simp [Finset.disjoint_insert_left,Finset.disjoint_insert_right,yz.symm,noYt,noZs,tails.disjoint]
  · ext a
    rw [Finset.mem_union]
    simp only [Finset.mem_insert]
    have e : a ∈ S ∨ a ∈ T ↔ a ∈ R := by rw [← Finset.mem_union,tails.union_eq]
    tauto

theorem scalar_stock_single_erase {R : Finset Good} {r : Good} (hr : r ∈ R) :
    ScalarStock R ({r} : Finset Good) (R.erase r) := by
  refine ⟨Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _),?_⟩
  rw [Finset.singleton_union,Finset.insert_erase hr]

theorem mandatory_C_chooser_B_scalar_finish
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    {G R S T : Finset Good} (gs : MandatoryGStocks x y z G R)
    (tails : ScalarStock R S T)
    (bSc : ScalarIsEFX v 1 (insert y S) (insert z T))
    (aY : ∀ g ∈ insert y S, value v 0 ((insert y S).erase g) ≤ v 0 x)
    (aZ : ∀ g ∈ insert z T, value v 0 ((insert z T).erase g) ≤ v 0 x)
    (dY : ∀ g ∈ insert y S, value v 3 ((insert y S).erase g) ≤ value v 3 G)
    (dZ : ∀ g ∈ insert z T, value v 3 ((insert z T).erase g) ≤ value v 3 G)
    (gCaps : ∀ i (h : Good), h ∈ G → value v i (G.erase h) ≤ v i z) :
    HasCompleteEFX v := by
  have ny : y ∉ R := fun h => (threeTails_avoids (gs.rSub h)).2.1 rfl
  have nz : z ∉ R := fun h => (threeTails_avoids (gs.rSub h)).2.2 rfl
  let Y := insert y S
  let Z := insert z T
  have stock : ScalarStock (insert y (insert z R)) Y Z :=
    mandatory_anchored_cut_stock ctx.yz ny nz tails
  have cbY : v 2 z ≤ value v 2 Y :=
    (show v 2 z ≤ v 2 y from ctx.favorites 2 z).trans
      (atom_le_whole_of_member ctx.nonnegative 2 Y (Finset.mem_insert_self _ _))
  have zbY : v 1 z ≤ value v 1 Y := ctx.anchor_order.trans
    (atom_le_whole_of_member ctx.nonnegative 1 Y (Finset.mem_insert_self _ _))
  have cbZ : v 2 z ≤ value v 2 Z :=
    atom_le_whole_of_member ctx.nonnegative 2 Z (Finset.mem_insert_self _ _)
  have zbZ : v 1 z ≤ value v 1 Z :=
    atom_le_whole_of_member ctx.nonnegative 1 Z (Finset.mem_insert_self _ _)
  by_cases take : value v 2 Y ≤ value v 2 Z
  · exact mandatory_bare_x_cut_literal_finish ctx gs stock (fun W h => by
      rcases h with e | e
      · rw [e]; exact aY
      · rw [e]; exact aZ) (fun W h => by
      rcases h with e | e
      · rw [e]; exact dY
      · rw [e]; exact dZ)
      gCaps zbY cbZ bSc.2 (fun g hg => (value_erase_le v ctx.nonnegative 2 Y g hg).trans take)
  exact mandatory_bare_x_cut_literal_finish ctx gs stock.symm (fun W h => by
    rcases h with e | e
    · rw [e]; exact aZ
    · rw [e]; exact aY) (fun W h => by
    rcases h with e | e
    · rw [e]; exact dZ
    · rw [e]; exact dY)
    gCaps zbZ cbY bSc.1 (fun g hg => (value_erase_le v ctx.nonnegative 2 Z g hg).trans
      (le_of_lt (lt_of_not_ge take)))

end EFXFourThird
