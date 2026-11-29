import EFXFourThird.WeakBMandatoryLowDQuartet

/-! Complete low-D weak mandatory-native sector. The C-paid G trial
promotes a true mixed C head and keeps actual D greatest R pad. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

set_option maxHeartbeats 3700000 in
theorem weak_mandatory_low_D_price_complete
    {v : Valuation} {x y z q m n d : Good} (ctx : OrientedThreeAnchors v x y z)
    (gs : MandatoryGStocks x y z ({q,m,n} : Finset Good) (threeTails x y z \ {q,m,n}))
    (dR : d ∈ (threeTails x y z \ {q,m,n}))
    (dMax : ∀ t ∈ (threeTails x y z \ {q,m,n}), v 3 t ≤ v 3 d)
    (below : ∀ (i : Agent) (H : Finset Good), H ⊆ threeTails x y z →
      (q ∉ H ∨ m ∉ H ∨ n ∉ H) → value v i H < v i z)
    (aG : value v 0 ({q,m,n} : Finset Good) ≤ v 0 x)
    (bG : v 1 y ≤ value v 1 ({q,m,n} : Finset Good))
    (dG : value v 3 ({q,m,n} : Finset Good) ≤ v 3 z + v 3 d) :
    HasCompleteEFX v := by
  let G : Finset Good := {q,m,n}
  let R := threeTails x y z \ G
  have gCaps := mandatory_G_physical_head_caps gs.gSub below
  by_cases cLow : value v 2 G ≤ v 2 y
  · obtain ⟨u,w,hu,hw,nu,nw,nuw⟩ := mandatory_pick_two_other_pads gs.rCard dR
    exact weak_mandatory_B_paid_pure_quartet ctx gs dR hu hw nu.symm nw.symm nuw
      below aG bG (cLow.trans (le_add_of_nonneg_right (ctx.nonnegative 2 u))) dG
  have cFloor : v 2 y ≤ value v 2 G := (lt_of_not_ge cLow).le
  by_cases yCharge : ∃ r ∈ R, v 0 x < v 0 y + v 0 r ∨ v 1 x < v 1 y + v 1 r
  · obtain ⟨r,hr,pay⟩ := yCharge
    exact mandatory_paid_G_charged_y ctx gs gCaps hr cFloor pay
  let T := R.erase d
  let Y := insert y T
  let Z := ({z,d} : Finset Good)
  have tc : T.card = 2 := by change (R.erase d).card = 2; rw [Finset.card_erase_of_mem dR,gs.rCard]
  have tR : T ⊆ R := Finset.erase_subset _ _
  by_cases cMix : ∀ u ∈ T, v 2 y + v 2 u ≤ value v 2 G
  swap
  · push Not at cMix
    obtain ⟨u,hu,cp⟩ := cMix
    have oc : (T.erase u).card = 1 := by rw [Finset.card_erase_of_mem hu,tc]
    obtain ⟨w,he⟩ := Finset.card_eq_one.mp oc
    have ww : w ∈ T.erase u := by simp [he]
    have hm := Finset.mem_of_mem_erase ww
    exact weak_mandatory_B_paid_pure_quartet ctx gs dR (tR hu) (tR hm)
      (Finset.mem_erase.mp hu).1.symm (Finset.mem_erase.mp hm).1.symm
      (Finset.mem_erase.mp ww).1.symm below aG bG cp.le dG
  have sub : ∀ i, value v i T ≤ v i z := fun i =>
    (mandatory_R_whole_below_z below i T tR).le
  have nrY : y ∉ R := fun h => (threeTails_avoids (gs.rSub h)).2.1 rfl
  have nrZ : z ∉ R := fun h => (threeTails_avoids (gs.rSub h)).2.2 rfl
  have ntY : y ∉ T := fun h => nrY (tR h)
  have znd := (threeTails_avoids (gs.rSub dR)).2.2.symm
  have zc : Z.card = 2 := by simp [Z,Finset.card_insert_of_notMem,znd]
  have dv : value v 3 Z = v 3 z + v 3 d := value_physical_pair v 3 znd
  have df : v 3 z ≤ value v 3 Z :=
    atom_le_whole_of_member ctx.nonnegative 3 Z (Finset.mem_insert_self _ _)
  have aY : ∀ g ∈ Y, value v 0 (Y.erase g) ≤ v 0 x := by
    refine literal_insert_pair_heads 0 T y _ tc ntY ((sub 0).trans (ctx.favorites 0 z)) ?_
    intro u hu
    by_contra! h
    exact yCharge ⟨u,tR hu,Or.inl h⟩
  have cY : ∀ g ∈ Y, value v 2 (Y.erase g) ≤ value v 2 G :=
    literal_insert_pair_heads 2 T y _ tc ntY
      ((sub 2).trans ((show v 2 z ≤ v 2 y from ctx.favorites 2 z).trans cFloor)) cMix
  have dY : ∀ g ∈ Y, value v 3 (Y.erase g) ≤ value v 3 Z := by
    refine literal_insert_pair_heads 3 T y _ tc ntY ((sub 3).trans df) ?_
    intro u hu
    rw [dv]
    exact add_le_add (ctx.favorites 3 y) (dMax u (tR hu))
  have bFloor : v 1 y ≤ value v 1 Y :=
    atom_le_whole_of_member ctx.nonnegative 1 Y (Finset.mem_insert_self _ _)
  have tail : ScalarStock R T ({d} : Finset Good) := (scalar_stock_single_erase dR).symm
  have stock0 := mandatory_G_bare_x_stock ctx gs (mandatory_anchored_cut_stock ctx.yz nrY nrZ tail)
  let X : Agent → Finset Good := ![{x},Y,G,Z]
  have bank : Complete X := by
    refine shifted_hall_strong_D_permute stock0 (Equiv.swap (2 : Agent) 3) ?_
    intro i; fin_cases i <;> rfl
  refine ⟨X,bank,?_⟩
  intro i j g hg
  fin_cases j
  · have e : g = x := by simpa [X] using hg
    subst g; simpa [X,value] using value_nonnegative v ctx.nonnegative i (X i)
  · change g ∈ Y at hg
    fin_cases i
    · simpa [X,value] using aY g hg
    · exact value_erase_le v ctx.nonnegative 1 Y g hg
    · exact cY g hg
    · exact dY g hg
  · change g ∈ G at hg
    fin_cases i
    · simpa [X,value] using (gCaps 0 g hg).trans (show v 0 z ≤ v 0 x from ctx.favorites 0 z)
    · exact (gCaps 1 g hg).trans (ctx.anchor_order.trans bFloor)
    · exact value_erase_le v ctx.nonnegative 2 G g hg
    · exact (gCaps 3 g hg).trans df
  · change g ∈ Z at hg
    fin_cases i
    · simpa [X,value] using small_bundle_head_le_favorite v ctx.nonnegative 0 x (ctx.favorites 0) Z zc.le g hg
    · apply literal_small_packet_head_from_atom_caps ctx.nonnegative 1 Z _ zc.le
        (value_nonnegative v ctx.nonnegative 1 Y) ?_ g hg
      intro u hu
      rcases Finset.mem_insert.mp hu with e | e
      · rw [e]; exact ctx.anchor_order.trans bFloor
      · rw [Finset.mem_singleton.mp e]; exact (ctx.pure_ceiling d (gs.rSub dR)).trans bFloor
    · exact (small_bundle_head_le_favorite v ctx.nonnegative 2 y (ctx.favorites 2) Z zc.le g hg).trans cFloor
    · exact value_erase_le v ctx.nonnegative 3 Z g hg

end EFXFourThird
