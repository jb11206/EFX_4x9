import EFXFourThird.ShiftedHallComplete
import EFXFourThird.LowerCapGreatestPad

/-! The exact dual paid-quartet corollary of shifted Hall for the lower
pure-two cap. The no-C-paid branch uses the original physical A crop. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem shifted_hall_pure_quartet_omission
    {v : Valuation} {x y z q : Good} (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z) (T : Finset Good)
    (tSub : T ⊆ (threeTails x y z).erase q) (tc : T.card = 4) :
    ∃ p ∈ (threeTails x y z).erase q, ((threeTails x y z).erase q).erase p = T := by
  let M := (threeTails x y z).erase q
  have mc : M.card = 5 := by
    change ((threeTails x y z).erase q).card = 5
    rw [Finset.card_erase_of_mem qL,threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  have proper : ¬ M ⊆ T := by
    intro hm
    have h := Finset.card_le_card hm
    omega
  obtain ⟨p,pm,pt⟩ := Finset.not_subset.mp proper
  have hSub : T ⊆ M.erase p := by
    intro d hd
    exact Finset.mem_erase.mpr ⟨fun he => pt (he ▸ hd),tSub hd⟩
  have newC : (M.erase p).card = 4 := by rw [Finset.card_erase_of_mem pm,mc]
  exact ⟨p,pm,(Finset.eq_of_subset_of_card_le hSub (by rw [newC,tc])).symm⟩

set_option maxHeartbeats 2200000 in
theorem shifted_hall_unfunded_pure_quartet
    {v : Valuation} {x y z q : Good} (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z)
    (T : Finset Good) (tSub : T ⊆ (threeTails x y z).erase q) (tc : T.card = 4)
    (bPaid : v 1 y ≤ value v 1 T) (cLow : value v 2 T < v 2 y)
    (pureD : ∀ W : Finset Good, W ⊆ (threeTails x y z).erase q →
      W.card = 3 → value v 3 W ≤ v 3 z + v 3 q) :
    HasCompleteEFX v := by
  let M := (threeTails x y z).erase q
  obtain ⟨p,hp,eq⟩ := shifted_hall_pure_quartet_omission ctx qL T tSub tc
  let B : Finset Good := {y,p}
  let D : Finset Good := {z,q}
  have pL := Finset.mem_of_mem_erase hp
  have yM : y ∉ M :=
    fun hm => (threeTails_avoids (Finset.mem_of_mem_erase hm)).2.1 rfl
  have stock0 : ScalarStock (insert y M) ({y} : Finset Good) M :=
    ⟨Finset.disjoint_singleton_left.mpr yM,by simp⟩
  have stock : ScalarStock (insert y M) B T := by
    have fresh := stock0.transfer hp
    change ScalarStock (insert y M) ({p,y} : Finset Good) (M.erase p) at fresh
    have ee : M.erase p = T := eq
    rw [ee,show ({p,y} : Finset Good) = B from Finset.pair_comm p y] at fresh
    exact fresh
  have dt : ∀ g ∈ T, value v 3 (T.erase g) ≤ v 3 z + v 3 q := by
    intro g hg
    exact pureD _ ((Finset.erase_subset _ _).trans tSub) (by rw [Finset.card_erase_of_mem hg,tc])
  have byp := (threeTails_avoids pL).2.1.symm
  have zdq := (threeTails_avoids qL).2.2.symm
  have bCard : B.card = 2 := by simp [B,Finset.card_insert_of_notMem,byp]
  have dCard : D.card = 2 := by simp [D,Finset.card_insert_of_notMem,zdq]
  have cTot : value v 2 B = v 2 y + v 2 p := value_physical_pair v 2 byp
  have dTot : value v 3 D = v 3 z + v 3 q := value_physical_pair v 3 zdq
  have cFloor : v 2 y ≤ value v 2 B := by linarith [ctx.nonnegative 2 p]
  have dFloor : v 3 z ≤ value v 3 D := by linarith [ctx.nonnegative 3 q]
  by_cases a : ∀ g ∈ T, value v 0 (T.erase g) ≤ v 0 x
  · have hS := complete_padded_native_cut ctx.xy ctx.xz ctx.yz qL stock.symm
    have dAtoms : ∀ g ∈ D, v 1 g ≤ v 1 y := by
      intro g hg
      rcases Finset.mem_insert.mp hg with e | e
      · rw [e]; exact ctx.anchor_order
      · rw [Finset.mem_singleton.mp e]; exact ctx.pure_ceiling q qL
    refine shifted_hall_strong_D_fixed_owners ctx T B D hS bCard.le bPaid cFloor dFloor ?_
      a (small_bundle_head_le_favorite v ctx.nonnegative 0 x (ctx.favorites 0) D dCard.le)
      (fun g hg => (value_erase_le v ctx.nonnegative 2 T g hg).trans (cLow.le.trans cFloor))
      (fun g hg => (small_bundle_head_le_favorite v ctx.nonnegative 2 y (ctx.favorites 2) D dCard.le g hg).trans cFloor)
      (fun g hg => (dt g hg).trans (le_of_eq dTot.symm))
      (literal_small_packet_head_from_atom_caps ctx.nonnegative 1 D _ dCard.le
        (value_nonnegative v ctx.nonnegative 1 T) (fun g hg => (dAtoms g hg).trans bPaid))
    intro g hg
    rcases Finset.mem_insert.mp hg with e | e
    · rw [e]
    · rw [Finset.mem_singleton.mp e]; exact ctx.pure_ceiling p pL
  push Not at a
  obtain ⟨g,hg,aPay⟩ := a
  have hS := complete_padded_native_cut ctx.xy ctx.xz ctx.yz qL stock
  apply shifted_hall_A_spend_from_stock (p := p) (q := q) ctx T tc
    (tSub.trans (Finset.erase_subset _ _)) pL qL hS dt hg aPay
  intro t ht
  exact (value_erase_le v ctx.nonnegative 2 (T.erase g) t ht).trans
    ((value_erase_le v ctx.nonnegative 2 T g hg).trans
      (cLow.le.trans (le_add_of_nonneg_right (ctx.nonnegative 2 p))))

set_option maxHeartbeats 2200000 in
theorem shifted_hall_dual_paid_quartet
    {v : Valuation} {x y z q : Good} (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z)
    (pureB : ∀ W : Finset Good, W ⊆ threeTails x y z → W.card = 3 → value v 1 W ≤ v 1 y)
    (pureD : ∀ W : Finset Good, W ⊆ (threeTails x y z).erase q →
      W.card = 3 → value v 3 W ≤ v 3 z + v 3 q)
    (quartet : (∃ T : Finset Good, T ⊆ (threeTails x y z).erase q ∧ T.card = 4 ∧ v 2 y ≤ value v 2 T) ∨
      (∃ T : Finset Good, T ⊆ (threeTails x y z).erase q ∧ T.card = 4 ∧ v 1 y ≤ value v 1 T)) :
    HasCompleteEFX v := by
  let M := (threeTails x y z).erase q
  by_cases cCan : ∃ T : Finset Good, T ⊆ M ∧ T.card = 4 ∧ v 2 y ≤ value v 2 T
  · obtain ⟨T,tSub,tc,paid⟩ := cCan
    obtain ⟨p,hp,eq⟩ := shifted_hall_pure_quartet_omission ctx qL T tSub tc
    refine shifted_hall_complete ctx (p := p) (q := q) ⟨qL,hp,by rw [eq]; exact paid,?_,?_⟩
    · intro t ht
      rw [eq] at ht ⊢
      exact (pureB (T.erase t)
        ((Finset.erase_subset _ _).trans (tSub.trans (Finset.erase_subset _ _)))
        (by rw [Finset.card_erase_of_mem ht,tc])).trans
        (le_add_of_nonneg_right (ctx.nonnegative 1 p))
    · intro t ht
      rw [eq] at ht ⊢
      exact pureD (T.erase t) ((Finset.erase_subset _ _).trans tSub)
        (by rw [Finset.card_erase_of_mem ht,tc])
  obtain ⟨T,tSub,tc,bPaid⟩ := quartet.resolve_left cCan
  have cLow : value v 2 T < v 2 y := by
    by_contra! hp'
    exact cCan ⟨T,tSub,tc,hp'⟩
  exact shifted_hall_unfunded_pure_quartet ctx qL T tSub tc bPaid cLow pureD

/-- Actual 2/4 lower-cap scalar port. B's literal scalar invoice suffices;
no global B pure-three cap is needed. -/
theorem shifted_hall_lower_actual_2x4_cut
    {v : Valuation} {x y z p q : Good} (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z) (hp : p ∈ (threeTails x y z).erase q)
    (bPaid : v 1 y ≤ value v 1 (((threeTails x y z).erase q).erase p))
    (bGuard : ∀ g ∈ ((threeTails x y z).erase q).erase p,
      value v 1 ((((threeTails x y z).erase q).erase p).erase g) ≤ v 1 y + v 1 p)
    (pureD : ∀ W : Finset Good, W ⊆ (threeTails x y z).erase q →
      W.card = 3 → value v 3 W ≤ v 3 z + v 3 q) :
    HasCompleteEFX v := by
  let M := (threeTails x y z).erase q
  let T := M.erase p
  have card : T.card = 4 := by
    change (((threeTails x y z).erase q).erase p).card = 4
    rw [Finset.card_erase_of_mem hp,Finset.card_erase_of_mem qL,threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  have ts : T ⊆ M := Finset.erase_subset _ _
  by_cases cPaid : v 2 y ≤ value v 2 T
  · refine shifted_hall_complete ctx (p := p) (q := q) ⟨qL,hp,cPaid,bGuard,?_⟩
    intro g hg
    exact pureD _ ((Finset.erase_subset _ _).trans ts) (by rw [Finset.card_erase_of_mem hg,card])
  exact shifted_hall_unfunded_pure_quartet ctx qL T ts card bPaid (lt_of_not_ge cPaid) pureD

/-- The guarded original lower-cap 3/3 cut at B: C chooses a whole,
both literal B invoices remain, and the fixed A/D guards are explicit. -/
theorem shifted_hall_lower_scalar_B_guarded
    {v : Valuation} {x y z q : Good} (ctx : OrientedThreeAnchors v x y z)
    (qL : q ∈ threeTails x y z) (U V : Finset Good)
    (stock : ScalarStock (insert y ((threeTails x y z).erase q)) U V)
    (scalar : ScalarIsEFX v 1 U V)
    (bU : v 1 y ≤ value v 1 U) (bV : v 1 y ≤ value v 1 V)
    (aU : ∀ t ∈ U, value v 0 (U.erase t) ≤ v 0 x)
    (aV : ∀ t ∈ V, value v 0 (V.erase t) ≤ v 0 x)
    (dU : ∀ t ∈ U, value v 3 (U.erase t) ≤ v 3 z + v 3 q)
    (dV : ∀ t ∈ V, value v 3 (V.erase t) ≤ v 3 z + v 3 q) :
    HasCompleteEFX v := by
  have yBoth : y ∈ U ∪ V := by rw [stock.union_eq]; exact Finset.mem_insert_self _ _
  have cEither : v 2 y ≤ value v 2 U ∨ v 2 y ≤ value v 2 V := by
    rcases Finset.mem_union.mp yBoth with he | he
    · exact Or.inl (atom_le_whole_of_member ctx.nonnegative 2 U he)
    · exact Or.inr (atom_le_whole_of_member ctx.nonnegative 2 V he)
  rcases le_total (value v 2 U) (value v 2 V) with he | he
  · refine shifted_hall_guarded_active_same_width ctx qL U V stock aU aV dU dV bU ?_ scalar.2
      (fun t ht => (value_erase_le v ctx.nonnegative 2 U t ht).trans he)
    rcases cEither with fee | fee
    · exact fee.trans he
    · exact fee
  · refine shifted_hall_guarded_active_same_width ctx qL V U stock.symm aV aU dV dU bV ?_ scalar.1
      (fun t ht => (value_erase_le v ctx.nonnegative 2 V t ht).trans he)
    rcases cEither with fee | fee
    · exact fee
    · exact fee.trans he

end EFXFourThird
