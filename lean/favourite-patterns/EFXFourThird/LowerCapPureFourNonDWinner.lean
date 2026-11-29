import EFXFourThird.MandatoryDPaidComplete

/-! The non-D winner of the pinned pure-four-or-later payment theorem.
The x label is physically bare; B works with the original y threshold. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

def lowerNativeTariffs (x y z : Good) : Agent → Good := ![x,y,y,z]

theorem lower_native_tail_or_detached_atom
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z) (i : Agent)
    {t : Good} (ht : t ∈ insert y (insert z (threeTails x y z))) :
    v i t ≤ v i (lowerNativeTariffs x y z i) := by
  fin_cases i
  · exact ctx.favorites 0 t
  · rcases Finset.mem_insert.mp ht with he | rest
    · subst t; exact le_rfl
    · rcases Finset.mem_insert.mp rest with he | tL
      · subst t; exact ctx.anchor_order
      · exact ctx.pure_ceiling t tL
  · exact ctx.favorites 2 t
  · exact ctx.favorites 3 t

theorem scalar_split_at_most_two (R : Finset Good) (rc : R.card ≤ 2) :
    ∃ U V : Finset Good, ScalarStock R U V ∧ U.card ≤ 1 ∧ V.card ≤ 1 := by
  by_cases rn : R.Nonempty
  · obtain ⟨a,ha⟩ := rn
    refine ⟨{a},R.erase a,scalar_stock_single_erase ha,by simp,?_⟩
    rw [Finset.card_erase_of_mem ha]
    omega
  have emp := Finset.not_nonempty_iff_eq_empty.mp rn
  simp only [emp]
  exact ⟨∅,∅,⟨by simp,by simp⟩,by simp,by simp⟩

set_option maxHeartbeats 3600000 in
theorem lower_cap_pure_four_non_D_winner
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    (P : Finset Good) (pL : P ⊆ threeTails x y z) (big : 4 ≤ P.card)
    (w : Agent) (nw : w ≠ 3)
    (paid : v w (lowerNativeTariffs x y z w) ≤ value v w P)
    (guards : ∀ i, i ≠ w → ∀ g ∈ P,
      value v i (P.erase g) ≤ v i (lowerNativeTariffs x y z i)) :
    HasCompleteEFX v := by
  let L := threeTails x y z
  let F := L \ P
  have fCard : F.card ≤ 2 := by
    change (L \ P).card ≤ 2
    rw [Finset.card_sdiff_of_subset pL,threeTails_card x y z ctx.xy ctx.xz ctx.yz]
    omega
  obtain ⟨U,V,split,uc,vc⟩ := scalar_split_at_most_two F fCard
  let Y := insert y U
  let Z := insert z V
  have fs : F ⊆ L := Finset.sdiff_subset
  have ul := split.left_subset.trans fs
  have vl := split.right_subset.trans fs
  have pu : Disjoint P U := Finset.disjoint_left.mpr (fun _ hp hu => (Finset.mem_sdiff.mp (split.left_subset hu)).2 hp)
  have pv : Disjoint P V := Finset.disjoint_left.mpr (fun _ hp hv => (Finset.mem_sdiff.mp (split.right_subset hv)).2 hp)
  have sum : P.card + U.card + V.card = 6 := by
    have h := Finset.card_union_of_disjoint split.disjoint
    rw [split.union_eq,show F.card = (L \ P).card from rfl,
      Finset.card_sdiff_of_subset pL,threeTails_card x y z ctx.xy ctx.xz ctx.yz] at h
    have pp := Finset.card_le_card pL
    rw [threeTails_card x y z ctx.xy ctx.xz ctx.yz] at pp
    omega
  have stock0 : Complete (![({x} : Finset Good),P,Y,Z] : Agent → Finset Good) :=
    complete_three_anchor_layout ctx.xy ctx.xz ctx.yz _ _ _ pL ul vl pu pv split.disjoint sum
  have ny : y ∉ U := fun h => (threeTails_avoids (ul h)).2.1 rfl
  have nz : z ∉ V := fun h => (threeTails_avoids (vl h)).2.2 rfl
  have yc : Y.card ≤ 2 := by change (insert y U).card ≤ 2; rw [Finset.card_insert_of_notMem ny]; omega
  have zc : Z.card ≤ 2 := by change (insert z V).card ≤ 2; rw [Finset.card_insert_of_notMem nz]; omega
  have exactHead (i : Agent) {H : Finset Good} (hc : H.card ≤ 2)
      (hs : H ⊆ insert y (insert z L)) :
      ∀ t ∈ H, value v i (H.erase t) ≤ v i (lowerNativeTariffs x y z i) :=
    literal_small_packet_head_from_atom_caps ctx.nonnegative i H _ hc
      (ctx.nonnegative i _) (fun _ h => lower_native_tail_or_detached_atom ctx i (hs h))
  have yHead (i : Agent) : ∀ t ∈ Y, value v i (Y.erase t) ≤ v i (lowerNativeTariffs x y z i) :=
    exactHead i yc (Finset.insert_subset_insert _ (ul.trans (Finset.subset_insert _ _)))
  have zHead (i : Agent) : ∀ t ∈ Z, value v i (Z.erase t) ≤ v i (lowerNativeTariffs x y z i) :=
    exactHead i zc ((Finset.insert_subset_insert _ vl).trans (Finset.subset_insert _ _))
  have xFloor (i : Agent) : v i x ≤ value v i ({x} : Finset Good) := by simp [value]
  have yFloor (i : Agent) : v i y ≤ value v i Y := atom_le_whole_of_member ctx.nonnegative i Y (Finset.mem_insert_self _ _)
  have zFloor (i : Agent) : v i z ≤ value v i Z := atom_le_whole_of_member ctx.nonnegative i Z (Finset.mem_insert_self _ _)
  have go (X : Agent → Finset Good) (stock : Complete X) (ex : X w = P)
      (sm : ∀ j, j ≠ w → X j = ({x} : Finset Good) ∨ X j = Y ∨ X j = Z)
      (floors : ∀ i, v i (lowerNativeTariffs x y z i) ≤ value v i (X i)) :
      HasCompleteEFX v := by
    refine ⟨X,stock,?_⟩
    intro i j g hg
    by_cases he : j = w
    · subst j
      rw [ex] at hg ⊢
      by_cases h : i = w
      · subst i
        rw [ex]
        exact value_erase_le v ctx.nonnegative w P g hg
      exact (guards i h g hg).trans (floors i)
    rcases sm j he with hx | hy | hz
    · rw [hx] at hg ⊢
      have heq := Finset.mem_singleton.mp hg
      subst g
      simpa [value] using value_nonnegative v ctx.nonnegative i (X i)
    · rw [hy] at hg ⊢
      exact (yHead i g hg).trans (floors i)
    · rw [hz] at hg ⊢
      exact (zHead i g hg).trans (floors i)
  fin_cases w
  · let X : Agent → Finset Good := ![P,{x},Y,Z]
    have stock : Complete X := by
      refine shifted_hall_strong_D_permute stock0 (Equiv.swap (0 : Agent) 1) ?_
      intro i; fin_cases i <;> rfl
    refine go X stock rfl ?_ ?_
    · intro i hi; fin_cases i
      · exact (hi rfl).elim
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · intro i; fin_cases i
      · exact paid
      · exact (show v 1 y ≤ v 1 x from ctx.favorites 1 y).trans (xFloor 1)
      · exact yFloor 2
      · exact zFloor 3
  · let X : Agent → Finset Good := ![{x},P,Y,Z]
    refine go X stock0 rfl ?_ ?_
    · intro i hi; fin_cases i
      · exact Or.inl rfl
      · exact (hi rfl).elim
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · intro i; fin_cases i
      · exact xFloor 0
      · exact paid
      · exact yFloor 2
      · exact zFloor 3
  · let X : Agent → Finset Good := ![{x},Y,P,Z]
    have stock : Complete X := by
      refine shifted_hall_strong_D_permute stock0 (Equiv.swap (1 : Agent) 2) ?_
      intro i; fin_cases i <;> rfl
    refine go X stock rfl ?_ ?_
    · intro i hi; fin_cases i
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact (hi rfl).elim
      · exact Or.inr (Or.inr rfl)
    · intro i; fin_cases i
      · exact xFloor 0
      · exact yFloor 1
      · exact paid
      · exact zFloor 3
  · exact (nw rfl).elim

end EFXFourThird
