import EFXFourThird.LowerCapScalarRouter

/-! Initial literal y-quartet geometry of the lower detached cap.
The guarded original cut and the B bound on every K mixed two-head. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem LowerCapYQuartet.k_ne_y
    {v : Valuation} {x y z q : Good} {P K : Finset Good}
    (cut : LowerCapYQuartet v x y z q P K) : y ∉ K :=
  fun hy => (threeTails_avoids (Finset.mem_of_mem_erase (cut.kPure hy))).2.1 rfl

theorem LowerCapYQuartet.b_single_tariff
    {v : Valuation} {x y z q : Good} {P K : Finset Good}
    (ctx : OrientedThreeAnchors v x y z) (cut : LowerCapYQuartet v x y z q P K)
    {k : Good} (hk : k ∈ K) : v 1 y + v 1 k ≤ value v 1 P := by
  have n : (K.erase k).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hk,cut.kCard]; decide)
  obtain ⟨g,hg⟩ := n
  have gg := Finset.mem_of_mem_erase hg
  have ngk := (Finset.mem_erase.mp hg).1
  have ngy : g ≠ y := fun h => cut.k_ne_y (h ▸ gg)
  have nyk : y ≠ k := fun h => cut.k_ne_y (h.symm ▸ hk)
  have hsub : ({y,k} : Finset Good) ⊆ (insert y K).erase g := by
    intro a ha
    rcases Finset.mem_insert.mp ha with h | h
    · subst a
      exact Finset.mem_erase.mpr ⟨Ne.symm ngy,Finset.mem_insert_self _ _⟩
    · have heq := Finset.mem_singleton.mp h
      subst a
      exact Finset.mem_erase.mpr ⟨Ne.symm ngk,Finset.mem_insert_of_mem hk⟩
  calc
    v 1 y + v 1 k = value v 1 ({y,k} : Finset Good) := (value_physical_pair v 1 nyk).symm
    _ ≤ value v 1 ((insert y K).erase g) := value_subset_monotone ctx.nonnegative 1 hsub
    _ ≤ value v 1 P := cut.bPay g (Finset.mem_insert_of_mem gg)

theorem lower_cap_y_quartet_guarded
    {v : Valuation} {x y z q : Good} {P K : Finset Good}
    (ctx : OrientedThreeAnchors v x y z) (cut : LowerCapYQuartet v x y z q P K)
    (qL : q ∈ threeTails x y z)
    (gd : ∀ g ∈ insert y K, value v 3 ((insert y K).erase g) ≤ v 3 z + v 3 q)
    (ga : ∀ g ∈ insert y K, value v 0 ((insert y K).erase g) ≤ v 0 x) :
    HasCompleteEFX v := by
  let L := threeTails x y z
  have pL : P ⊆ L := cut.pPure.trans (Finset.erase_subset _ _)
  have hpa : ∀ g ∈ P, value v 0 (P.erase g) ≤ v 0 x :=
    small_bundle_head_le_favorite v ctx.nonnegative 0 x (ctx.favorites 0) P cut.pCard.le
  have hpd : ∀ g ∈ P, value v 3 (P.erase g) ≤ v 3 z + v 3 q := by
    intro g hg
    exact (small_bundle_head_le_favorite v ctx.nonnegative 3 z (ctx.favorites 3) P cut.pCard.le g hg).trans
      (le_add_of_nonneg_right (ctx.nonnegative 3 q))
  have bf : v 1 y ≤ value v 1 (insert y K) :=
    atom_le_whole_of_member ctx.nonnegative 1 _ (Finset.mem_insert_self _ _)
  refine shifted_hall_lower_scalar_B_guarded ctx qL P (insert y K) cut.stock ?_
    cut.bFloor bf hpa ga hpd gd
  refine ⟨?_,cut.bPay⟩
  exact literal_small_packet_head_from_atom_caps ctx.nonnegative 1 P _ cut.pCard.le
    (value_nonnegative v ctx.nonnegative 1 (insert y K)) (fun t ht => (ctx.pure_ceiling t (pL ht)).trans bf)

end EFXFourThird
