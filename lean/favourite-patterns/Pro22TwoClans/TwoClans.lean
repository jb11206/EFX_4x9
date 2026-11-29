import Pro22TwoClans.StarResidualInterfaceAstra
import Pro22TwoClans.PaidSupport
import Pro22TwoClans.PureTripleCaps
import Pro22TwoClans.PairCaps
import Pro22TwoClans.ScalarTransfer
import Pro22TwoClans.CommonPaidEdge
import Pro22TwoClans.CleanNormalization
import Pro22TwoClans.ZeroCommonTriangle
import Pro22TwoClans.CleanTripleMaximum
import Pro22TwoClans.SoleInternal
import Pro22TwoClans.SupportReindex
import Pro22TwoClans.StaffedComplete
import Pro22TwoClans.Triangle21Router
import Pro22TwoClans.SharedStarSmallReindex
import Pro22TwoClans.SharedStarComplete
import Pro22TwoClans.OneDefect
import EFXFourThird.RoleNormal
import EFXFourThird.StrictPaid

/-!
# Full-pattern two-clan router -- CONDITIONAL AND UNCHECKED

This file exports a theorem for the entire canonical 2+2 pattern. It is
conditional on the two explicitly typed same-route dependencies below.
No inhabitant of those dependency types is asserted in this checkpoint.
Paid-pair cases alone are not claimed as completion.

The physical goods are the checkpoint's Fin 9, and Canonical uses its fixed
physical tie order. Native perturbation and finite-limit recovery reuse the
pinned StrictPaid module, including all observer-zero physical deletions.
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

/-- Actual funders from opposite clans own disjoint paid physical pairs. -/
def OppositePaid (v : Valuation) (x y : Good) : Prop :=
  ∃ i j : Agent, (i = 0 ∨ i = 1) ∧ (j = 2 ∨ j = 3) ∧
    ∃ A B : Finset Good,
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i A ∧
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j B ∧ Disjoint A B

/-- The staffed matching entrance, now fully discharged below. -/
abbrev StaffedCase : Prop :=
  ∀ (v : Valuation) (x y : Good), StrictContext v x y →
    ¬ OppositePaid v x y →
    CrossStaffed v (twoClanAnchors x y) (pureGoods x y) →
    HasCompleteEFX v

/-- All staffed high/low, own-bank, and mate-preference recuts are joined
by the complete source theorem; opposite-paid pairs are allowed as well. -/
theorem staffed_case : StaffedCase := by
  intro v x y ctx _ hstaff
  exact complete_of_cross_staffed ctx.nonnegative ctx.distinct ctx.favorite hstaff

/-- The unique internally matched entrance, now discharged below. -/
abbrev SoleInternalCase : Prop :=
  ∀ (v : Valuation) (x y : Good), StrictContext v x y →
    ¬ CrossStaffed v (twoClanAnchors x y) (pureGoods x y) →
    (∃! i, OwnInternalMatching v (twoClanAnchors x y) (pureGoods x y) i) →
    HasCompleteEFX v

/-- The complete sole-internal source discharges this former dependency. -/
theorem sole_internal_case : SoleInternalCase := by
  intro v x y ctx hcross hown
  exact complete_sole_internal_matching ctx.nonnegative ctx.distinct ctx.favorite hcross hown

/-- UNFINISHED dependency: complete five-low scalar construction in the
globally intersecting dominant-mark sector. Cash is a rowwise shift covering
every physical low, as in that route. This parameter requires integrating
the proved restoration/maximum machinery with all remaining occupancy,
three-source, and opposite-root repairs.
The hard-root 3/1/2/2 trial uses eight goods and must be formalized as an
exact-four-used scalar improvement contradiction, not a complete allocation.
The cold scalar-to-literal transfer is proved in ScalarTransfer. -/
abbrev DominantScalarCase : Prop :=
  ∀ (v : Valuation) (x y a b : Good), StrictContext v x y →
    IntersectingSupport v x y → DominantMarks v x y a b →
    ∃ z : Agent → ℝ,
      (∀ i g, g ∈ ((Finset.univ : Finset Good) \ {x,y,a,b}) → v i g ≤ z i) ∧
      ∃ X : Agent → Finset Good, Complete X ∧
        LiteralEFX (coreShift v {x,y,a,b} z) X ∧ oneCore {x,y,a,b} X

/-- One actual paid row is the original-price one-defective sector.
Its full scalar and opposite-source repairs have no theorem parameter. -/
theorem one_paid_row_complete
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (hrow : OnePaidRow v x y) : HasCompleteEFX v := by
  obtain ⟨k,hk⟩ := hrow
  apply complete_of_one_pure_pair_defect hn hxy hp k
  intro i hi T hT hc
  exact unpaid_row_pure_pair_cap hn hxy i (hk i hi) T hT hc

theorem empty_support_pure_cap_two
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (he : paidSupport v (twoClanAnchors x y) (pureGoods x y) = ∅) :
    PureCap v (twoClanAnchors x y) (pureGoods x y) 2 := by
  intro i T hT hc
  have hsize : 2 ≤ (pureGoods x y).card := by rw [pureGoods_card hxy]; decide
  obtain ⟨K,hTK,hKL,hK⟩ := Finset.exists_subsuperset_card_eq hT hc hsize
  exact (value_subset_monotone hn i hTK).trans
    (empty_paidSupport_pair_caps he i K hKL hK).le

/-- Proved composition of the explicit scalar-construction dependency with
the full cold transfer. The pending scalar source repairs are not concealed. -/
theorem dominant_marks_complete_conditional
    (scalar : DominantScalarCase) {v : Valuation} {x y a b : Good}
    (ctx : StrictContext v x y) (hi : IntersectingSupport v x y)
    (hd : DominantMarks v x y a b) : HasCompleteEFX v := by
  obtain ⟨z,_,X,hc,he,ho⟩ := scalar v x y a b ctx hi hd
  have hp : ∀ i, twoClanAnchors x y i = x ∨ twoClanAnchors x y i = y := by
    intro i
    fin_cases i <;> simp [twoClanAnchors]
  have hxset :
      ((Finset.univ : Finset Agent).filter (fun i => twoClanAnchors x y i = x)) =
        ({0,1} : Finset Agent) := by
    ext i
    fin_cases i <;> simp [twoClanAnchors,ctx.distinct,ctx.distinct.symm]
  have hyset :
      ((Finset.univ : Finset Agent).filter (fun i => twoClanAnchors x y i = y)) =
        ({2,3} : Finset Agent) := by
    ext i
    fin_cases i <;> simp [twoClanAnchors,ctx.distinct,ctx.distinct.symm]
  have hxc :
      ((Finset.univ : Finset Agent).filter (fun i => twoClanAnchors x y i = x)).card = 2 := by
    rw [hxset]
    decide
  have hyc :
      ((Finset.univ : Finset Agent).filter (fun i => twoClanAnchors x y i = y)).card = 2 := by
    rw [hyset]
    decide
  exact complete_of_one_core_scalar v (twoClanAnchors x y) x y a b z
    ctx.distinct (mem_pureGoods.mp hd.left_pure).1.symm
    (mem_pureGoods.mp hd.right_pure).1.symm
    (mem_pureGoods.mp hd.left_pure).2.symm
    (mem_pureGoods.mp hd.right_pure).2.symm hd.distinct
    ctx.nonnegative hp hxc hyc ctx.strict (fun i => (hd.dominance i).le)
    ⟨X,hc,he,ho⟩

/-- Exhaustive strict-support router. Every unresolved same-route sector
is an explicit argument, and every combinatorial branch is retained. -/
theorem complete_strict_two_clans_conditional
    (scalar : DominantScalarCase)
    (star : StarResidualCase)
    (v : Valuation) (x y : Good) (ctx : StrictContext v x y) :
    HasCompleteEFX v := by
  classical
  by_cases hop : OppositePaid v x y
  · obtain ⟨i,j,hi,hj,A,B,hA,hB,hd⟩ := hop
    exact opposite_paid_pairs ctx.nonnegative x y ctx.distinct ctx.favorite hi hj hA hB hd
  by_cases hc : CrossStaffed v (twoClanAnchors x y) (pureGoods x y)
  · exact staffed_case v x y ctx hop hc
  by_cases ho : ∃ i, OwnInternalMatching v (twoClanAnchors x y) (pureGoods x y) i
  · obtain ⟨i,hi⟩ := ho
    have hu : ∃! i, OwnInternalMatching v (twoClanAnchors x y) (pureGoods x y) i := by
      refine ⟨i,hi,?_⟩
      intro j hj
      by_contra hji
      exact sole_internal_matching_row v (twoClanAnchors x y) (pureGoods x y)
        (no_cross_staffed hc) (Ne.symm hji) hi hj
    exact sole_internal_case v x y ctx hc hu
  have hown : ∀ i, ¬ OwnInternalMatching v (twoClanAnchors x y) (pureGoods x y) i := by
    intro i hi
    exact ho ⟨i,hi⟩
  have hinter : IntersectingSupport v x y := paidSupport_intersecting hc hown
  by_cases he : paidSupport v (twoClanAnchors x y) (pureGoods x y) = ∅
  · exact complete_of_pure_pair_caps ctx.nonnegative ctx.distinct ctx.favorite
      (empty_support_pure_cap_two ctx.nonnegative ctx.distinct he)
  have hne : (paidSupport v (twoClanAnchors x y) (pureGoods x y)).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr he
  by_cases hrow : OnePaidRow v x y
  · exact one_paid_row_complete ctx.nonnegative ctx.distinct ctx.favorite hrow
  by_cases hcommon : CommonPaidEdge v x y
  · rcases common_paid_edge_complete_or_dominant ctx.nonnegative ctx.distinct
      ctx.favorite hinter hcommon with hcomplete | ⟨a,b,ha,hb,hab,hd⟩
    · exact hcomplete
    · exact dominant_marks_complete_conditional scalar ctx hinter ⟨ha,hb,hab,hd⟩
  by_cases hd : ∃ a b, DominantMarks v x y a b
  · obtain ⟨a,b,hd⟩ := hd
    exact dominant_marks_complete_conditional scalar ctx hinter hd
  have hnd : ∀ a b, ¬ DominantMarks v x y a b := by
    intro a b hab
    exact hd ⟨a,b,hab⟩
  by_cases hshared : SharedSmallHull v x y
  · by_cases hboth : BothClansPaid v x y
    · rcases both_nonempty_intersecting_complete_or_dominant ctx.nonnegative
        ctx.distinct ctx.favorite hinter hcommon hboth with hdone | ⟨a,b,ha,hb,hab,hd⟩
      · exact hdone
      · exact False.elim (hnd a b ⟨ha,hb,hab,hd⟩)
    · obtain ⟨i,E,K,hEi,hEm,hK,hHull⟩ := hshared
      rcases shared_hull_complete_or_dominant_at ctx.nonnegative ctx.distinct
        ctx.favorite hinter hboth i K E hK hHull hEi hEm with
          hdone | ⟨a,b,ha,hb,hab,hd⟩
      · exact hdone
      · exact False.elim (hnd a b ⟨ha,hb,hab,hd⟩)
  rcases intersecting_paid_pairs_star_or_triangle
      (paidSupport v (twoClanAnchors x y) (pureGoods x y)) hne
      (fun _ hA => paidSupport_pair hA) hinter with hs | ht
  · by_cases hboth : BothClansPaid v x y
    · rcases both_nonempty_intersecting_complete_or_dominant ctx.nonnegative
        ctx.distinct ctx.favorite hinter hcommon hboth with hdone | ⟨a,b,ha,hb,hab,hd⟩
      · exact hdone
      · exact False.elim (hnd a b ⟨ha,hb,hab,hd⟩)
    · by_cases hsmall : SmallSharedStar v x y
      · rcases small_shared_star_complete_or_dominant ctx.nonnegative ctx.distinct
          ctx.favorite hinter hboth hsmall with hdone | ⟨a,b,ha,hb,hab,hd⟩
        · exact hdone
        · exact False.elim (hnd a b ⟨ha,hb,hab,hd⟩)
      · by_cases hhub : SharedHubPair v x y
        · rcases shared_hub_pair_complete_or_dominant ctx.nonnegative ctx.distinct
            ctx.favorite hinter hboth hhub with hdone | ⟨a,b,ha,hb,hab,hd⟩
          · exact hdone
          · exact False.elim (hnd a b ⟨ha,hb,hab,hd⟩)
        · exact star v x y ctx hc hown hne hinter hcommon hnd hboth hshared hsmall hhub hrow hs
  · by_cases hboth : BothClansPaid v x y
    · obtain ⟨a,b,c,hab,hac,hbc,hfamily⟩ := ht
      exact complete_zero_common_triangle ctx.nonnegative ctx.distinct ctx.favorite
        hinter hcommon hboth a b c hab hac hbc hfamily
    · obtain ⟨a,b,c,hab,hac,hbc,hfamily⟩ := ht
      rcases one_empty_triangle_complete_or_one_row ctx.nonnegative ctx.distinct
        ctx.favorite hboth hshared a b c hab hac hbc hfamily with hdone | hone
      · exact hdone
      · exact False.elim (hrow hone)

/-- Restore every native tie and every literal zero-price deletion using
the checkpoint's exact finite-margin recovery. Still conditional. -/
theorem complete_two_clans_normalized_conditional
    (scalar : DominantScalarCase)
    (star : StarResidualCase)
    (v : Valuation) (x y : Good) (hxy : x ≠ y)
    (hn : Nonnegative v)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i)) :
    HasCompleteEFX v := by
  apply reduce_to_strict_paid_support v (twoClanAnchors x y) hn hp
  intro w hwn hwstrict hwuntied
  exact complete_strict_two_clans_conditional scalar star
    w x y ⟨hxy,hwn,hwstrict,hwuntied⟩

/-- Export for the entire canonical two-clan 2+2 favorite pattern.

CONDITIONAL: both temporary theorem parameters must be discharged before
this can be called a complete formalization. UNCHECKED: no local Lean replay
was possible. Uses the checkpoint's definitions and physical tie order.
-/
theorem complete_two_clans_conditional
    (scalar : DominantScalarCase)
    (star : StarResidualCase)
    (v : Valuation) (p : Agent → Good)
    (hn : Nonnegative v)
    (hp : ∀ i, Canonical v i (p i))
    (hcard : imageCard p = 2)
    (hnotTriple : ¬ hasTripleFiber p) :
    HasCompleteEFX v := by
  obtain ⟨e,x,y,hxy,he⟩ := normalize_two_pairs p hcard hnotTriple
  apply unpermute_rows_complete_efx e
  have hn' : Nonnegative (fun i g => v (e i) g) := fun i g => hn (e i) g
  have hp' : ∀ i, Favorite (fun i g => v (e i) g) i (twoClanAnchors x y i) := by
    intro i g
    have hpi : p (e i) = twoClanAnchors x y i := congrFun he i
    change v (e i) g ≤ v (e i) (twoClanAnchors x y i)
    rw [← hpi]
    exact (hp (e i)).1 g
  exact complete_two_clans_normalized_conditional scalar star
    (fun i g => v (e i) g) x y hxy hn' hp'

end Pro22TwoClans

