import Pro211HigherCap.Entrances
import Pro211HigherCap.Dependencies
import Pro211HigherCap.Hinge
import Pro211HigherCap.WeakDGuards
import Pro211HigherCap.CommonFunded
import Pro211HigherCap.OnePadComplete
import Pro211HigherCap.WeakOneAtomComplete
import Pro211HigherCap.CommonNoFundedComplete
import Pro211HigherCap.OpposedCheap

/-!
# Complete C-capped higher detached-cap export

Every C-route endpoint has a supplied proof body: shifted Hall, one-pad,
weak C one-atom, common no-funded/funded, and opposed maxima recuts.
There is no HigherCapRemaining parameter. Only the separately owned
lower-detached-cap endpoint remains explicit for the manuscript's
D-capped and reverse-A entrances. No lower-cap case is implemented here.

UNCHECKED SOURCE: the pinned Lean toolchain was unavailable.
-/

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

/-- In the common-maximum branch the two D inequalities required by the
hinge follow from individual funding, D maximality, and nonnegativity.
No one-pad surplus is introduced. -/
theorem common_maximum_distinct_hinge
    {v : Valuation} {x y z p q a : Good}
    (h : HigherCapNative v x y z p q)
    (ha : a ∈ higherOutside x y z p q)
    (aMaxC : ∀ t ∈ higherOutside x y z p q, v 2 t ≤ v 2 a)
    (aMaxD : ∀ t ∈ higherOutside x y z p q, v 3 t ≤ v 3 a)
    (weak : higherDelta v z p q < v 3 a)
    (small : higherGamma v y z < v 2 a)
    (marks : DistinctFundedGuard v y z p q a (higherOutside x y z p q)) :
    HasCompleteEFX v := by
  obtain ⟨d,e,hd,he,hde,funded,guard⟩ := marks
  have hdS := Finset.mem_of_mem_erase hd
  have heS := Finset.mem_of_mem_erase he
  have had : a ≠ d := (Finset.mem_erase.mp hd).1.symm
  have hae : a ≠ e := (Finset.mem_erase.mp he).1.symm
  obtain ⟨f,haf,stock⟩ := exists_fourth_split
    (higherOutside x y z p q) h.outside_card ha hdS heS had hae hde
  have hfS : f ∈ higherOutside x y z p q := stock.left_subset (by simp)
  apply two_scalar_hinge_complete h.ctx h.capC h.topD h.paidD.le
    stock haf hde aMaxC small guard
  · change max (v 3 a) (v 3 f) ≤ higherDelta v z p q + v 3 d
    exact max_le funded ((aMaxD f hfS).trans funded)
  · change higherDelta v z p q ≤ v 3 a + v 3 f
    linarith [h.ctx.nonnegative 3 f]

/-- Exchange the two physical D-pad roles in a four-good stock. -/
theorem swap_hinge_stock
    {S : Finset Good} {a g e f : Good}
    (stock : ScalarStock S ({a,f} : Finset Good) ({g,e} : Finset Good))
    (haf : a ≠ f) (hge : g ≠ e) :
    a ≠ g ∧ f ≠ e ∧
      ScalarStock S ({a,g} : Finset Good) ({f,e} : Finset Good) := by
  have different (u : Good) (hu : u ∈ ({a,f} : Finset Good))
      (w : Good) (hw : w ∈ ({g,e} : Finset Good)) : u ≠ w := by
    intro eq
    subst w
    exact Finset.disjoint_left.mp stock.disjoint hu hw
  have hag : a ≠ g := different a (by simp) g (by simp)
  have hae : a ≠ e := different a (by simp) e (by simp)
  have hfg : f ≠ g := different f (by simp) g (by simp)
  have hfe : f ≠ e := different f (by simp) e (by simp)
  refine ⟨hag,hfe,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro t ht hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht hu
    rcases ht with rfl | rfl
    · exact hu.elim haf hae
    · exact hu.elim hfg.symm hge
  · rw [← stock.union_eq]
    ext t
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto

/-- Both hinge orientations in the opposed-maxima guard case are closed.
The strict low-anchored-packet region is handled by the proved chooser
and native-tariff adapter, supplied with the proved raw-P recut. -/
theorem opposed_guard_route
    {v : Valuation} {x y z p q a g e f : Good}
    (h : HigherCapNative v x y z p q)
    (noHall : NoShiftedHall v x y z)
    (stock : ScalarStock (higherOutside x y z p q)
      ({a,f} : Finset Good) ({g,e} : Finset Good))
    (haf : a ≠ f) (hge : g ≠ e)
    (aMaxC : ∀ s ∈ higherOutside x y z p q, v 2 s ≤ v 2 a)
    (gMaxD : ∀ s ∈ higherOutside x y z p q, v 3 s ≤ v 3 g)
    (weak : higherDelta v z p q < v 3 g)
    (small : higherGamma v y z < v 2 a)
    (guard : v 2 a - higherGamma v y z ≤ v 2 e) :
    HasCompleteEFX v := by
  have aS : a ∈ higherOutside x y z p q := stock.left_subset (by simp)
  have fS : f ∈ higherOutside x y z p q := stock.left_subset (by simp)
  by_cases first : higherDelta v z p q ≤ v 3 a + v 3 f
  · apply two_scalar_hinge_complete h.ctx h.capC h.topD h.paidD.le
      stock haf hge aMaxC small guard
    · change max (v 3 a) (v 3 f) ≤ higherDelta v z p q + v 3 g
      have delta := h.delta_pos
      have ag := gMaxD a aS
      have fg := gMaxD f fS
      apply max_le <;> linarith
    · exact first
  by_cases second : v 3 g ≤ higherDelta v z p q + v 3 f
  · obtain ⟨hag,hfe,swapped⟩ := swap_hinge_stock stock haf hge
    apply two_scalar_hinge_complete h.ctx h.capC h.topD h.paidD.le
      swapped hag hfe aMaxC small guard
    · change max (v 3 a) (v 3 g) ≤ higherDelta v z p q + v 3 f
      exact max_le ((gMaxD a aS).trans second) second
    · change higherDelta v z p q ≤ v 3 a + v 3 g
      linarith [h.ctx.nonnegative 3 a]
  exact opposed_low_tariff_from_raw_pair opposed_raw_pair_complete h noHall
    stock haf hge aMaxC gMaxD weak small guard
    (lt_of_not_ge first) (lt_of_not_ge second)

/-- The full physical/maximality router within the native C-capped stock.
Every branch boundary is weak on its proved entrance. Intermediate
selections use the fixed physical Fin order and the manuscript's common
C/D maximum preference. -/
theorem higher_cap_native_route
    {v : Valuation} {x y z p q : Good}
    (h : HigherCapNative v x y z p q) : HasCompleteEFX v := by
  classical
  by_cases hall : ∃ r s : Good, ShiftedHallPaid v x y z r s
  · obtain ⟨r,s,paid⟩ := hall
    exact higher_cap_shifted_hall h.ctx paid
  have noHall : NoShiftedHall v x y z := hall
  let S := higherOutside x y z p q
  have sc : S.card = 4 := h.outside_card
  have nonempty : S.Nonempty := Finset.card_pos.mp (by rw [sc]; decide)
  by_cases onePad : ∀ s ∈ S, v 3 s ≤ higherDelta v z p q
  · exact higher_cap_one_pad_complete h noHall onePad
  have weak : ∃ s ∈ S, higherDelta v z p q < v 3 s := by
    push Not at onePad
    exact onePad
  obtain ⟨a,chosen⟩ := exists_preferredCMaximum v S nonempty
  have aS : a ∈ S := chosen.mem
  have aMaxC : ∀ s ∈ S, v 2 s ≤ v 2 a := chosen.c_greatest
  by_cases atomGap : v 2 a ≤ higherGamma v y z
  · exact higher_cap_weak_one_atom_complete h noHall weak
      (fun s hs => (aMaxC s hs).trans atomGap)
  have small : higherGamma v y z < v 2 a := lt_of_not_ge atomGap
  by_cases common : ∀ s ∈ S, v 3 s ≤ v 3 a
  · have weakA : higherDelta v z p q < v 3 a := by
      obtain ⟨s,hs,above⟩ := weak
      exact above.trans_le (common s hs)
    by_cases marks : DistinctFundedGuard v y z p q a S
    · exact common_maximum_distinct_hinge h aS aMaxC common weakA small marks
    by_cases funded : ∃ d ∈ S.erase a,
        v 3 a ≤ higherDelta v z p q + v 3 d
    · exact common_funded_no_hinge_complete h noHall aS
        aMaxC common weakA small funded marks
    have allUnfunded : ∀ d ∈ S.erase a,
        higherDelta v z p q + v 3 d < v 3 a := by
      intro d hd
      by_contra! paid
      exact funded ⟨d,hd,paid⟩
    exact common_no_funded_complete h noHall aS
      aMaxC common weakA small allUnfunded
  have noCommon : ¬ ∃ t ∈ S, (∀ s ∈ S, v 2 s ≤ v 2 t) ∧
      (∀ s ∈ S, v 3 s ≤ v 3 t) := by
    intro shared
    exact common (chosen.d_if_common shared)
  obtain ⟨g,greatest⟩ := exists_firstMax v 3 S nonempty
  have gS : g ∈ S := greatest.mem
  have gMaxD : ∀ s ∈ S, v 3 s ≤ v 3 g := greatest.greatest
  have hag : a ≠ g := by
    intro same
    apply common
    intro s hs
    rw [same]
    exact gMaxD s hs
  have weakG : higherDelta v z p q < v 3 g := by
    obtain ⟨s,hs,above⟩ := weak
    exact above.trans_le (gMaxD s hs)
  by_cases guardExists : ∃ e ∈ (S.erase a).erase g,
      v 2 a - higherGamma v y z ≤ v 2 e
  · obtain ⟨e,he,guard⟩ := guardExists
    have heS : e ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he)
    have hae : a ≠ e := (Finset.mem_erase.mp (Finset.mem_of_mem_erase he)).1.symm
    have hge : g ≠ e := (Finset.mem_erase.mp he).1.symm
    obtain ⟨f,haf,stock⟩ := exists_fourth_split S sc aS gS heS hag hae hge
    exact opposed_guard_route h noHall stock haf hge aMaxC
      gMaxD weakG small guard
  obtain ⟨e,f,hge,haf,stock⟩ := exists_outside_pair_split S sc aS gS hag
  have eS : e ∈ S := stock.right_subset (by simp)
  have fS : f ∈ S := stock.left_subset (by simp)
  have hae : a ≠ e := by
    intro same
    have aLeft : a ∈ ({a,f} : Finset Good) := by simp
    have aRight : a ∈ ({g,e} : Finset Good) := by simp [same]
    exact Finset.disjoint_left.mp stock.disjoint aLeft aRight
  have hfg : f ≠ g := by
    intro same
    have fLeft : f ∈ ({a,f} : Finset Good) := by simp
    have fRight : f ∈ ({g,e} : Finset Good) := by simp [same]
    exact Finset.disjoint_left.mp stock.disjoint fLeft fRight
  have eRest : e ∈ (S.erase a).erase g :=
    Finset.mem_erase.mpr ⟨hge.symm,Finset.mem_erase.mpr ⟨hae.symm,eS⟩⟩
  have fRest : f ∈ (S.erase a).erase g :=
    Finset.mem_erase.mpr ⟨hfg,Finset.mem_erase.mpr ⟨haf.symm,fS⟩⟩
  have cheap (t : Good) (ht : t ∈ (S.erase a).erase g) :
      v 2 t ≤ v 2 a - higherGamma v y z := by
    by_contra! expensive
    exact guardExists ⟨t,ht,expensive.le⟩
  exact opposed_two_cheap_complete h noHall
    stock haf hge aMaxC gMaxD weakG small (cheap e eRest) (cheap f fRest)

/-- Native C-capped orientation without any lower-branch parameter. -/
theorem higher_cap_oriented_complete
    {v : Valuation} {x y z : Good}
    (ctx : OrientedThreeAnchors v x y z)
    (capC : NativePurePairCap v 2 y (threeTails x y z))
    (uncappedD : ¬ NativePurePairCap v 3 z (threeTails x y z))
    (aOrder : v 0 z ≤ v 0 y) : HasCompleteEFX v := by
  obtain ⟨p,q,native,_,_⟩ := exists_higher_cap_native ctx capC uncappedD aOrder
  exact higher_cap_native_route native

/-- Exact higher-cap theorem needed by ThreeAnchorMissingExits.higher_cap.
The sole explicit dependency is the separately owned lower-cap endpoint.
Every C-capped native recut is proved in this directory. -/
theorem higher_cap_complete
    (lower : LowerCapEndpoint)
    {v : Valuation} {x y z : Good}
    (ctx : OrientedThreeAnchors v x y z)
    (capC : NativePurePairCap v 2 y (threeTails x y z)) :
    HasCompleteEFX v := by
  apply higher_cap_reduce lower _ ctx capC
  intro w a b c oriented capped uncapped order
  exact higher_cap_oriented_complete oriented capped uncapped order

/-- Field-shaped export for the separate 2+1+1 assembler. -/
theorem higher_cap_endpoint
    (lower : LowerCapEndpoint) :
    ∀ (v : Valuation) (x y z : Good),
      OrientedThreeAnchors v x y z →
      NativePurePairCap v 2 y (threeTails x y z) →
      HasCompleteEFX v := by
  intro v x y z ctx capC
  exact higher_cap_complete lower ctx capC

/-- Actual manuscript price signature, with the checked seed exit local.
There is no assumption on D beyond its nonnegative favorite valuation. -/
theorem higher_cap_favorites_complete
    (lower : LowerCapEndpoint)
    {v : Valuation} (hn : Nonnegative v) (x y z : Good)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (favorites : ∀ i, Favorite v i (threeAnchors x y z i))
    (bOrder : v 1 z ≤ v 1 y)
    (bPure : ∀ t ∈ threeTails x y z, v 1 t ≤ v 1 y)
    (capC : NativePurePairCap v 2 y (threeTails x y z)) :
    HasCompleteEFX v :=
  higher_cap_from_favorites (higher_cap_endpoint lower)
    hn x y z hxy hxz hyz favorites bOrder bPure capC

/-- Preserve the checkpoint's initial fixed physical favorite tie order. -/
theorem higher_cap_canonical_complete
    (lower : LowerCapEndpoint)
    {v : Valuation} (hn : Nonnegative v) (x y z : Good)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (canonical : ∀ i, Canonical v i (threeAnchors x y z i))
    (bOrder : v 1 z ≤ v 1 y)
    (bPure : ∀ t ∈ threeTails x y z, v 1 t ≤ v 1 y)
    (capC : NativePurePairCap v 2 y (threeTails x y z)) :
    HasCompleteEFX v :=
  higher_cap_favorites_complete lower hn x y z hxy hxz hyz
    (fun i => (canonical i).1) bOrder bPure capC

end Pro211HigherCap
