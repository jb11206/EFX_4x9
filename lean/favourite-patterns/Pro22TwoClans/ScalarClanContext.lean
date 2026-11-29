import Pro22TwoClans.ScalarPeaks
import Pro22TwoClans.ScalarStockExtraction
import Pro22TwoClans.ScalarSingles

/-!
# Original-price data carried through the scalar selector

The original native fibers and actual paid-pair support are retained
when rows are renamed.  Physical goods, their tie order, and the cash
amount of each physical observer are unchanged.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem card_filter_reindex (P : Agent → Prop) [DecidablePred P]
    (e : Equiv.Perm Agent) :
    ((Finset.univ : Finset Agent).filter (fun i => P (e i))).card =
      ((Finset.univ : Finset Agent).filter P).card := by
  classical
  have himage : (((Finset.univ : Finset Agent).filter (fun i => P (e i))).image e) =
      (Finset.univ : Finset Agent).filter P := by
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
    · intro hj
      exact Finset.mem_image.mpr ⟨e.symm j,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa using (Finset.mem_filter.mp hj).2⟩,
        e.apply_symm_apply j⟩
  calc
    _ = ((((Finset.univ : Finset Agent).filter (fun i => P (e i))).image e)).card :=
      (Finset.card_image_of_injective _ e.injective).symm
    _ = _ := congrArg Finset.card himage

theorem paidSupport_reindex (v : Valuation) (native : Agent → Good)
    (L : Finset Good) (e : Equiv.Perm Agent) :
    paidSupport (fun i g => v (e i) g) (fun i => native (e i)) L = paidSupport v native L := by
  ext P
  rw [mem_paidSupport,mem_paidSupport]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨e i,hi⟩
  · rintro ⟨i,hi⟩
    refine ⟨e.symm i,?_⟩
    simpa only [NativePaidPair,value,Equiv.apply_symm_apply] using hi

theorem scalar_source_reindex (w : Valuation) (X : Agent → Finset Good)
    (e : Equiv.Perm Agent) (s : Agent) :
    SeedSource (fun i g => w (e i) g) (fun i => X (e i)) s ↔ SeedSource w X (e s) := by
  constructor
  · intro hs i
    have hh := hs (e.symm i)
    simpa only [StrictWholeEnvy,value,Equiv.apply_symm_apply] using hh
  · intro hs i
    exact hs (e i)

structure ScalarClanContext (v : Valuation) (native : Agent → Good) (x y : Good)
    (B : Finset Good) (z : Agent → ℝ) (priority : Equiv.Perm Agent)
    (X : Agent → Finset Good) : Prop where
  nonnegative : Nonnegative v
  shift_nonnegative : ∀ i, 0 ≤ z i
  distinct : x ≠ y
  choice : ∀ i, native i = x ∨ native i = y
  fiber_x : ((Finset.univ : Finset Agent).filter (fun i => native i = x)).card = 2
  fiber_y : ((Finset.univ : Finset Agent).filter (fun i => native i = y)).card = 2
  strict : ∀ i g, g ≠ native i → v i g < v i (native i)
  native_core : ∀ i, native i ∈ B
  x_core : x ∈ B
  y_core : y ∈ B
  pure_cores : ∃ a ∈ B, ∃ b ∈ B, a ≠ b ∧ a ∈ pureGoods x y ∧ b ∈ pureGoods x y
  intersecting : ∀ P ∈ paidSupport v native (pureGoods x y),
    ∀ Q ∈ paidSupport v native (pureGoods x y), ∃ g, g ∈ P ∧ g ∈ Q
  maximum : ScalarLexMaximum (coreShift v B z) B priority X
  premium : ∀ i c, c ∈ B → ∀ q, q ∉ B → coreShift v B z i q ≤ coreShift v B z i c
  peak_first : PeakFirst (coreShift v B z) ((Finset.univ : Finset Good) \ B) priority

variable {v : Valuation} {native : Agent → Good} {x y : Good}
  {B : Finset Good} {z : Agent → ℝ} {priority : Equiv.Perm Agent}
  {X : Agent → Finset Good}

theorem ScalarClanContext.shift_nonneg
    (h : ScalarClanContext v native x y B z priority X) : Nonnegative (coreShift v B z) := by
  intro i g
  unfold coreShift
  split <;> linarith [h.nonnegative i g,h.shift_nonnegative i]

theorem ScalarClanContext.bounded
    (h : ScalarClanContext v native x y B z priority X) :
    CoreBoundedMaximum (coreShift v B z) B (fun i => value (coreShift v B z) i (X i)) 8 X :=
  h.maximum.toCoreBoundedMaximum h.shift_nonneg h.premium

theorem ScalarClanContext.not_all_pairs
    (h : ScalarClanContext v native x y B z priority X) : ¬ ∀ i, (X i).card = 2 := by
  intro hpair
  obtain ⟨a,ha,b,hb,hab,haPure,hbPure⟩ := h.pure_cores
  exact no_scalar_pairs_of_two_pure_cores v h.nonnegative B z native h.native_core
    x y a b h.x_core h.y_core ha hb hab haPure hbPure h.intersecting
    X h.maximum.state h.maximum.efx hpair

/-- The selected priority and original observers travel together through
the row permutation; the physical inventory is unchanged. -/
theorem ScalarClanContext.reindex
    (h : ScalarClanContext v native x y B z priority X) (e : Equiv.Perm Agent) :
    ScalarClanContext (fun i g => v (e i) g) (fun i => native (e i)) x y B
      (fun i => z (e i)) (priority.trans e.symm) (fun i => X (e i)) := by
  refine {
    nonnegative := fun i g => h.nonnegative (e i) g
    shift_nonnegative := fun i => h.shift_nonnegative (e i)
    distinct := h.distinct
    choice := fun i => h.choice (e i)
    fiber_x := ?_
    fiber_y := ?_
    strict := fun i g hg => h.strict (e i) g hg
    native_core := fun i => h.native_core (e i)
    x_core := h.x_core
    y_core := h.y_core
    pure_cores := h.pure_cores
    intersecting := ?_
    maximum := h.maximum.reindex e
    premium := fun i c hc q hq => h.premium (e i) c hc q hq
    peak_first := h.peak_first.reindex e }
  · exact (card_filter_reindex (fun i => native i = x) e).trans h.fiber_x
  · exact (card_filter_reindex (fun i => native i = y) e).trans h.fiber_y
  · intro P hP Q hQ
    rw [paidSupport_reindex] at hP hQ
    exact h.intersecting P hP Q hQ

end Pro22TwoClans
