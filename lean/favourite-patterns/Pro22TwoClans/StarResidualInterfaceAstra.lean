import Pro22TwoClans.SharedStarSmall

/-! Exact declarations relocated from TwoClans, SharedStarSmallReindex
and SharedStarComplete. The interface imports no unrelated endpoint. -/

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird

def SharedHubPair (v : Valuation) (x y : Good) : Prop :=
  ∃ (i : Agent) (r e : Good), r ∈ pureGoods x y ∧ e ∈ pureGoods x y ∧ r ≠ e ∧
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i {r,e} ∧
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) (clanMate i) {r,e} ∧
    (∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), r ∈ P)

def SmallSharedStar (v : Valuation) (x y : Good) : Prop :=
  ∃ (i : Agent) (r e : Good), r ∈ pureGoods x y ∧ e ∈ pureGoods x y ∧ r ≠ e ∧
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i {r,e} ∧
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) (clanMate i) {r,e} ∧
    (∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), r ∈ P) ∧
    (starLeaves v x y r i).card ≤ 4

/-- The precise generic strict input supplied by the pinned native lift.
Untiedness is required only for sets avoiding the row's native physical good. -/
structure StrictContext (v : Valuation) (x y : Good) : Prop where
  distinct : x ≠ y
  nonnegative : Nonnegative v
  strict : ∀ i g, g ≠ twoClanAnchors x y i →
    v i g < v i (twoClanAnchors x y i)
  untied : ∀ i (T : Finset Good), twoClanAnchors x y i ∉ T →
    v i (twoClanAnchors x y i) ≠ value v i T

theorem StrictContext.favorite {v : Valuation} {x y : Good}
    (h : StrictContext v x y) : ∀ i, Favorite v i (twoClanAnchors x y i) := by
  intro i g
  by_cases he : g = twoClanAnchors x y i
  · rw [he]
  · exact (h.strict i g he).le

/-- Global support intersection includes edges funded at the same row. -/
def IntersectingSupport (v : Valuation) (x y : Good) : Prop :=
  ∀ A ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
    ∀ B ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
      ∃ t, t ∈ A ∧ t ∈ B

/-- The exact two raw marks and five-low dominance used by the scalar route. -/
structure DominantMarks (v : Valuation) (x y a b : Good) : Prop where
  left_pure : a ∈ pureGoods x y
  right_pure : b ∈ pureGoods x y
  distinct : a ≠ b
  dominance : ∀ i,
    value v i ((Finset.univ : Finset Good) \ {x,y,a,b}) < max (v i a) (v i b)

/-- UNFINISHED dependency: the one-empty-clan physical stars after
staffing, internal matching, common-edge, both-nonempty-clan, and
dominant-mark exits have been removed. -/
abbrev StarResidualCase : Prop :=
  ∀ (v : Valuation) (x y : Good), StrictContext v x y →
    ¬ CrossStaffed v (twoClanAnchors x y) (pureGoods x y) →
    (∀ i, ¬ OwnInternalMatching v (twoClanAnchors x y) (pureGoods x y) i) →
    (paidSupport v (twoClanAnchors x y) (pureGoods x y)).Nonempty →
    IntersectingSupport v x y →
    ¬ CommonPaidEdge v x y →
    (∀ a b, ¬ DominantMarks v x y a b) →
    ¬ BothClansPaid v x y →
    ¬ SharedSmallHull v x y →
    ¬ SmallSharedStar v x y →
    ¬ SharedHubPair v x y →
    ¬ OnePaidRow v x y →
    (∃ a : Good, ∀ A ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), a ∈ A) →
    HasCompleteEFX v

end Pro22TwoClans
