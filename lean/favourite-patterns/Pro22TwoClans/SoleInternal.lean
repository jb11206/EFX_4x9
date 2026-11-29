import Pro22TwoClans.SoleInternalFivePool
import Pro22TwoClans.RowReindex

/-!
The complete pinned sole-internally-matched two-clan sector.  The only
normalization permutes agent rows; all nine physical goods and their order
remain unchanged.  No same-route theorem parameter remains in this export.
UNCHECKED pending Lean 4.36.0 with the pinned Mathlib commit.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem complete_internal_matching_zero
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (hcross : ¬ CrossStaffed v (twoClanAnchors x y) (pureGoods x y))
    (hown : OwnInternalMatching v (twoClanAnchors x y) (pureGoods x y) 0) :
    HasCompleteEFX v := by
  classical
  by_contra hno
  have hsole (i : Agent) (hi : i ≠ 0) :
      ¬ OwnInternalMatching v (twoClanAnchors x y) (pureGoods x y) i :=
    sole_internal_matching_row v (twoClanAnchors x y) (pureGoods x y)
      (no_cross_staffed hcross) hi.symm hown
  obtain ⟨E,F,h⟩ := SoleInternal.choose_context hn hxy hp hcross hsole hno hown
  exact hno (SoleInternal.context_complete h)

/-- Every internally matched row completes once no two distinct rows can
staff disjoint native-paid pure pairs.  This includes ties and zero-price
physical deletions, and does not require strict or untied valuations. -/
theorem complete_of_internal_matching
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (hcross : ¬ CrossStaffed v (twoClanAnchors x y) (pureGoods x y))
    (hown : ∃ i, OwnInternalMatching v (twoClanAnchors x y) (pureGoods x y) i) :
    HasCompleteEFX v := by
  obtain ⟨i,hi⟩ := hown
  let e := cutterOrder i
  let a := twoClanAnchors x y i
  let b := twoClanAnchors x y (oppositeRow i)
  let w : Valuation := fun k g => v (e k) g
  have he0 : e 0 = i := cutterOrder_zero i
  have hab : a ≠ b := oppositeRow_native hxy i
  have hL : pureGoods a b = pureGoods x y := cutterOrder_pure x y i
  have hnative (k : Agent) : twoClanAnchors x y (e k) = twoClanAnchors a b k :=
    congrFun (cutterOrder_native x y i) k
  have paid_transport (k : Agent) (T : Finset Good) :
      NativePaidPair w (twoClanAnchors a b) (pureGoods a b) k T ↔
        NativePaidPair v (twoClanAnchors x y) (pureGoods x y) (e k) T := by
    change (T ⊆ pureGoods a b ∧ T.card = 2 ∧
      v (e k) (twoClanAnchors a b k) ≤ value v (e k) T) ↔
      (T ⊆ pureGoods x y ∧ T.card = 2 ∧
      v (e k) (twoClanAnchors x y (e k)) ≤ value v (e k) T)
    rw [hL,← hnative k]
  have hn' : Nonnegative w := fun k g => hn (e k) g
  have hp' (k : Agent) : Favorite w k (twoClanAnchors a b k) := by
    intro g
    have hh := hp (e k) g
    simpa only [hnative] using hh
  have hcross' : ¬ CrossStaffed w (twoClanAnchors a b) (pureGoods a b) := by
    rintro ⟨k,l,hkl,P,Q,hP,hQ,hPQ⟩
    exact hcross ⟨e k,e l,fun hh => hkl (e.injective hh),P,Q,
      (paid_transport k P).mp hP,(paid_transport l Q).mp hQ,hPQ⟩
  have hown' : OwnInternalMatching w (twoClanAnchors a b) (pureGoods a b) 0 := by
    obtain ⟨P,Q,hP,hQ,hPQ⟩ := hi
    refine ⟨P,Q,(paid_transport 0 P).mpr ?_,(paid_transport 0 Q).mpr ?_,hPQ⟩
    · simpa only [he0] using hP
    · simpa only [he0] using hQ
  exact unpermute_rows_complete_efx e
    (complete_internal_matching_zero hn' hab hp' hcross' hown')

/-- Exact unique-internal-row entrance used by the full two-clan router. -/
theorem complete_sole_internal_matching
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (hcross : ¬ CrossStaffed v (twoClanAnchors x y) (pureGoods x y))
    (hown : ∃! i, OwnInternalMatching v (twoClanAnchors x y) (pureGoods x y) i) :
    HasCompleteEFX v :=
  complete_of_internal_matching hn hxy hp hcross hown.exists

end Pro22TwoClans
