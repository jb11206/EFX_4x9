import Pro4AllShared.Basic
import Pro4AllShared.LocalInsertion
import Pro4AllShared.Threshold
import Pro4AllShared.RowPerturbation

/-!
# Shared physical bridges for second-favourite routing

UNCHECKED SOURCE. These are elementary same-route bridges. No existence
theorem from another favourite pattern or another 4x9 route is imported.
-/

namespace Pro4AllShared

open EFXFourThird EFXThirdMethod.Foundation

theorem isLocalFloor_localFloor (v : Valuation) (e : Good) :
    IsLocalFloor v e (localFloor v e) := by
  intro i
  exact ⟨⟨second v e i, second_ne v e i, rfl⟩,
    fun g hg => atom_le_localFloor v e i g hg⟩

theorem common_second_asymmetric_context
    {v : Valuation} {e h : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hh : ∀ i, SecondFavorite v e i h) (o : Agent) :
    AsymmetricContext v e h o (localFloor v e) := by
  refine ⟨hn, (hh o).1.symm, he, localFloor_le_favorite he,
    atom_le_localFloor v e, ?_⟩
  intro i _
  exact second_price (hh i)

theorem liftRow_secondFavorite_iff
    (v : Valuation) (o : Agent) (ε : ℝ) (e : Good) (i : Agent) (h : Good) :
    SecondFavorite (liftRow v o ε) e i h ↔ SecondFavorite v e i h := by
  simp only [SecondFavorite, liftRow_atom_le_iff]

theorem liftRow_canonicalSecond_iff
    (v : Valuation) (o : Agent) (ε : ℝ) (e : Good) (i : Agent) (h : Good) :
    CanonicalSecond (liftRow v o ε) e i h ↔ CanonicalSecond v e i h := by
  simp only [CanonicalSecond, liftRow_secondFavorite_iff]

/-- Uniform row lifting retains the fixed physical second-favourite label,
even when several physical goods tie at the maximum. -/
theorem liftRow_second_eq
    (v : Valuation) (o : Agent) (ε : ℝ) (e : Good) (i : Agent) :
    second (liftRow v o ε) e i = second v e i := by
  apply canonical_second_unique
  · exact (liftRow_canonicalSecond_iff v o ε e i _).mp
      (second_spec (liftRow v o ε) e i)
  · exact second_spec v e i

end Pro4AllShared
