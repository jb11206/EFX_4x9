import Pro4AllShared.AllSharedExceptUnsafeIndirect
import Pro4AllShared.EightGraphIndirectC

/-!
# Whole four-agent all-shared-favorite component

No same-route callback: the original-label indirect-C source theorem
discharges the only open input of the full already checked dispatcher.
All deletion tests range over physical labels, including price zero.
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem unsafe_indirect_graph_verified : IndirectUnsafeGraphTarget := by
  intro v e f X r t B D x p m hn he hf hm
  exact hm.complete_of_indirect_sole_unsafe_bare_graph hn he hf

theorem all_shared_verified : AllSharedTarget :=
  all_shared_of_unsafe_indirect unsafe_indirect_graph_verified

theorem all_shared_verified_canonical
    {v : Valuation} (hn : Nonnegative v)
    (p : Agent → Good) (hp : ∀ i, Canonical v i (p i))
    (hc : imageCard p = 1) : HasCompleteEFX v := by
  obtain ⟨e, he⟩ := normalize_all_shared p hc
  apply all_shared_verified v hn e
  intro i
  simpa only [he i] using (hp i).1

#print axioms safeZeroOne_complete
#print axioms unsafe_indirect_graph_verified
#print axioms all_shared_verified
#print axioms all_shared_verified_canonical

end Pro4AllShared
