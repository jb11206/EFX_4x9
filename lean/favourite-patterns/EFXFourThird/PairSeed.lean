import EFXFourThird.Core

/-!
  Selector, literal seed guards, and the Pareto contradiction from
  four-paired-floors-complete.md in the exact pinned folder 04 route.
  This module does not yet prove completion of a pair seed.
-/

namespace EFXFourThird

open EFXThirdMethod.Foundation
set_option maxRecDepth 2500

/-- Four disjoint native pairs and one actual unassigned physical label. -/
structure PairSeed (v : Valuation) (p : Agent → Good)
    (P : Agent → Finset Good) (g : Good) : Prop where
  size : ∀ i, (P i).card = 2
  free : ∀ i, g ∉ P i
  otherOwned : ∀ a, a ≠ g → ∃! i, a ∈ P i
  native : ∀ i, v i (p i) ≤ value v i (P i)

theorem pair_seed_efx (v : Valuation) (hn : Nonnegative v)
    (p : Agent → Good) (hp : ∀ i, Favorite v i (p i))
    (P : Agent → Finset Good) (g : Good) (hs : PairSeed v p P g) :
    LiteralEFX v P := by
  intro i j a ha
  exact (small_bundle_head_le_favorite v hn i (p i) (hp i)
    (P j) (by rw [hs.size j]) a ha).trans (hs.native i)

def totalReceipt (v : Valuation) (P : Agent → Finset Good) : ℝ :=
  ∑ i : Agent, value v i (P i)

/-- The pinned first objective and its stated tie-break. -/
structure PriorityMaximal (v : Valuation) (p : Agent → Good)
    (r : Agent) (P : Agent → Finset Good) (g : Good) : Prop where
  seed : PairSeed v p P g
  priority : ∀ Q t, PairSeed v p Q t → value v r (Q r) ≤ value v r (P r)
  total : ∀ Q t, PairSeed v p Q t → value v r (Q r) = value v r (P r) →
    totalReceipt v Q ≤ totalReceipt v P

theorem exists_priority_maximal
    (v : Valuation) (p : Agent → Good) (r : Agent)
    (P0 : Agent → Finset Good) (g0 : Good)
    (h0 : PairSeed v p P0 g0) :
    ∃ P g, PriorityMaximal v p r P g := by
  classical
  letI : Fintype ((Agent → Finset Good) × Good) := Fintype.ofFinite _
  let Candidates : Finset ((Agent → Finset Good) × Good) :=
    Finset.univ.filter (fun c => PairSeed v p c.1 c.2)
  have hCandidate : ∀ c : (Agent → Finset Good) × Good,
      c ∈ Candidates ↔ PairSeed v p c.1 c.2 := by
    intro c
    simp [Candidates]
  have hC : Candidates.Nonempty := by
    refine ⟨(P0,g0), ?_⟩
    exact (hCandidate (P0,g0)).mpr h0
  obtain ⟨c0, hc0, hpriority⟩ := Finset.exists_max_image Candidates
    (fun c => value v r (c.1 r)) hC
  let Winners := Candidates.filter (fun c => value v r (c.1 r) = value v r (c0.1 r))
  have hW : Winners.Nonempty := ⟨c0, by simp [Winners, hc0]⟩
  obtain ⟨w, hw, htotal⟩ := Finset.exists_max_image Winners
    (fun c => totalReceipt v c.1) hW
  have hwdata : w ∈ Candidates ∧ value v r (w.1 r) = value v r (c0.1 r) :=
    Finset.mem_filter.mp hw
  refine ⟨w.1, w.2, ?_, ?_, ?_⟩
  · exact (hCandidate w).mp hwdata.1
  · intro Q t hQ
    rw [hwdata.2]
    exact hpriority (Q,t) ((hCandidate (Q,t)).mpr hQ)
  · intro Q t hQ heq
    have hQwin : (Q,t) ∈ Winners := by
      apply Finset.mem_filter.mpr
      exact ⟨(hCandidate (Q,t)).mpr hQ, heq.trans hwdata.2⟩
    exact htotal (Q,t) hQwin

theorem no_strict_pareto
    {v : Valuation} {p : Agent → Good} {r : Agent}
    {P Q : Agent → Finset Good} {g t : Good}
    (hmax : PriorityMaximal v p r P g) (hnew : PairSeed v p Q t)
    (hle : ∀ i, value v i (P i) ≤ value v i (Q i))
    (hlt : ∃ i, value v i (P i) < value v i (Q i)) : False := by
  have heq : value v r (Q r) = value v r (P r) :=
    le_antisymm (hmax.priority Q t hnew) (hle r)
  have htot := hmax.total Q t hnew heq
  obtain ⟨i, hi⟩ := hlt
  have hs : totalReceipt v P < totalReceipt v Q := by
    unfold totalReceipt
    apply Finset.sum_lt_sum (fun i _ => hle i)
    exact ⟨i, Finset.mem_univ i, hi⟩
  exact (not_lt_of_ge htot) hs

end EFXFourThird
