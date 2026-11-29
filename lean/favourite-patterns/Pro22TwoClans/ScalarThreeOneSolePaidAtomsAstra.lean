import Pro22TwoClans.ScalarThreeOneHardCrossBudgets

/-! The sole-paid disjoint scalar branch needs only this literal quote
and an exact tie-ordered minimum of the three physical originals.
No hard-cross completion is a prerequisite. -/

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

abbrev solePaidQuadHead (w : Valuation) (low : Fin 5 → Good) (X : Agent → Finset Good)
    (i : Agent) (r : Fin 5) : ℝ :=
  value w i (X 0) + w i (low 3) - w i (low r)

theorem exists_sole_paid_original_min (w : Valuation) (low : Fin 5 → Good) (i : Agent) :
    ∃ a ∈ ({0,1,2} : Finset (Fin 5)),
      (∀ b ∈ ({0,1,2} : Finset (Fin 5)), w i (low a) ≤ w i (low b)) ∧
      (∀ b ∈ ({0,1,2} : Finset (Fin 5)), w i (low b) = w i (low a) → low a ≤ low b) := by
  classical
  let A : Finset (Fin 5) := {0,1,2}
  obtain ⟨m,hm,hmin⟩ := Finset.exists_min_image A (fun k => w i (low k)) (by simp [A])
  let T := A.filter (fun k => w i (low k) = w i (low m))
  have hT : T.Nonempty := ⟨m,by simp [T,hm]⟩
  obtain ⟨a,ha,hphys⟩ := Finset.exists_min_image T low hT
  have haA := (Finset.mem_filter.mp ha).1
  have hae := (Finset.mem_filter.mp ha).2
  refine ⟨a,haA,?_,?_⟩
  · intro b hb
    rw [hae]
    exact hmin b hb
  · intro b hb he
    exact hphys b (Finset.mem_filter.mpr ⟨hb,he.trans hae⟩)

end Pro22TwoClans
