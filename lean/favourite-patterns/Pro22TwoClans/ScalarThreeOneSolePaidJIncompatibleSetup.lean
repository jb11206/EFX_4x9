import Pro22TwoClans.ScalarThreeOneSolePaidJSetup

/-! The incompatible J-small-guard family.  The failing remainder is
slot 1, and is proved to be the unique actual I first-depth witness.
All additional invoices are derived from that physical witness.
                                          -/

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

structure SolePaidJIncompatibleContext (w : Valuation) (B : Finset Good)
    (base : Agent → Good) (low : Fin 5 → Good) (lower : Agent → ℝ)
    (X : Agent → Finset Good) : Prop where
  j : SolePaidJContext w B base low lower X
  fails : w 0 (base 3) < price w base low 0 1 {1}

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : SolePaidJIncompatibleContext w B base low lower X)

include h

abbrev SolePaidJIncompatibleContext.old : ScalarThreeOneContext w B base low lower X := h.j.old

theorem SolePaidJIncompatibleContext.only_witness (a : Fin 5)
    (ha : a ∈ ({0,1,2} : Finset (Fin 5)))
    (hq : value w 2 (X 2) < price w base low 2 0 {4,a}) : a = 1 := by
  by_contra hne
  have hd := h.j.sole.omitted_D_left a ha hq 1 (by decide) (Ne.symm hne) 0 (Or.inl rfl)
  have hg := h.j.sole.nh.disjoint.S_gain
  exact (not_lt_of_ge (hd.trans hg.le)) h.fails

theorem SolePaidJIncompatibleContext.witness :
    w 2 (base 2) < price w base low 2 0 {4,1} := by
  obtain ⟨a,ha,hq⟩ := h.j.sole.witness
  have he := h.only_witness a ha hq
  simpa [he,h.old.old_price,threeOneTails,price] using hq

theorem SolePaidJIncompatibleContext.other_first_paid (a : Fin 5)
    (ha : a = 0 ∨ a = 2) : price w base low 2 0 {4,a} ≤ w 2 (base 2) := by
  by_contra! hbad
  have hq : value w 2 (X 2) < price w base low 2 0 {4,a} := by
    simpa [h.old.old_price,threeOneTails,price] using hbad
  have he := h.only_witness a (by rcases ha with rfl | rfl <;> decide) hq
  rcases ha with rfl | rfl <;> norm_num at he

theorem SolePaidJIncompatibleContext.omitted_D_left (a : Fin 5)
    (ha : a = 0 ∨ a = 2) (i : Agent) (hi : i = 0 ∨ i = 3) :
    price w base low i 1 {a} ≤ value w i (X i) := by
  apply h.j.sole.omitted_D_left 1 (by decide)
    (by simpa [h.old.old_price,threeOneTails,price] using h.witness) a
    (by rcases ha with rfl | rfl <;> decide)
    (by rcases ha with rfl | rfl <;> decide) i hi

theorem SolePaidJIncompatibleContext.free_le_witness_S :
    w 0 (low 4) ≤ w 0 (low 1) := by
  by_contra! hbad
  have hd := h.j.sole.D_if_S_cheaper 1 (by decide) hbad 0 (Or.inl rfl)
  exact (not_lt_of_ge (hd.trans h.j.sole.nh.disjoint.S_gain.le)) h.fails

/-- The fixed numeric facts used by the finite physical head checks. -/
theorem SolePaidJIncompatibleContext.invoices :
    w 0 (base 3) < price w base low 0 1 {1} ∧
    w 2 (base 2) < price w base low 2 0 {4,1} ∧
    price w base low 2 0 {4,0} ≤ w 2 (base 2) ∧
    price w base low 2 0 {4,2} ≤ w 2 (base 2) ∧
    w 0 (low 4) ≤ w 0 (low 1) ∧
    w 0 (low 0) < w 0 (low 4) ∧
    w 0 (low 2) < w 0 (low 4) ∧
    w 2 (low 0) + w 2 (low 2) < w 2 (low 4) ∧
    w 2 (low 3) < w 2 (low 4) ∧
    w 2 (low 0) < w 2 (low 1) ∧
    w 2 (low 2) < w 2 (low 1) ∧
    price w base low 0 1 {0} ≤ price w base low 0 0 {0,1,2} ∧
    price w base low 0 1 {2} ≤ price w base low 0 0 {0,1,2} ∧
    price w base low 3 1 {0} ≤ w 3 (base 3) ∧
    price w base low 2 1 {0} ≤ w 2 (base 2) ∧
    w 1 (base 0) + w 1 (low 0) ≤ w 1 (base 1) := by
  have haS := h.omitted_D_left 0 (Or.inl rfl) 0 (Or.inl rfl)
  have hcS := h.omitted_D_left 2 (Or.inr rfl) 0 (Or.inl rfl)
  have haJ := h.omitted_D_left 0 (Or.inl rfl) 3 (Or.inr rfl)
  have hS := h.j.sole.S_veto
  have hI := h.witness
  have hCa := h.other_first_paid 0 (Or.inl rfl)
  have hCc := h.other_first_paid 2 (Or.inr rfl)
  have hwhole := h.old.source_budget 2 0 (Or.inl rfl)
  have hsmall := h.j.sole.small_C 2 (by decide) 1 (by decide)
  have hE := h.j.sole.sole_D 2 (by decide)
  have hsmallT := h.j.sole.small_C 1 (by decide) 0 (by decide)
  have hnc := h.old.nonnegative 2 (low 2)
  refine ⟨h.fails,hI,hCa,hCc,h.free_le_witness_S,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp [h.old.old_price,threeOneTails,price] at haS hcS haJ hS hI hCa hCc hwhole hsmall hE hsmallT ⊢
  all_goals linarith

end

macro "sole_incompatible_prices " h:term " at " i:term : tactic =>
  `(tactic| (sole_j_prices (($h).j) at $i) <;>
    rcases ($h).invoices with
      ⟨sicBad,sicI,sicCa,sicCc,sicvb,sicav,siccv,sicvac,sictv,sicab,siccb,
        sicDaS,sicDcS,sicDaJ,sicDaI,sicDCaT⟩)

end Pro22TwoClans
