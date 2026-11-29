import Pro22TwoClans.ScalarThreeOneNoHardSole
import Pro22TwoClans.ScalarThreeOneSolePaidAtomsAstra

/-!
# No-hard sole-S, paid plain C+t at J

The actual depth-one witness remains an explicit physical original.
Every S small-C guard is derived from its own-source reset exclusion;
the manuscript's S-small-guard-failure branch is therefore impossible
under this complete no-hard entrance.  Omitted D invoices are charged
only after producing an actual compatible C witness.

                                         
-/

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

theorem NoHardThreeOneContext.permute_originals
    {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : NoHardThreeOneContext w B base low lower X)
    (e : Equiv.Perm (Fin 5)) (he3 : e 3 = 3) (he4 : e 4 = 4) :
    NoHardThreeOneContext w B base (fun k => low (e k)) lower X := by
  exact ⟨⟨h.disjoint.old.permute_originals e he3 he4,h.disjoint.graph⟩,
    fun i => by simpa [price,he4] using h.free_paid i⟩

structure SolePaidContext (w : Valuation) (B : Finset Good)
    (base : Agent → Good) (low : Fin 5 → Good) (lower : Agent → ℝ)
    (X : Agent → Finset Good) : Prop where
  nh : NoHardThreeOneContext w B base low lower X
  S_veto : value w 0 (X 0) < price w base low 0 1 {4}
  sole_D : ∀ i, i ≠ 0 → price w base low i 1 {4} ≤ value w i (X i)
  plain_J : price w base low 3 0 {3} ≤ w 3 (base 3)
  witness : ∃ a ∈ ({0,1,2} : Finset (Fin 5)),
    value w 2 (X 2) < price w base low 2 0 {4,a}

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : SolePaidContext w B base low lower X)

include h

abbrev SolePaidContext.old : ScalarThreeOneContext w B base low lower X := h.nh.disjoint.old

theorem SolePaidContext.receipt (i : Agent) :
    value w i (X i) = price w base low i i (threeOneTails i) := h.old.old_price i i

theorem SolePaidContext.plain_C (i : Agent) :
    price w base low i 0 {3} ≤ value w i (X i) := by
  fin_cases i
  · exact h.nh.plain_at_D_veto 0 h.S_veto
  · exact h.nh.plain_right 0 (Or.inl rfl) h.S_veto 1 (Or.inl rfl)
  · exact h.nh.plain_right 0 (Or.inl rfl) h.S_veto 2 (Or.inr rfl)
  · simpa [h.receipt,threeOneTails,price] using h.plain_J

theorem SolePaidContext.small_C (i : Agent) (hi : i ≠ 3)
    (a : Fin 5) (ha : a ∈ ({0,1,2} : Finset (Fin 5))) :
    price w base low i 0 {3,a} ≤ value w i (X i) := by
  have hp (r : Agent) (hr : r = 0 ∨ r = 3) (hr0 : r ≠ 0) :
      price w base low r 0 {3} ≤ w r (base 3) := by
    rcases hr with rfl | rfl
    · exact False.elim (hr0 rfl)
    · exact h.plain_J
  fin_cases i
  · exact h.nh.small_at_D_veto 0 (Or.inl rfl) h.S_veto a ha
  · exact h.nh.small_right 0 (Or.inl rfl) h.S_veto hp a ha 1 (Or.inl rfl)
  · exact h.nh.small_right 0 (Or.inl rfl) h.S_veto hp a ha 2 (Or.inr rfl)
  · exact False.elim (hi rfl)

theorem SolePaidContext.D_raw_I : w 2 (base 1) ≤ value w 2 (X 0) := by
  obtain ⟨a,ha,hq⟩ := h.witness
  have hh := h.nh.witness_raw_D 2 (Or.inr rfl) {a} (by simpa using ha) (by simpa using hq)
  have hm := h.old.price_mono 2 0 (show ({a} : Finset (Fin 5)) ⊆ {0,1,2} by simpa using ha)
  simpa [h.old.old_price,threeOneTails] using hh.le.trans hm

theorem SolePaidContext.omitted_D_left
    (a : Fin 5) (ha : a ∈ ({0,1,2} : Finset (Fin 5)))
    (hq : value w 2 (X 2) < price w base low 2 0 {4,a})
    (r : Fin 5) (hr : r ∈ ({0,1,2} : Finset (Fin 5))) (hra : r ≠ a) :
    ∀ j, j = 0 ∨ j = 3 → price w base low j 1 {r} ≤ value w j (X j) := by
  have ha4 : a ≠ 4 := by fin_cases a <;> simp_all
  have hr4 : r ≠ 4 := by fin_cases r <;> simp_all
  exact h.nh.disjoint.force_D 2 (Or.inr rfl) {4,a} {r}
    (by simp [hra,hra.symm,hr4,hr4.symm]) (by simp [ha4,ha4.symm]) hq
    (h.old.C_first_heads h.nh.free_paid a ha) (h.old.simple_heads 1 (Or.inr rfl) r)

theorem SolePaidContext.some_D_J :
    ∃ r ∈ ({0,1,2} : Finset (Fin 5)), price w base low 3 1 {r} ≤ w 3 (base 3) := by
  obtain ⟨a,ha,hq⟩ := h.witness
  by_cases ha0 : a = 0
  · refine ⟨1,by decide,?_⟩
    have hh := h.omitted_D_left a ha hq 1 (by decide) (by simpa [ha0]) 3 (Or.inr rfl)
    simpa [h.receipt,threeOneTails,price] using hh
  · refine ⟨0,by decide,?_⟩
    have hh := h.omitted_D_left a ha hq 0 (by decide) (Ne.symm ha0) 3 (Or.inr rfl)
    simpa [h.receipt,threeOneTails,price] using hh

theorem SolePaidContext.cheapest_D_J (r : Fin 5)
    (hmin : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), w 3 (low r) ≤ w 3 (low a)) :
    price w base low 3 1 {r} ≤ w 3 (base 3) := by
  obtain ⟨a,ha,hh⟩ := h.some_D_J
  have hm := hmin a ha
  simp [price] at hh ⊢
  linarith

theorem SolePaidContext.D_if_S_cheaper (r : Fin 5)
    (hr : r ∈ ({0,1,2} : Finset (Fin 5))) (hcheap : w 0 (low r) < w 0 (low 4)) :
    ∀ j, j = 0 ∨ j = 3 → price w base low j 1 {r} ≤ value w j (X j) :=
  h.nh.D_original_if_S_cheaper r hr hcheap

theorem SolePaidContext.permute_originals
    (e : Equiv.Perm (Fin 5)) (he3 : e 3 = 3) (he4 : e 4 = 4) :
    SolePaidContext w B base (fun k => low (e k)) lower X := by
  refine ⟨h.nh.permute_originals e he3 he4,?_,?_,?_,?_⟩
  · simpa [price,he4] using h.S_veto
  · intro i hi
    simpa [price,he4] using h.sole_D i hi
  · simpa [price,he3] using h.plain_J
  · obtain ⟨a,ha,hq⟩ := h.witness
    have h3 : e.symm a ≠ 3 := by
      intro hh
      have he : a = 3 := by simpa only [Equiv.apply_symm_apply,he3] using congrArg e hh
      fin_cases a <;> simp_all
    have h4 : e.symm a ≠ 4 := by
      intro hh
      have he : a = 4 := by simpa only [Equiv.apply_symm_apply,he4] using congrArg e hh
      fin_cases a <;> simp_all
    have hm : e.symm a ∈ ({0,1,2} : Finset (Fin 5)) := by
      have hh : e.symm a = 0 ∨ e.symm a = 1 ∨ e.symm a = 2 := by omega
      simpa using hh
    refine ⟨e.symm a,hm,?_⟩
    have ha4 : a ≠ 4 := by fin_cases a <;> simp_all
    simpa [price,h4,h4.symm,ha4,ha4.symm,he4] using hq

/-- A compact list of proved scalar invoices, expanded at the actual
observer before each finite physical head check. -/
theorem SolePaidContext.row_prices (i : Agent) :
    (0 ≤ w i (base 0)) ∧ (0 ≤ w i (base 1)) ∧
    (0 ≤ w i (base 2)) ∧ (0 ≤ w i (base 3)) ∧
    (0 ≤ w i (low 0)) ∧ (0 ≤ w i (low 1)) ∧ (0 ≤ w i (low 2)) ∧
    (0 ≤ w i (low 3)) ∧ (0 ≤ w i (low 4)) ∧
    price w base low i 0 {0,1,2} ≤ price w base low i i (threeOneTails i) ∧
    price w base low i 1 {3} ≤ price w base low i i (threeOneTails i) ∧
    (i ≠ 1 → w i (base 2) ≤ price w base low i i (threeOneTails i)) ∧
    (i ≠ 0 → w i (base 3) ≤ price w base low i i (threeOneTails i)) ∧
    price w base low i 0 {4} ≤ price w base low i i (threeOneTails i) ∧
    (i ≠ 0 → price w base low i 1 {4} ≤ price w base low i i (threeOneTails i)) ∧
    price w base low i 0 {3} ≤ price w base low i i (threeOneTails i) ∧
    (i = 0 ∨ i = 3 → price w base low i 0 {4,0} ≤ price w base low i i (threeOneTails i)) ∧
    (i = 0 ∨ i = 3 → price w base low i 0 {4,1} ≤ price w base low i i (threeOneTails i)) ∧
    (i = 0 ∨ i = 3 → price w base low i 0 {4,2} ≤ price w base low i i (threeOneTails i)) ∧
    (i ≠ 3 → price w base low i 0 {3,0} ≤ price w base low i i (threeOneTails i)) ∧
    (i ≠ 3 → price w base low i 0 {3,1} ≤ price w base low i i (threeOneTails i)) ∧
    (i ≠ 3 → price w base low i 0 {3,2} ≤ price w base low i i (threeOneTails i)) ∧
    (i = 0 → price w base low i 0 {0,1,2} < w i (base 3)) ∧
    (i = 1 → price w base low i 1 {3} < w i (base 2)) ∧
    (i = 0 → price w base low i 0 {0,1,2} < price w base low i 1 {4}) ∧
    (i = 0 → w i (low 3) < w i (low 4)) ∧
    (i = 1 → w i (low 4) ≤ w i (low 3)) ∧
    (i = 2 → w i (base 1) ≤ price w base low i 0 {0,1,2}) := by
  refine ⟨h.old.nonnegative i _,h.old.nonnegative i _,h.old.nonnegative i _,
    h.old.nonnegative i _,h.old.nonnegative i _,h.old.nonnegative i _,
    h.old.nonnegative i _,h.old.nonnegative i _,h.old.nonnegative i _,?_,?_,?_,?_,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [h.receipt,threeOneTails] using h.old.source_budget i 0 (Or.inl rfl)
  · simpa [h.receipt,threeOneTails] using h.old.source_budget i 1 (Or.inr rfl)
  · intro hi
    simpa [h.receipt,h.old.old_price,threeOneTails,price] using h.nh.disjoint.old_budget i 2 (by simp [hi])
  · intro hi
    simpa [h.receipt,h.old.old_price,threeOneTails,price] using h.nh.disjoint.old_budget i 3 (by simp [hi])
  · simpa [h.receipt] using h.nh.free_paid i
  · intro hi
    simpa [h.receipt] using h.sole_D i hi
  · simpa [h.receipt] using h.plain_C i
  · intro hi
    simpa [h.receipt] using h.nh.first_left i hi 0 (by decide)
  · intro hi
    simpa [h.receipt] using h.nh.first_left i hi 1 (by decide)
  · intro hi
    simpa [h.receipt] using h.nh.first_left i hi 2 (by decide)
  · intro hi
    simpa [h.receipt] using h.small_C i hi 0 (by decide)
  · intro hi
    simpa [h.receipt] using h.small_C i hi 1 (by decide)
  · intro hi
    simpa [h.receipt] using h.small_C i hi 2 (by decide)
  · rintro rfl
    simpa [h.receipt,threeOneTails] using h.nh.disjoint.S_gain
  · rintro rfl
    simpa [h.receipt,threeOneTails] using h.nh.disjoint.T_gain
  · rintro rfl
    simpa [h.receipt,threeOneTails] using h.S_veto
  · rintro rfl; exact h.nh.free_gt_pad_at_D_veto 0 h.S_veto
  · rintro rfl; exact h.old.simple_pad_ge_free
  · rintro rfl
    simpa [h.old.old_price,threeOneTails] using h.D_raw_I

end

macro "sole_paid_prices " h:term " at " i:term : tactic =>
  `(tactic| rcases ($h).row_prices $i with
    ⟨spn0,spn1,spn2,spn3,spl0,spl1,spl2,spl3,spl4,
      spC,spD,spF,spG,spCv,spDv,spCt,spv0,spv1,spv2,
      spt0,spt1,spt2,spSG,spTF,spSE,spvt,sptv,spDI⟩)

end Pro22TwoClans
