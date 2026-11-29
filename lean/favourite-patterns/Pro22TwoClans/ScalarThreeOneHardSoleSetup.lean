import Pro22TwoClans.ScalarThreeOneQuotes

/-!
# Hard 3+1, sole S veto, disjoint source cones

This is the entrance of the pinned sole-veto disjoint manuscript.
The physical stock is C+A, D+t, F, G, with v free.  The strict graph
is supplied by the exhaustive topology router; all further prices are
derived from actual old receipts and exact-four maximality.

                                                          
-/

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

structure HardSoleContext (w : Valuation) (B : Finset Good)
    (base : Agent → Good) (low : Fin 5 → Good) (lower : Agent → ℝ)
    (X : Agent → Finset Good) : Prop where
  old : ScalarThreeOneContext w B base low lower X
  hardC : value w 2 (X 2) < price w base low 2 0 {4}
  hardD : value w 0 (X 0) < price w base low 0 1 {4}
  soleD : ∀ i, i ≠ 0 → price w base low i 1 {4} ≤ value w i (X i)
  graph : ∀ i j, StrictWholeEnvy w X i j ↔
    (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2)

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : HardSoleContext w B base low lower X)

include h

theorem HardSoleContext.receipt (i : Agent) :
    value w i (X i) = price w base low i i (threeOneTails i) := h.old.old_price i i

theorem HardSoleContext.old_budget (i j : Agent)
    (hij : ¬ ((i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2))) :
    value w i (X j) ≤ value w i (X i) := by
  exact le_of_not_gt (fun he => hij ((h.graph i j).mp he))

theorem HardSoleContext.S_gain :
    price w base low 0 0 {0,1,2} < w 0 (base 3) := by
  have hh := (h.graph 0 3).mpr (Or.inl ⟨rfl,rfl⟩)
  change value w 0 (X 0) < value w 0 (X 3) at hh
  simpa [h.old.old_price,threeOneTails,price] using hh

theorem HardSoleContext.T_gain :
    price w base low 1 1 {3} < w 1 (base 2) := by
  have hh := (h.graph 1 2).mpr (Or.inr ⟨rfl,rfl⟩)
  change value w 1 (X 1) < value w 1 (X 2) at hh
  simpa [h.old.old_price,threeOneTails,price] using hh

theorem HardSoleContext.S_reaches_J :
    Relation.ReflTransGen (StrictWholeEnvy w X) 0 3 :=
  Relation.ReflTransGen.single ((h.graph 0 3).mpr (Or.inl ⟨rfl,rfl⟩))

theorem HardSoleContext.T_reaches_I :
    Relation.ReflTransGen (StrictWholeEnvy w X) 1 2 :=
  Relation.ReflTransGen.single ((h.graph 1 2).mpr (Or.inr ⟨rfl,rfl⟩))

theorem HardSoleContext.no_S_I :
    ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 0 2 := by
  exact h.old.no_reachable_C_quote 2 ∅ (by simp) (by simp)
    (by simpa using h.hardC) (by simpa using h.old.simple_heads 0 (Or.inl rfl) 4)

theorem HardSoleContext.no_T_S :
    ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 1 0 := by
  intro hr
  exact (by decide : (1 : Agent) ≠ 0)
    (source_reachable_only_itself w X 1 0 h.old.source_zero hr)

theorem HardSoleContext.no_T_J :
    ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 1 3 := by
  intro hr
  let e : Equiv.Perm Agent := Equiv.swap 0 1
  have he2 : e 2 = 2 := by decide
  have he3 : e 3 = 3 := by decide
  let E : Agent → Agent → Prop := fun i j => StrictWholeEnvy w X (e i) (e j)
  have h0 (i : Agent) : ¬ E i 0 := by simpa [E,e] using h.old.source_one (e i)
  have h1 (i : Agent) : ¬ E i 1 := by simpa [E,e] using h.old.source_zero (e i)
  have hr' : Relation.ReflTransGen E 0 3 := by
    apply (scalar_reach_rename_iff (StrictWholeEnvy w X) e 0 3).mpr
    simpa [e,he3] using hr
  rcases two_source_reach_three E h0 h1 (by simp [E,StrictWholeEnvy]) hr' with hh | hh
  · have hb : StrictWholeEnvy w X 1 3 := by simpa [E,e,he2,he3] using hh
    simpa using (h.graph 1 3).mp hb
  · have hb : StrictWholeEnvy w X 2 3 := by simpa [E,e,he2,he3] using hh.2
    simpa using (h.graph 2 3).mp hb

theorem HardSoleContext.C_free_on_S (i : Agent)
    (hr : Relation.ReflTransGen (StrictWholeEnvy w X) 0 i) :
    price w base low i 0 {4} ≤ value w i (X i) := by
  by_contra! hh
  exact h.old.no_reachable_C_quote i ∅ (by simp) (by simp)
    (by simpa using hh) (by simpa using h.old.simple_heads 0 (Or.inl rfl) 4) hr

theorem HardSoleContext.force_D_original (i : Agent) (hi : i = 0 ∨ i = 3)
    (a : Fin 5) (ha : a ∈ ({0,1,2} : Finset (Fin 5))) :
    price w base low i 1 {a} ≤ value w i (X i) := by
  by_contra! hbad
  have hT : ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 1 i := by
    rcases hi with rfl | rfl
    · exact h.no_T_S
    · exact h.no_T_J
  obtain ⟨h2i,e,he2,hei,hother⟩ := h.old.cross_paths 2 i h.no_S_I hT
  have ha4 : a ≠ 4 := by fin_cases a <;> simp_all
  exact h.old.no_old_paid_turnover_gain 2 i h2i e he2 hei {4} {a}
    (by simp [ha4,ha4.symm]) (by norm_num)
    (h.old.simple_heads 0 (Or.inl rfl) 4) (h.old.simple_heads 1 (Or.inr rfl) a)
    h.hardC.le hbad.le (Or.inl h.hardC) hother

theorem HardSoleContext.force_plain_C (i : Agent) (hi : i = 1 ∨ i = 2) :
    price w base low i 0 {3} ≤ value w i (X i) := by
  by_contra! hbad
  have hr : Relation.ReflTransGen (StrictWholeEnvy w X) 1 i := by
    rcases hi with rfl | rfl
    · exact Relation.ReflTransGen.refl
    · exact h.T_reaches_I
  obtain ⟨hi0,e,hei,he0,hother⟩ := h.old.cross_T_root i hr
  exact h.old.no_old_paid_turnover_gain i 0 hi0 e hei he0 {3} {4}
    (by decide) (by norm_num)
    (h.old.simple_heads 0 (Or.inl rfl) 3) (h.old.simple_heads 1 (Or.inr rfl) 4)
    hbad.le h.hardD.le (Or.inr h.hardD) hother

theorem HardSoleContext.free_gt_t_S : w 0 (low 3) < w 0 (low 4) := by
  have hd := h.old.source_budget 0 1 (Or.inr rfl)
  have hh := h.hardD
  simp [price,threeOneTails] at hd hh
  linarith

theorem HardSoleContext.free_gt_original_S (a : Fin 5)
    (ha : a ∈ ({0,1,2} : Finset (Fin 5))) : w 0 (low a) < w 0 (low 4) := by
  have hd := h.force_D_original 0 (Or.inl rfl) a ha
  have hh := h.hardD
  simp [price] at hd hh
  linarith

theorem HardSoleContext.free_gt_original_sum_I :
    (∑ a ∈ ({0,1,2} : Finset (Fin 5)), w 2 (low a)) < w 2 (low 4) := by
  have hd := h.old.source_budget 2 0 (Or.inl rfl)
  have hh := h.hardC
  simp [price,threeOneTails] at hd hh ⊢
  linarith

theorem HardSoleContext.free_gt_original_I (a : Fin 5)
    (ha : a ∈ ({0,1,2} : Finset (Fin 5))) : w 2 (low a) < w 2 (low 4) := by
  have hs : w 2 (low a) ≤ ∑ b ∈ ({0,1,2} : Finset (Fin 5)), w 2 (low b) :=
    Finset.single_le_sum (fun b _ => h.old.nonnegative 2 (low b)) ha
  exact hs.trans_lt h.free_gt_original_sum_I

theorem HardSoleContext.free_gt_t_I : w 2 (low 3) < w 2 (low 4) := by
  have hd := h.force_plain_C 2 (Or.inr rfl)
  have hh := h.hardC
  simp [price] at hd hh
  linarith

theorem HardSoleContext.D_gt_C_S : w 0 (base 0) < w 0 (base 1) := by
  have hc := h.C_free_on_S 0 Relation.ReflTransGen.refl
  have hd := h.hardD
  simp [price] at hc hd
  linarith

theorem HardSoleContext.C_gt_D_I : w 2 (base 1) < w 2 (base 0) := by
  have hd := h.soleD 2 (by decide)
  have hc := h.hardC
  simp [price] at hc hd
  linarith

theorem HardSoleContext.C_free (i : Agent) (hi : i ≠ 2) :
    price w base low i 0 {4} ≤ value w i (X i) := by
  fin_cases i
  · exact h.C_free_on_S 0 Relation.ReflTransGen.refl
  · have hh := h.force_plain_C 1 (Or.inl rfl)
    have hv := h.old.simple_pad_ge_free
    simp [price] at hh ⊢
    linarith
  · exact False.elim (hi rfl)
  · exact h.C_free_on_S 3 h.S_reaches_J

theorem HardSoleContext.plain_C (i : Agent) (hi : i ≠ 3) :
    price w base low i 0 {3} ≤ value w i (X i) := by
  fin_cases i
  · have hh := h.C_free 0 (by decide)
    have hv := h.free_gt_t_S
    simp [price] at hh ⊢
    linarith
  · exact h.force_plain_C 1 (Or.inl rfl)
  · exact h.force_plain_C 2 (Or.inr rfl)
  · exact False.elim (hi rfl)

theorem HardSoleContext.D_original (i : Agent) (hi : i ≠ 1)
    (a : Fin 5) (ha : a ∈ ({0,1,2} : Finset (Fin 5))) :
    price w base low i 1 {a} ≤ value w i (X i) := by
  fin_cases i
  · exact h.force_D_original 0 (Or.inl rfl) a ha
  · exact False.elim (hi rfl)
  · have hh := h.soleD 2 (by decide)
    have hv := h.free_gt_original_I a ha
    simp [price] at hh ⊢
    linarith
  · exact h.force_D_original 3 (Or.inr rfl) a ha

/-- The independent packet checker retains every physical deletion. -/
theorem HardSoleContext.finish_layout
    (e : Agent → Agent) (he : Function.Bijective e) (K : Agent → Finset (Fin 5))
    (hdis : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hsize : (∑ i : Agent, (K i).card) = 5)
    (hpaid : ∀ i j, i ≠ j → ∀ a ∈ K j,
      price w base low i (e j) ((K j).erase a) ≤ price w base low i (e i) (K i)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  have hY := h.old.inventory.layoutBy e he K hdis
  exact ⟨scalarLayoutBy base low e K,h.old.inventory.layoutBy_complete e he K hdis hsize,
    layout_efx h.old.inventory w h.old.nonnegative h.old.premium e K hpaid,hY.cores⟩

end

end Pro22TwoClans
