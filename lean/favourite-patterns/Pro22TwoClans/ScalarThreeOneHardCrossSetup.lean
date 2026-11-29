import Pro22TwoClans.ScalarThreeOneQuotes

/-!
# The hard crossed 3+1 source topology

The only extra data are the two actual strict quotes at the old bare
rows.  Source exclusions derive the disjoint arcs S→J and T→I; neither
the topology nor its price consequences are assumed as a repair oracle.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

structure HardCrossContext (w : Valuation) (B : Finset Good)
    (base : Agent → Good) (low : Fin 5 → Good) (lower : Agent → ℝ)
    (X : Agent → Finset Good) : Prop where
  old : ScalarThreeOneContext w B base low lower X
  hardC : value w 2 (X 2) < price w base low 2 0 {4}
  hardD : value w 3 (X 3) < price w base low 3 1 {4}

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : HardCrossContext w B base low lower X)

include h

theorem HardCrossContext.no_S_I :
    ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 0 2 := by
  exact h.old.no_reachable_C_quote 2 ∅ (by simp) (by simp)
    (by simpa using h.hardC) (by simpa using h.old.simple_heads 0 (Or.inl rfl) 4)

theorem HardCrossContext.no_T_J :
    ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 1 3 :=
  h.old.no_reachable_D_quote 3 h.hardD

theorem HardCrossContext.S_reaches_J :
    Relation.ReflTransGen (StrictWholeEnvy w X) 0 3 :=
  (h.old.source_reach 3).resolve_right h.no_T_J

theorem HardCrossContext.T_reaches_I :
    Relation.ReflTransGen (StrictWholeEnvy w X) 1 2 :=
  (h.old.source_reach 2).resolve_left h.no_S_I

theorem HardCrossContext.arrow_SJ : StrictWholeEnvy w X 0 3 := by
  rcases two_source_reach_three (StrictWholeEnvy w X) h.old.source_zero h.old.source_one
      (by simp [StrictWholeEnvy]) h.S_reaches_J with hh | hh
  · exact hh
  · exact False.elim (h.no_S_I (Relation.ReflTransGen.single hh.1))

theorem HardCrossContext.arrow_TI : StrictWholeEnvy w X 1 2 := by
  let e : Equiv.Perm Agent := Equiv.swap 0 1
  have he2 : e 2 = 2 := by decide
  have he3 : e 3 = 3 := by decide
  let E : Agent → Agent → Prop := fun i j => StrictWholeEnvy w X (e i) (e j)
  have h0 (i : Agent) : ¬ E i 0 := by simpa [E,e] using h.old.source_one (e i)
  have h1 (i : Agent) : ¬ E i 1 := by simpa [E,e] using h.old.source_zero (e i)
  have hr : Relation.ReflTransGen E 0 2 := by
    apply (scalar_reach_rename_iff (StrictWholeEnvy w X) e 0 2).mpr
    simpa [he2,e] using h.T_reaches_I
  rcases two_source_reach_two E h0 h1 (by simp [E,e,StrictWholeEnvy]) hr with hh | hh
  · simpa [E,he2,he3,e] using hh
  · have he : StrictWholeEnvy w X 1 3 := by simpa [E,he2,he3,e] using hh.1
    exact False.elim (h.no_T_J (Relation.ReflTransGen.single he))

theorem HardCrossContext.graph (i j : Agent) :
    StrictWholeEnvy w X i j ↔ (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) := by
  have h02 : ¬ StrictWholeEnvy w X 0 2 := fun he => h.no_S_I (Relation.ReflTransGen.single he)
  have h13 : ¬ StrictWholeEnvy w X 1 3 := fun he => h.no_T_J (Relation.ReflTransGen.single he)
  have h23 : ¬ StrictWholeEnvy w X 2 3 := fun he =>
    h.no_T_J (Relation.ReflTransGen.tail h.T_reaches_I he)
  have h32 : ¬ StrictWholeEnvy w X 3 2 := fun he =>
    h.no_S_I (Relation.ReflTransGen.tail h.S_reaches_J he)
  have hz := h.old.source_zero
  have ho := h.old.source_one
  have ha := h.arrow_SJ
  have hb := h.arrow_TI
  fin_cases i <;> fin_cases j <;> simp_all [StrictWholeEnvy]
  all_goals first | exact le_of_not_gt (hz _) | exact le_of_not_gt (ho _)

theorem HardCrossContext.old_budget (i j : Agent)
    (hij : ¬ ((i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2))) :
    value w i (X j) ≤ value w i (X i) := by
  apply le_of_not_gt
  intro he
  exact hij ((h.graph i j).mp he)

theorem HardCrossContext.sink_budget (i : Agent) (hi : i = 2 ∨ i = 3) (j : Agent) :
    value w i (X j) ≤ value w i (X i) := by
  apply h.old_budget
  rcases hi with rfl | rfl <;> simp

theorem HardCrossContext.receipt (i : Agent) :
    value w i (X i) = price w base low i i (threeOneTails i) := h.old.old_price i i

theorem HardCrossContext.S_gain :
    price w base low 0 0 {0,1,2} < w 0 (base 3) := by
  have hh := h.arrow_SJ
  change value w 0 (X 0) < value w 0 (X 3) at hh
  simpa [h.old.old_price,threeOneTails,price] using hh

theorem HardCrossContext.T_gain :
    price w base low 1 1 {3} < w 1 (base 2) := by
  have hh := h.arrow_TI
  change value w 1 (X 1) < value w 1 (X 2) at hh
  simpa [h.old.old_price,threeOneTails,price] using hh

theorem HardCrossContext.S_buys_F : w 0 (base 2) ≤ price w base low 0 0 {0,1,2} := by
  simpa [h.old.old_price,threeOneTails,price] using h.old_budget 0 2 (by simp)

theorem HardCrossContext.T_buys_G : w 1 (base 3) ≤ price w base low 1 1 {3} := by
  simpa [h.old.old_price,threeOneTails,price] using h.old_budget 1 3 (by simp)

theorem HardCrossContext.I_buys_G : w 2 (base 3) ≤ w 2 (base 2) := by
  simpa [h.old.old_price,threeOneTails,price] using h.sink_budget 2 (Or.inl rfl) 3

theorem HardCrossContext.J_buys_F : w 3 (base 2) ≤ w 3 (base 3) := by
  simpa [h.old.old_price,threeOneTails,price] using h.sink_budget 3 (Or.inr rfl) 2

theorem HardCrossContext.C_free_on_S (i : Agent)
    (hr : Relation.ReflTransGen (StrictWholeEnvy w X) 0 i) :
    price w base low i 0 {4} ≤ value w i (X i) := by
  by_contra! hh
  exact h.old.no_reachable_C_quote i ∅ (by simp) (by simp)
    (by simpa using hh) (by simpa using h.old.simple_heads 0 (Or.inl rfl) 4) hr

theorem HardCrossContext.C_free_S :
    price w base low 0 0 {4} ≤ price w base low 0 0 {0,1,2} := by
  simpa [h.receipt,threeOneTails] using h.C_free_on_S 0 Relation.ReflTransGen.refl

theorem HardCrossContext.C_free_J : price w base low 3 0 {4} ≤ w 3 (base 3) := by
  simpa [h.receipt,threeOneTails,price] using h.C_free_on_S 3 h.S_reaches_J

theorem HardCrossContext.D_free_I : price w base low 2 1 {4} ≤ w 2 (base 2) := by
  simpa [h.receipt,threeOneTails,price] using h.old.D_free_paid_on_T 2 h.T_reaches_I

theorem HardCrossContext.C_gt_D_I : w 2 (base 1) < w 2 (base 0) := by
  have hd := h.D_free_I
  have hc := h.hardC
  simp [h.receipt,threeOneTails,price] at hc hd
  linarith

theorem HardCrossContext.D_gt_C_J : w 3 (base 0) < w 3 (base 1) := by
  have hc := h.C_free_J
  have hd := h.hardD
  simp [h.receipt,threeOneTails,price] at hc hd
  linarith

theorem HardCrossContext.free_gt_original_sum_I :
    (∑ a ∈ ({0,1,2} : Finset (Fin 5)), w 2 (low a)) < w 2 (low 4) := by
  have hs := h.old.source_budget 2 0 (Or.inl rfl)
  have hh := h.hardC
  simp only [threeOneTails,Matrix.cons_val_zero,price,Finset.sum_singleton] at hs hh
  linarith

theorem HardCrossContext.free_gt_Tpad_J : w 3 (low 3) < w 3 (low 4) := by
  have hs := h.old.source_budget 3 1 (Or.inr rfl)
  have hh := h.hardD
  simp only [threeOneTails,Matrix.cons_val_one,Matrix.cons_val_zero,price,Finset.sum_singleton] at hs hh
  linarith

theorem HardCrossContext.no_S_reaches_T :
    ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 0 1 := by
  intro hr
  exact (by decide : (0 : Agent) ≠ 1)
    (source_reachable_only_itself w X 0 1 h.old.source_one hr)

theorem HardCrossContext.no_T_reaches_S :
    ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 1 0 := by
  intro hr
  exact (by decide : (1 : Agent) ≠ 0)
    (source_reachable_only_itself w X 1 0 h.old.source_zero hr)

theorem HardCrossContext.force_D_original (i : Agent) (hi : i = 0 ∨ i = 3)
    (a : Fin 5) (ha : a ∈ ({0,1,2} : Finset (Fin 5))) :
    price w base low i 1 {a} ≤ value w i (X i) := by
  by_contra! hbad
  have hT : ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 1 i := by
    rcases hi with rfl | rfl
    · exact h.no_T_reaches_S
    · exact h.no_T_J
  obtain ⟨h2i,e,he2,hei,hother⟩ := h.old.cross_paths 2 i h.no_S_I hT
  have ha4 : a ≠ 4 := by fin_cases a <;> simp_all
  exact h.old.no_old_paid_turnover_gain 2 i h2i e he2 hei {4} {a}
    (by simp [ha4,ha4.symm]) (by norm_num)
    (h.old.simple_heads 0 (Or.inl rfl) 4) (h.old.simple_heads 1 (Or.inr rfl) a)
    h.hardC.le hbad.le (Or.inl h.hardC) hother

theorem HardCrossContext.force_plain_C (i : Agent) (hi : i = 1 ∨ i = 2) :
    price w base low i 0 {3} ≤ value w i (X i) := by
  by_contra! hbad
  have hS : ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 0 i := by
    rcases hi with rfl | rfl
    · exact h.no_S_reaches_T
    · exact h.no_S_I
  obtain ⟨hi3,e,hei,he3,hother⟩ := h.old.cross_paths i 3 hS h.no_T_J
  exact h.old.no_old_paid_turnover_gain i 3 hi3 e hei he3 {3} {4}
    (by decide) (by norm_num)
    (h.old.simple_heads 0 (Or.inl rfl) 3) (h.old.simple_heads 1 (Or.inr rfl) 4)
    hbad.le h.hardD.le (Or.inl hbad) hother

theorem HardCrossContext.plain_C_J : price w base low 3 0 {3} ≤ w 3 (base 3) := by
  have hh := h.C_free_J
  have ht := h.free_gt_Tpad_J
  simp only [price,Finset.sum_singleton] at hh ⊢
  linarith

theorem HardCrossContext.free_gt_original_J (a : Fin 5)
    (ha : a ∈ ({0,1,2} : Finset (Fin 5))) : w 3 (low a) < w 3 (low 4) := by
  have hb := h.force_D_original 3 (Or.inr rfl) a ha
  have hh := h.hardD
  simp only [price,Finset.sum_singleton] at hb hh
  linarith

/-- Complete stock and all literal deletion checks for an explicit
finite layout.  This lemma includes physical core deletion internally. -/
theorem HardCrossContext.finish_layout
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
