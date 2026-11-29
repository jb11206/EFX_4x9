import Pro4AllShared.EightGraphSafeOne
import Pro4AllShared.EightMovesSafeCircuits
import Pro4AllShared.EightSafeTwoProLabels

/-!
# Bare-endpoint, nonsource-fourth-row refund-Q reductions

SOURCE-ONLY for Lean 4.36.0 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842, based on
ed751d8c30a86b36077e87cc61cfd58cd191fbd1.
No compiler or kernel axiom output has been observed for this module.

This module does NOT complete the requested wing of
`SafeZeroOneCompletion.two`.  Its exact completed scope is:

* K is the original bare holder r (the hand proof's C).
* The actual strict topology is t -> D -> r (A -> D -> C).
* A strict physical deletion of B's refunded crop is vetoed by the new
  Q holder t.
* In addition, either the original triple holder t is below e, or the
  original Q packet X D is e-funded at B.

The original-physical export is
`EightMaximum.complete_of_safe_two_bare_via_pair_q_veto_scoped`.
The already-funded-t / Q-unfunded-at-B remainder is NOT closed here.

For direct t -> r with r -> D, the original-physical export
`EightMaximum.safe_two_bare_direct_q_veto_reduction` is only a reduction:
it returns a completion OR one of two explicit strict invoices at r on Q.
It is not a completion theorem for that topology.  In particular the
requested Q-unfunded-at-B direct branch remains open at those invoices.

These are same-route physical recuts from the all-shared hand chapters,
especially `02-safe-triple-source-crossings.md`.  The chapter's preliminary
zero-path refund sentence does not itself audit the new q+Tmark heads.
The existing safe source-circuit and safe path moves are reused below;
a q-refund bill is never supplied as an original x-mark debt to an unsafe
source-circuit theorem.  No changed allocation is assumed maximal.

The original marked pair {p,x}, original omission m, and actual strict
path remain explicit.  Normalization is a bijection of all nine physical
goods.  The via-D seven recuts leave exactly T.erase a free; the final
direct eight recut leaves exactly m free.  Literal head bounds include zero-valued
physical deletions, and all weak comparisons retain equality.

The audit commands at the end are for a future pinned local replay;
their presence is not a report that they have run.
-/

set_option maxHeartbeats 0
set_option maxRecDepth 4096

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

namespace SafeTwoBareNonsourcePro

theorem pair_owner_funded_of_bare_debt
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B : Agent} {x p : Good}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t)
    (hpair : MarkDebt v X x B r p) :
    v B e ≤ value v B (X B) := by
  by_contra! hbad
  have hBC : StrictWholeEnvy v X B r := by
    simpa [StrictWholeEnvy, hm.state.bare, value] using hbad
  exact hm.no_pair_debt_along_reach hn hf hBr hBt hpair
    (Relation.ReflTransGen.single hBC)

theorem all_pair_marks_paid_at_triple_of_zero_crop
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B : Agent} {x m : Good}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hT : SeedSource v X t) (hBr : B ≠ r) (hBt : B ≠ t)
    (hmixed : ∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i))
    (hmT : m ∈ X t)
    (hcrop : value v B (X B) < value v B (insert x ((X t).erase m))) :
    ∀ z, z ∈ X B → v t z + v t x ≤ value v t (X t) := by
  intro z hz
  by_contra! hbad
  have hBT : MarkDebt v X x B t z := ⟨hBt.symm, hz, hbad⟩
  exact hm.no_safe_two_source_crop_reach hn hf hT hBr hBt
    hmixed hmT hcrop hBT (Relation.ReflTransGen.refl)

theorem actual_refund_lt_free_at_bare
    {v : Valuation} {X : Agent → Finset Good} {r B : Agent} {x p q : Good}
    (hB : SeedSource v X B) (hP : X B = {p, q}) (hpq : p ≠ q)
    (hpair : MarkDebt v X x B r p) : v r q < v r x := by
  have hguard : value v r (X B) ≤ value v r (X r) :=
    le_of_not_gt (hB r)
  have hPval : value v r (X B) = v r p + v r q := by
    simp [hP, value, hpq]
  rw [hPval] at hguard
  have hgain := hpair.2.2
  linarith

theorem strict_refund_veto_ranks
    {v : Valuation} {X : Agent → Finset Good} {t B U D : Agent}
    {x p q m a : Good}
    (hB : SeedSource v X B) (hP : X B = {p, q}) (hpq : p ≠ q)
    (hmixed : ∀ i z, z ∈ X t → v i z + v i x ≤ value v i (X i))
    (ha : a ∈ (X t).erase m)
    (hQ : value v U (X U) ≤ value v U (X D))
    (hveto : value v U (X D) < v U a + v U q) :
    v U p < v U a ∧ v U x < v U q := by
  have hguard : value v U (X B) ≤ value v U (X U) :=
    le_of_not_gt (hB U)
  have hPval : value v U (X B) = v U p + v U q := by
    simp [hP, value, hpq]
  rw [hPval] at hguard
  have hsafe := hmixed U a (Finset.mem_of_mem_erase ha)
  constructor <;> linarith

theorem actual_cash_pair_disjoint_refund_crop
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B : Agent} {x p q m : Good}
    (hm : EightMaximum v e f X r t x)
    (hBt : B ≠ t) (hP : X B = {p, q}) (hpq : p ≠ q) :
    Disjoint ({p, x} : Finset Good) (insert q ((X t).erase m)) := by
  classical
  have hpB : p ∈ X B := by simp [hP]
  have hqB : q ∈ X B := by simp [hP]
  apply Finset.disjoint_left.mpr
  intro g hgCash hgRefund
  rcases Finset.mem_insert.mp hgCash with hgp | hgx
  · subst g
    rcases Finset.mem_insert.mp hgRefund with hpq' | hpT
    · exact hpq hpq'
    · exact hBt (hm.state.inventory.owner_unique hpB (Finset.mem_of_mem_erase hpT))
  · have hgx' : g = x := Finset.mem_singleton.mp hgx
    subst g
    rcases Finset.mem_insert.mp hgRefund with hxq | hxT
    · exact hm.state.inventory.free x (Finset.mem_singleton_self x) B
        (hxq.symm ▸ hqB)
    · exact hm.state.inventory.free x (Finset.mem_singleton_self x) t
        (Finset.mem_of_mem_erase hxT)

theorem extract_actual_refund_head
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B U : Agent} {x q m : Good} {budget : ℝ}
    (h8 : LocalEight v e f X r t x)
    (hBt : B ≠ t) (hqB : q ∈ X B) (hmT : m ∈ X t)
    (hbudget : value v U (X U) ≤ budget)
    (hveto : ∃ d, d ∈ insert q ((X t).erase m) ∧
      budget < value v U ((insert q ((X t).erase m)).erase d)) :
    ∃ a, a ∈ (X t).erase m ∧ budget < v U a + v U q := by
  classical
  have hqT : q ∉ X t := by
    intro hq
    exact hBt (h8.inventory.owner_unique hqB hq)
  have hqE : q ∉ (X t).erase m := by
    intro hq
    exact hqT (Finset.mem_of_mem_erase hq)
  obtain ⟨d, hd, hdebt⟩ := hveto
  by_cases hdq : d = q
  · subst d
    rw [Finset.erase_insert hqE] at hdebt
    exact False.elim ((not_lt_of_ge ((h8.efx U t m hmT).trans hbudget)) hdebt)
  · have hdE : d ∈ (X t).erase m :=
      (Finset.mem_insert.mp hd).resolve_left hdq
    have hc : (((X t).erase m).erase d).card = 1 := by
      rw [Finset.card_erase_of_mem hdE, Finset.card_erase_of_mem hmT,
        h8.sizes t h8.triple_ne]
      simp
    obtain ⟨a, haSet⟩ := Finset.card_eq_one.mp hc
    have haDouble : a ∈ ((X t).erase m).erase d := by simp [haSet]
    have ha : a ∈ (X t).erase m := Finset.mem_of_mem_erase haDouble
    have haq : a ≠ q := by
      intro hh
      subst a
      exact hqT (Finset.mem_of_mem_erase ha)
    rw [Finset.erase_insert_of_ne (Ne.symm hdq), haSet] at hdebt
    refine ⟨a, ha, ?_⟩
    simpa [value, haq.symm, add_comm] using hdebt

theorem extract_actual_refund_head_of_not_paid
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B U : Agent} {x q m : Good} {budget : ℝ}
    (h8 : LocalEight v e f X r t x)
    (hBt : B ≠ t) (hqB : q ∈ X B) (hmT : m ∈ X t)
    (hbudget : value v U (X U) ≤ budget)
    (hveto : ¬ HeadBound v U (insert q ((X t).erase m)) budget) :
    ∃ a, a ∈ (X t).erase m ∧ budget < v U a + v U q := by
  have hactual := hveto
  unfold HeadBound at hactual
  push_neg at hactual
  exact extract_actual_refund_head h8 hBt hqB hmT hbudget hactual

end SafeTwoBareNonsourcePro
end Pro4AllShared

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

namespace SafeTwoBareNonsourcePro

/-- The actual positive T-to-bare path pays the whole refunded crop at C.
The path move is the existing safe crop move.  Only the physical refund
comparison is new; no deletion is restricted to positive-valued labels. -/
theorem refunded_crop_lt_at_actual_bare_path
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B : Agent} {x p q m : Good}
    (hm : EightMaximum v e f X r t x)
    (hBt : B ≠ t) (hB : SeedSource v X B)
    (hP : X B = {p,q}) (hpq : p ≠ q)
    (hmixed : ∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i))
    (hmT : m ∈ X t) (hpair : MarkDebt v X x B r p)
    (hpath : Relation.TransGen (StrictWholeEnvy v X) t r) :
    value v r (insert q ((X t).erase m)) < value v r (X r) := by
  classical
  have hqx := actual_refund_lt_free_at_bare hB hP hpq hpair
  have hqB : q ∈ X B := by simp [hP]
  have hqE : q ∉ (X t).erase m := by
    intro hh
    exact hBt (hm.state.inventory.owner_unique hqB (Finset.mem_of_mem_erase hh))
  have hxE : x ∉ (X t).erase m := by
    intro hh
    exact hm.state.inventory.free x (Finset.mem_singleton_self x) t
      (Finset.mem_of_mem_erase hh)
  have hcap := hm.safe_triple_crop_lt_of_reach hmT
    (triple_crop_heads_paid_of_mixed hm.state hmT hmixed) hpath
  rw [value_insert v r x _ hxE] at hcap
  rw [value_insert v r q _ hqE]
  linarith

end SafeTwoBareNonsourcePro

/-- Original-physical facts for the K=C part of `.two`.  This is a
reduction, not a completion theorem.  In particular C buys the whole
refunded crop, B is e-funded, and the actual cash pair is disjoint from
the crop.  The actual path and actual marked P atom remain parameters. -/
theorem EightMaximum.safe_two_bare_refund_facts
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B : Agent} {x p q m : Good}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hT : SeedSource v X t)
    (hBr : B ≠ r) (hBt : B ≠ t) (hB : SeedSource v X B)
    (hP : X B = {p,q}) (hpq : p ≠ q)
    (hmixed : ∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i))
    (hmT : m ∈ X t)
    (hcrop : value v B (X B) < value v B (insert x ((X t).erase m)))
    (hpair : MarkDebt v X x B r p)
    (hpath : Relation.TransGen (StrictWholeEnvy v X) t r) :
    v B e ≤ value v B (X B) ∧
    v r q < v r x ∧
    (∀ z, z ∈ X B → v t z + v t x ≤ value v t (X t)) ∧
    Disjoint ({p,x} : Finset Good) (insert q ((X t).erase m)) ∧
    value v r (insert q ((X t).erase m)) < value v r (X r) := by
  exact ⟨SafeTwoBareNonsourcePro.pair_owner_funded_of_bare_debt hn hf hm hBr hBt hpair,
    SafeTwoBareNonsourcePro.actual_refund_lt_free_at_bare hB hP hpq hpair,
    SafeTwoBareNonsourcePro.all_pair_marks_paid_at_triple_of_zero_crop
      hn hf hm hT hBr hBt hmixed hmT hcrop,
    SafeTwoBareNonsourcePro.actual_cash_pair_disjoint_refund_crop hm hBt hP hpq,
    SafeTwoBareNonsourcePro.refunded_crop_lt_at_actual_bare_path
      hm hBt hB hP hpq hmixed hmT hpair hpath⟩

end Pro4AllShared

namespace Pro4AllShared
namespace SafeTwoBareNonsourcePro
open EFXFourThird EFXThirdMethod.Foundation

private def viaSevenBareB (a : Good) : Agent → Finset Good :=
  ![{a,5},{0},{4,8},{6,7}]

private def viaSevenBareD (a : Good) : Agent → Finset Good :=
  ![{a,5},{6,7},{4,8},{0}]

private theorem retained_mark_ne_five {a : Good}
    (ha : a ∈ ({2,3} : Finset Good)) : a ≠ 5 := by
  have hcases : a = 2 ∨ a = 3 := by simpa using ha
  rcases hcases with rfl | rfl <;> decide

private theorem bare_pro_inventory_of_disjoint_free
    {Y : Agent → Finset Good} {F : Finset Good}
    (hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j))
    (hF : physicalFree Y = F) : PartialInventory Y F := by
  rw [← hF]
  exact PartialInventory.of_disjoint_complement hdis

private theorem viaSevenBareB_inventory {a : Good}
    (ha : a ∈ ({2,3} : Finset Good)) :
    PartialInventory (viaSevenBareB a) (({1,2,3} : Finset Good).erase a) := by
  have hcases : a = 2 ∨ a = 3 := by simpa using ha
  rcases hcases with rfl | rfl <;>
    (apply bare_pro_inventory_of_disjoint_free <;> decide)

private theorem viaSevenBareD_inventory {a : Good}
    (ha : a ∈ ({2,3} : Finset Good)) :
    PartialInventory (viaSevenBareD a) (({1,2,3} : Finset Good).erase a) := by
  have hcases : a = 2 ∨ a = 3 := by simpa using ha
  rcases hcases with rfl | rfl <;>
    (apply bare_pro_inventory_of_disjoint_free <;> decide)

private theorem refund_free_card {a : Good}
    (ha : a ∈ ({2,3} : Finset Good)) :
    (({1,2,3} : Finset Good).erase a).card = 2 := by
  have hcases : a = 2 ∨ a = 3 := by simpa using ha
  rcases hcases with rfl | rfl <;> decide

/-- The actual marked pair at C forbids B's strict edge to the bare e.
This uses the existing physical pair-crop path move. -/
theorem pair_owner_e_funded
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hpair : MarkDebt v safeOld 8 1 2 4) :
    v 1 0 ≤ value v 1 (safeOld 1) := by
  by_contra! hbad
  have hBC : StrictWholeEnvy v safeOld 1 2 := by
    simpa [StrictWholeEnvy, safeOld, value] using hbad
  exact hm.no_pair_debt_along_reach hn hf (by decide) (by decide) hpair
    (Relation.ReflTransGen.single hBC)

/-- Scoped completion on A → D → C when original A is below e.
The strict refund veto is at the new Q holder A. -/
theorem via_refund_veto_of_triple_deficient
    {v : Valuation} {f : Agent → ℝ} {a : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hAD : StrictWholeEnvy v safeOld 0 3)
    (_hDC : StrictWholeEnvy v safeOld 3 2)
    (hpair : MarkDebt v safeOld 8 1 2 4)
    (ha : a ∈ ({2,3} : Finset Good))
    (hveto : value v 0 {6,7} < v 0 a + v 0 5)
    (hdef : value v 0 (safeOld 0) < v 0 0) :
    HasCompleteEFX v := by
  classical
  have ha5 := retained_mark_ne_five ha
  have hAQ : value v 0 (safeOld 0) < value v 0 {6,7} := by
    simpa [StrictWholeEnvy, safeOld] using hAD
  have hA : value v 0 (safeOld 0) < value v 0 {a,5} := by
    simpa [value, ha5] using hAQ.trans hveto
  have hC : value v 2 (safeOld 2) < value v 2 {4,8} := by
    simpa [value] using hpair.2.2
  have hsizes : ∀ i : Agent, i ≠ 1 → (viaSevenBareB a i).card = 2 := by
    have hcases : a = 2 ∨ a = 3 := by simpa using ha
    rcases hcases with rfl | rfl <;> decide
  have hfloor : ∀ i, f i ≤ value v i (viaSevenBareB a i) := by
    intro i
    fin_cases i
    · simpa [viaSevenBareB] using (hm.state.floor 0).trans hA.le
    · simpa [viaSevenBareB, value] using localFloor_below_common he hf 1
    · simpa [viaSevenBareB] using (hm.state.floor 2).trans hC.le
    · simpa [viaSevenBareB, safeOld] using hm.state.floor 3
  have h7 : LocalSeven v 0 f (viaSevenBareB a) 1
      (({1,2,3} : Finset Good).erase a) :=
    local_seven_of_pairs hn hf (viaSevenBareB_inventory ha) (refund_free_card ha)
      (by rfl) hsizes hfloor
  apply hm.complete_of_clipped_seven hn he hf h7
  · intro i
    fin_cases i
    · simpa [viaSevenBareB] using min_le_min hA.le (le_refl (v 0 0))
    · simpa [viaSevenBareB, value] using
        min_le_right (value v 1 (safeOld 1)) (v 1 0)
    · simpa [viaSevenBareB] using min_le_min hC.le (le_refl (v 2 0))
    · simp [viaSevenBareB, safeOld]
  · refine ⟨0, ?_⟩
    change min (value v 0 (safeOld 0)) (v 0 0) <
      min (value v 0 {a,5}) (v 0 0)
    rw [min_eq_left hdef.le]
    exact lt_min hA hdef

/-- Scoped completion on A → D → C when Q is e-funded at B.
D receives the actual bare e, gaining funded status strictly.
No strict comparison between x and q is required for this recut. -/
theorem via_refund_veto_of_Q_funded_at_B
    {v : Valuation} {f : Agent → ℝ} {a : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hAD : StrictWholeEnvy v safeOld 0 3)
    (hDC : StrictWholeEnvy v safeOld 3 2)
    (hpair : MarkDebt v safeOld 8 1 2 4)
    (ha : a ∈ ({2,3} : Finset Good))
    (hveto : value v 0 {6,7} < v 0 a + v 0 5)
    (hQ : v 1 0 ≤ value v 1 {6,7}) :
    HasCompleteEFX v := by
  classical
  have ha5 := retained_mark_ne_five ha
  have hAQ : value v 0 (safeOld 0) < value v 0 {6,7} := by
    simpa [StrictWholeEnvy, safeOld] using hAD
  have hA : value v 0 (safeOld 0) < value v 0 {a,5} := by
    simpa [value, ha5] using hAQ.trans hveto
  have hC : value v 2 (safeOld 2) < value v 2 {4,8} := by
    simpa [value] using hpair.2.2
  have hD : value v 3 (safeOld 3) < v 3 0 := by
    simpa [StrictWholeEnvy, safeOld, value] using hDC
  have hsizes : ∀ i : Agent, i ≠ 3 → (viaSevenBareD a i).card = 2 := by
    have hcases : a = 2 ∨ a = 3 := by simpa using ha
    rcases hcases with rfl | rfl <;> decide
  have hfloor : ∀ i, f i ≤ value v i (viaSevenBareD a i) := by
    intro i
    fin_cases i
    · simpa [viaSevenBareD] using (hm.state.floor 0).trans hA.le
    · simpa [viaSevenBareD] using (localFloor_below_common he hf 1).trans hQ
    · simpa [viaSevenBareD] using (hm.state.floor 2).trans hC.le
    · simpa [viaSevenBareD, value] using localFloor_below_common he hf 3
  have h7 : LocalSeven v 0 f (viaSevenBareD a) 3
      (({1,2,3} : Finset Good).erase a) :=
    local_seven_of_pairs hn hf (viaSevenBareD_inventory ha) (refund_free_card ha)
      (by rfl) hsizes hfloor
  apply hm.complete_of_clipped_seven hn he hf h7
  · intro i
    fin_cases i
    · simpa [viaSevenBareD] using min_le_min hA.le (le_refl (v 0 0))
    · change min (value v 1 (safeOld 1)) (v 1 0) ≤
        min (value v 1 {6,7}) (v 1 0)
      rw [min_eq_right hQ]
      exact min_le_right _ _
    · simpa [viaSevenBareD] using min_le_min hC.le (le_refl (v 2 0))
    · simpa [viaSevenBareD, value] using
        min_le_right (value v 3 (safeOld 3)) (v 3 0)
  · refine ⟨3, ?_⟩
    change min (value v 3 (safeOld 3)) (v 3 0) <
      min (value v 3 ({0} : Finset Good)) (v 3 0)
    rw [min_eq_left hD.le]
    simpa [value] using hD

/-- Union of precisely the two proved via-D price subcases. -/
theorem via_refund_veto_scoped
    {v : Valuation} {f : Agent → ℝ} {a : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hAD : StrictWholeEnvy v safeOld 0 3)
    (hDC : StrictWholeEnvy v safeOld 3 2)
    (hpair : MarkDebt v safeOld 8 1 2 4)
    (ha : a ∈ ({2,3} : Finset Good))
    (hveto : value v 0 {6,7} < v 0 a + v 0 5)
    (hscope : value v 0 (safeOld 0) < v 0 0 ∨ v 1 0 ≤ value v 1 {6,7}) :
    HasCompleteEFX v := by
  rcases hscope with hdef | hQ
  · exact via_refund_veto_of_triple_deficient hn he hf hm hAD hDC hpair ha hveto hdef
  · exact via_refund_veto_of_Q_funded_at_B hn he hf hm hAD hDC hpair ha hveto hQ

end SafeTwoBareNonsourcePro
end Pro4AllShared

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

/-- Exact direct `A -> C`, `C -> D` strict-Q-refund reduction.
The alternatives after `HasCompleteEFX` are genuine remaining strict
bills, not completed cases.  All inventory and all physical erasures of
the candidate are checked in the proof, including zero-priced erasures. -/
theorem safe_two_direct_bare_q_refund_residue
    {v : Valuation} {f : Agent → ℝ} {a b : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hT : SeedSource v safeOld 0) (hB : SeedSource v safeOld 1)
    (hmixed : SafeMixed v)
    (hAC : StrictWholeEnvy v safeOld 0 2)
    (hCD : StrictWholeEnvy v safeOld 2 3)
    (hcrop : value v 1 ({4,5} : Finset Good) < value v 1 {2,3,8})
    (hpair : MarkDebt v safeOld 8 1 2 4)
    (hab : (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2))
    (hveto : value v 3 ({6,7} : Finset Good) < v 3 a + v 3 5) :
    HasCompleteEFX v ∨
      value v 2 ({6,7} : Finset Good) < v 2 4 + v 2 8 ∨
      value v 2 ({6,7} : Finset Good) < v 2 4 + v 2 b := by
  classical
  by_cases hFull : HasCompleteEFX v
  · exact Or.inl hFull
  by_cases hpx : value v 2 ({6,7} : Finset Good) < v 2 4 + v 2 8
  · exact Or.inr (Or.inl hpx)
  by_cases hpb : value v 2 ({6,7} : Finset Good) < v 2 4 + v 2 b
  · exact Or.inr (Or.inr hpb)
  have ha5 : a ≠ (5 : Good) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hb4 : b ≠ (4 : Good) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hb8 : b ≠ (8 : Good) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have haT : a ∈ ({1,2,3} : Finset Good) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hbT : b ∈ ({1,2,3} : Finset Good) := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hCP : v 2 0 < v 2 4 + v 2 8 := by
    simpa [safeOld, value] using hpair.2.2
  have hCQ : v 2 0 < v 2 6 + v 2 7 := by
    simpa [StrictWholeEnvy, safeOld, value] using hCD
  have hDF : v 3 0 ≤ v 3 6 + v 3 7 := by
    by_contra! hbad
    have hDC : StrictWholeEnvy v safeOld 3 2 := by
      simpa [StrictWholeEnvy, safeOld, value] using hbad
    exact hm.envy_acyclic 2
      (Relation.TransGen.tail (Relation.TransGen.single hCD) hDC)
  have hBF : v 1 0 ≤ v 1 4 + v 1 5 := by
    by_contra! hbad
    apply hm.no_pair_debt_along_reach hn hf (by decide) (by decide) hpair
    apply Relation.ReflTransGen.single
    simpa [StrictWholeEnvy, safeOld, value] using hbad
  have hV : v 3 6 + v 3 7 < v 3 a + v 3 5 := by
    simpa [value] using hveto
  have hCrop : v 1 4 + v 1 5 < v 1 a + v 1 b + v 1 8 := by
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      norm_num [value] at hcrop ⊢
      linarith
  have hBaq : v 1 a + v 1 5 < v 1 0 := by
    by_contra! hbad
    apply hFull
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![{0},{a,5},{4,8},{6,7}] : Agent → Finset Good))
      (r := 0) hn he hf
    · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rfl
    · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · intro i
      fin_cases i
      · simp [value]
      · simpa [value, ha5] using hbad
      · simpa [value] using hCP.le
      · simpa [value] using hDF
  have hap : v 1 a < v 1 4 := by linarith
  have hNewB : v 1 0 ≤ v 1 4 + v 1 b + v 1 8 := by linarith
  have hNewD : v 3 0 ≤ v 3 a + v 3 5 := by linarith

  -- A pays every physical pair of the prospective B triple.  Spending
  -- a true pair bill uses B's bare-e slot, C's actual new Q, and D's
  -- actual paid refund pair; the omitted physical labels are free.
  have capA (S : Finset Good)
      (hsub : S ⊆ ({4,b,8} : Finset Good)) (hcard : S.card = 2) :
      value v 0 S ≤ v 0 0 := by
    by_contra! hbad
    have hU0 : Disjoint ({4,b,8} : Finset Good) {0} := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hUQ : Disjoint ({4,b,8} : Finset Good) {6,7} := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hUaq : Disjoint ({4,b,8} : Finset Good) {a,5} := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have h0aq : Disjoint ({0} : Finset Good) {a,5} := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    have hQaq : Disjoint ({6,7} : Finset Good) {a,5} := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    apply hFull
    apply safe_all_e_seven_of_disjoint (f := f)
      (Y := (![S,{0},{6,7},{a,5}] : Agent → Finset Good))
      (r := 1) hn he hf
    · exact safe_four_vector_disjoint
        (Finset.disjoint_of_subset_left hsub hU0)
        (Finset.disjoint_of_subset_left hsub hUQ)
        (Finset.disjoint_of_subset_left hsub hUaq)
        (by decide) h0aq hQaq
    · rfl
    · intro i hi
      fin_cases i <;> norm_num at hi <;> norm_num [hcard, ha5]
    · intro i
      fin_cases i
      · exact hbad.le
      · simp [value]
      · simpa [value] using hCQ.le
      · simpa [value, ha5] using hNewD
  have hApx : v 0 4 + v 0 8 ≤ v 0 0 := by
    have hh := capA ({4,8} : Finset Good) (by simp) (by decide)
    simpa [value] using hh
  have hApb : v 0 4 + v 0 b ≤ v 0 0 := by
    have hh := capA ({4,b} : Finset Good) (by simp)
      (by simp [hb4, Ne.symm hb4])
    simpa [value, Ne.symm hb4] using hh
  have hAbx : v 0 b + v 0 8 ≤ v 0 0 := by
    have hh := capA ({b,8} : Finset Good) (by simp) (by simp [hb8])
    simpa [value, hb8] using hh

  have hP3 : v 3 4 + v 3 5 ≤ v 3 6 + v 3 7 := by
    have hh := le_of_not_gt (hB 3)
    simpa [StrictWholeEnvy, safeOld, value] using hh
  have hT3 : v 3 1 + v 3 a + v 3 b ≤ v 3 6 + v 3 7 := by
    have hh := le_of_not_gt (hT 3)
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals
      norm_num [StrictWholeEnvy, safeOld, value] at hh ⊢
      linarith
  have hpaD : v 3 4 < v 3 a := by linarith
  have hDax : v 3 a + v 3 8 ≤ v 3 6 + v 3 7 := by
    simpa [safeOld, value] using hmixed 3 a haT
  have hDbx : v 3 b + v 3 8 ≤ v 3 6 + v 3 7 := by
    simpa [safeOld, value] using hmixed 3 b hbT
  have hDpx : v 3 4 + v 3 8 ≤ v 3 a + v 3 5 := by linarith
  have hDpb : v 3 4 + v 3 b ≤ v 3 a + v 3 5 := by
    have hzero := hn 3 1
    linarith
  have hDbx' : v 3 b + v 3 8 ≤ v 3 a + v 3 5 := by linarith
  have hCbx : v 2 b + v 2 8 ≤ v 2 6 + v 2 7 := by
    have hh : v 2 b + v 2 8 ≤ v 2 0 := by
      simpa [safeOld, value] using hmixed 2 b hbT
    linarith
  have hCpx : v 2 4 + v 2 8 ≤ v 2 6 + v 2 7 := by
    simpa [value] using le_of_not_gt hpx
  have hCpb : v 2 4 + v 2 b ≤ v 2 6 + v 2 7 := by
    simpa [value] using le_of_not_gt hpb
  have hcomplete : HasCompleteEFX v := by
    apply safe_all_e_eight_of_receipt_heads (f := f)
      (Y := (![{0},{4,b,8},{6,7},{a,5}] : Agent → Finset Good))
      (r := 0) (t := 1) hn he hf
    · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rfl
    · decide
    · rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · intro i
      fin_cases i
      · simp [value]
      · simpa [value, Ne.symm hb4, hb8, add_assoc] using hNewB
      · simpa [value] using hCQ.le
      · simpa [value, ha5] using hNewD
    · intro i hi g hg
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals
        fin_cases i <;> fin_cases g <;>
          norm_num at hi <;> norm_num at hg <;> norm_num [value] <;> linarith
  exact False.elim (hFull hcomplete)

end Pro4AllShared

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

namespace SafeTwoBareNonsourcePro

/-- Name the actual omitted triple mark, actual marked pair, its physical
mate, and actual refund-veto mark.  No ordering by value is introduced. -/
theorem exists_refund_labeling
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x m p q a : Good}
    (h8 : LocalEight v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t) (hDr : D ≠ r) (hDt : D ≠ t)
    (hBD : B ≠ D)
    (hmT : m ∈ X t) (hP : X B = {p,q}) (hpq : p ≠ q)
    (ha : a ∈ (X t).erase m) :
    ∃ ρ : Equiv.Perm Agent, ∃ γ : Equiv.Perm Good,
      ρ 0 = t ∧ ρ 1 = B ∧ ρ 2 = r ∧ ρ 3 = D ∧
      γ 0 = e ∧ γ 1 = m ∧ γ 4 = p ∧ γ 5 = q ∧ γ 8 = x ∧
      relabelAllocation ρ γ X = safeOld ∧
      γ.symm a ∈ ({2,3} : Finset Good) := by
  classical
  have hpB : p ∈ X B := by simp [hP]
  have hqB : q ∈ X B := by simp [hP]
  obtain ⟨d, hd⟩ := (EightFrame.ofLocal h8).nonempty D
  obtain ⟨ρ, γ, ρ0, ρ1, ρ2, ρ3, γ0, γ1, γ4, γ6, γ8, hAlloc⟩ :=
    exists_safe_two_pro_labels h8 hBr hBt hDr hDt hBD hmT hpB hd
  have hAlloc' : relabelAllocation ρ γ X = safeOld := hAlloc
  have hqNew : γ.symm q ∈ relabelAllocation ρ γ X 1 := by
    change γ.symm q ∈ (X (ρ 1)).image γ.symm
    exact Finset.mem_image.mpr ⟨q, by simpa only [ρ1] using hqB, rfl⟩
  have hqPair : γ.symm q ∈ ({4,5} : Finset Good) := by
    simpa [hAlloc', safeOld] using hqNew
  have hqCases : γ.symm q = 4 ∨ γ.symm q = 5 := by simpa using hqPair
  have γ5 : γ 5 = q := by
    rcases hqCases with hq4 | hq5
    · have hqp : q = p := by
        simpa only [Equiv.apply_symm_apply, γ4] using congrArg γ hq4
      exact False.elim (hpq hqp.symm)
    · have hqEq : q = γ 5 := by
        simpa only [Equiv.apply_symm_apply] using congrArg γ hq5
      exact hqEq.symm
  have haNew : γ.symm a ∈ relabelAllocation ρ γ X 0 := by
    change γ.symm a ∈ (X (ρ 0)).image γ.symm
    exact Finset.mem_image.mpr
      ⟨a, by simpa only [ρ0] using Finset.mem_of_mem_erase ha, rfl⟩
  have haTriple : γ.symm a ∈ ({1,2,3} : Finset Good) := by
    simpa [hAlloc', safeOld] using haNew
  have haOne : γ.symm a ≠ 1 := by
    intro hEq
    have ham : a = m := by
      simpa only [Equiv.apply_symm_apply, γ1] using congrArg γ hEq
    exact (Finset.mem_erase.mp ha).1 ham
  have haRetained : γ.symm a ∈ ({2,3} : Finset Good) := by
    simpa [haOne] using haTriple
  exact ⟨ρ, γ, ρ0, ρ1, ρ2, ρ3, γ0, γ1, γ4, γ5, γ8, hAlloc', haRetained⟩

end SafeTwoBareNonsourcePro

/-- Original-physical scoped wing of `SafeZeroOneCompletion.two` with K=r.

The actual strict topology is t → D → r, so D has a strict incoming edge
and is not a source.  The strict refund veto is at the new Q holder t.
The additional, explicit scope is:
  * the old triple receipt at t is below e, or
  * the actual old pair X D is e-funded at B.

The original actual path, actual B-mark debt, literal T erasure, and physical
pair representation remain inputs.  Neither the residual via-D price case
nor the direct t → r with r → D topology is claimed by this export. -/
theorem EightMaximum.complete_of_safe_two_bare_via_pair_q_veto_scoped
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x p q m : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hT : SeedSource v X t)
    (hBr : B ≠ r) (hBt : B ≠ t) (hB : SeedSource v X B)
    (hmixed : ∀ i b, b ∈ X t → v i b + v i x ≤ value v i (X i))
    (hmT : m ∈ X t)
    (hcrop : value v B (X B) < value v B (insert x ((X t).erase m)))
    (hpair : MarkDebt v X x B r p)
    (hpath : Relation.TransGen (StrictWholeEnvy v X) t r)
    (hDr : D ≠ r) (hDt : D ≠ t) (hBD : B ≠ D)
    (hAD : StrictWholeEnvy v X t D)
    (hDC : StrictWholeEnvy v X D r)
    (hP : X B = {p,q}) (hpq : p ≠ q)
    (hveto : ¬ HeadBound v t (insert q ((X t).erase m)) (value v t (X D)))
    (hscope : value v t (X t) < v t e ∨ v B e ≤ value v B (X D)) :
    HasCompleteEFX v := by
  classical
  have hqB : q ∈ X B := by simp [hP]
  obtain ⟨a, ha, hveto⟩ :=
    SafeTwoBareNonsourcePro.extract_actual_refund_head_of_not_paid
      hm.state hBt hqB hmT hAD.le hveto
  obtain ⟨ρ, γ, ρ0, ρ1, ρ2, ρ3, γ0, γ1, γ4, γ5, γ8, hAlloc, ha'⟩ :=
    SafeTwoBareNonsourcePro.exists_refund_labeling hm.state
      hBr hBt hDr hDt hBD hmT hP hpq ha
  have γe : γ.symm e = 0 := by rw [← γ0]; simp
  have γx : γ.symm x = 8 := by rw [← γ8]; simp
  have ρr : ρ.symm r = 2 := by rw [← ρ2]; simp
  have ρt : ρ.symm t = 0 := by rw [← ρ0]; simp
  let w := relabelValuation ρ γ v
  have hn' : Nonnegative w := relabel_nonnegative ρ γ hn
  have he' : ∀ i, Favorite w i (0 : Good) := by
    simpa only [γe] using relabel_common_favorite ρ γ he
  have hf' : IsLocalFloor w 0 (fun i => f (ρ i)) := by
    simpa only [γe] using relabel_local_floor ρ γ hf
  have hm' : EightMaximum w 0 (fun i => f (ρ i)) safeOld 2 0 8 := by
    simpa only [γe, γx, ρr, ρt, hAlloc] using hm.relabel ρ γ
  have packet (i j : Agent) :
      value w i (safeOld j) = value v (ρ i) (X (ρ j)) := by
    rw [← hAlloc]
    exact value_relabel_bundle ρ γ v i (X (ρ j))
  have hAD' : StrictWholeEnvy w safeOld 0 3 := by
    have hh := (strictWholeEnvy_relabel_iff ρ γ v X 0 3).mpr
      (by simpa only [ρ0, ρ3] using hAD)
    simpa only [hAlloc] using hh
  have hDC' : StrictWholeEnvy w safeOld 3 2 := by
    have hh := (strictWholeEnvy_relabel_iff ρ γ v X 3 2).mpr
      (by simpa only [ρ3, ρ2] using hDC)
    simpa only [hAlloc] using hh
  have hpair' : MarkDebt w safeOld 8 1 2 4 := by
    have hh := (markDebt_relabel_iff ρ γ v X 8 1 2 4).mpr
      (by simpa only [γ8, ρ1, ρ2, γ4] using hpair)
    simpa only [hAlloc] using hh
  have hQ0 : value w 0 {6,7} = value v t (X D) := by
    simpa [safeOld, ρ0, ρ3] using packet 0 3
  have hveto' : value w 0 {6,7} < w 0 (γ.symm a) + w 0 5 := by
    rw [hQ0]
    simpa only [w, relabelValuation, ρ0, γ5, Equiv.apply_symm_apply] using hveto
  have hscope' : value w 0 (safeOld 0) < w 0 0 ∨
      w 1 0 ≤ value w 1 {6,7} := by
    rcases hscope with hdef | hQ
    · left
      calc
        value w 0 (safeOld 0) = value v t (X t) := by
          simpa only [ρ0] using packet 0 0
        _ < v t e := hdef
        _ = w 0 0 := by simp [w, relabelValuation, ρ0, γ0]
    · right
      calc
        w 1 0 = v B e := by simp [w, relabelValuation, ρ1, γ0]
        _ ≤ value v B (X D) := hQ
        _ = value w 1 {6,7} := by
          simpa [safeOld, ρ1, ρ3] using (packet 1 3).symm
  exact unrelabel_complete_efx ρ γ
    (SafeTwoBareNonsourcePro.via_refund_veto_scoped
      hn' he' hf' hm' hAD' hDC' hpair' ha' hveto' hscope')

end Pro4AllShared

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

/-- Original-physical reduction for t -> r and r -> D.  Thus D is not a
source.  The strict refund veto is taken at D, the unchanged Q holder.

This is deliberately not a completion of `.two`: the right alternative
records the two still-open invoices at the NEW Q holder r after the
literal recut t:e, B:{p,b,x}, r:Q, D:{a,q}, with m physically free.
The conclusion retains both actual retained T marks and their exact
two-good erasure.  It neither assumes nor concludes payment of the two
remaining invoices. -/
theorem EightMaximum.safe_two_bare_direct_q_veto_reduction
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x p q m : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hT : SeedSource v X t)
    (hBr : B ≠ r) (hBt : B ≠ t) (hB : SeedSource v X B)
    (hmixed : ∀ i z, z ∈ X t → v i z + v i x ≤ value v i (X i))
    (hmT : m ∈ X t)
    (hcrop : value v B (X B) < value v B (insert x ((X t).erase m)))
    (hpair : MarkDebt v X x B r p)
    (hpath : Relation.TransGen (StrictWholeEnvy v X) t r)
    (hDr : D ≠ r) (hDt : D ≠ t) (hBD : B ≠ D)
    (hAC : StrictWholeEnvy v X t r)
    (hCD : StrictWholeEnvy v X r D)
    (hP : X B = {p,q}) (hpq : p ≠ q)
    (hveto : ¬ HeadBound v D (insert q ((X t).erase m)) (value v D (X D))) :
    HasCompleteEFX v ∨
      ∃ a b, a ∈ (X t).erase m ∧ b ∈ (X t).erase m ∧ a ≠ b ∧
        (X t).erase m = {a,b} ∧
        value v D (X D) < v D a + v D q ∧
        (value v r (X D) < v r p + v r x ∨
         value v r (X D) < v r p + v r b) := by
  classical
  have hqB : q ∈ X B := by simp [hP]
  obtain ⟨a, ha, hva⟩ :=
    SafeTwoBareNonsourcePro.extract_actual_refund_head_of_not_paid
      hm.state hBt hqB hmT le_rfl hveto
  have hTcard : (X t).card = 3 := by
    simpa using hm.state.sizes t hm.state.triple_ne
  have hHcard : ((X t).erase m).card = 2 := by
    rw [Finset.card_erase_of_mem hmT, hTcard]
  obtain ⟨b, hab, hH⟩ := Seven.pair_repr ((X t).erase m) hHcard ha
  have hb : b ∈ (X t).erase m := by simp [hH]
  obtain ⟨ρ, γ, ρ0, ρ1, ρ2, ρ3, γ0, γ1, γ4, γ5, γ8, hAlloc, ha'⟩ :=
    SafeTwoBareNonsourcePro.exists_refund_labeling hm.state
      hBr hBt hDr hDt hBD hmT hP hpq ha
  have hbNew : γ.symm b ∈ relabelAllocation ρ γ X 0 := by
    change γ.symm b ∈ (X (ρ 0)).image γ.symm
    exact Finset.mem_image.mpr
      ⟨b, by simpa only [ρ0] using Finset.mem_of_mem_erase hb, rfl⟩
  have hbTriple : γ.symm b ∈ ({1,2,3} : Finset Good) := by
    simpa [hAlloc, safeOld] using hbNew
  have hbOne : γ.symm b ≠ 1 := by
    intro hh
    have hbm : b = m := by
      simpa only [Equiv.apply_symm_apply, γ1] using congrArg γ hh
    exact (Finset.mem_erase.mp hb).1 hbm
  have hb' : γ.symm b ∈ ({2,3} : Finset Good) := by
    simpa [hbOne] using hbTriple
  have hab' : (γ.symm a = 2 ∧ γ.symm b = 3) ∨
      (γ.symm a = 3 ∧ γ.symm b = 2) := by
    have hne : γ.symm a ≠ γ.symm b := fun hh => hab (γ.symm.injective hh)
    have haCases : γ.symm a = 2 ∨ γ.symm a = 3 := by simpa using ha'
    have hbCases : γ.symm b = 2 ∨ γ.symm b = 3 := by simpa using hb'
    rcases haCases with ha2 | ha3 <;> rcases hbCases with hb2 | hb3
    · exact False.elim (hne (ha2.trans hb2.symm))
    · exact Or.inl ⟨ha2,hb3⟩
    · exact Or.inr ⟨ha3,hb2⟩
    · exact False.elim (hne (ha3.trans hb3.symm))
  have γe : γ.symm e = 0 := by rw [← γ0]; simp
  have γx : γ.symm x = 8 := by rw [← γ8]; simp
  have ρr : ρ.symm r = 2 := by rw [← ρ2]; simp
  have ρt : ρ.symm t = 0 := by rw [← ρ0]; simp
  let w := relabelValuation ρ γ v
  have hn' : Nonnegative w := relabel_nonnegative ρ γ hn
  have he' : ∀ i, Favorite w i (0 : Good) := by
    simpa only [γe] using relabel_common_favorite ρ γ he
  have hf' : IsLocalFloor w 0 (fun i => f (ρ i)) := by
    simpa only [γe] using relabel_local_floor ρ γ hf
  have hm' : EightMaximum w 0 (fun i => f (ρ i)) safeOld 2 0 8 := by
    simpa only [γe, γx, ρr, ρt, hAlloc] using hm.relabel ρ γ
  have packet (i j : Agent) :
      value w i (safeOld j) = value v (ρ i) (X (ρ j)) := by
    rw [← hAlloc]
    exact value_relabel_bundle ρ γ v i (X (ρ j))
  have hT' : SeedSource w safeOld 0 := by
    have hh := (seedSource_relabel_iff ρ γ v X 0).mpr
      (by simpa only [ρ0] using hT)
    simpa only [hAlloc] using hh
  have hB' : SeedSource w safeOld 1 := by
    have hh := (seedSource_relabel_iff ρ γ v X 1).mpr
      (by simpa only [ρ1] using hB)
    simpa only [hAlloc] using hh
  have mixed' : SafeMixed w := by
    intro i z hz
    have hzNew : z ∈ relabelAllocation ρ γ X 0 := by
      simpa [hAlloc, safeOld] using hz
    have hzT : γ z ∈ X t := by
      simpa only [ρ0] using
        (mem_image_symm_iff γ (X (ρ 0)) z).mp hzNew
    change v (ρ i) (γ z) + v (ρ i) (γ 8) ≤ value w i (safeOld i)
    rw [packet, γ8]
    exact hmixed (ρ i) (γ z) hzT
  have edge (i j : Agent) (hh : StrictWholeEnvy v X (ρ i) (ρ j)) :
      StrictWholeEnvy w safeOld i j := by
    simpa only [hAlloc] using (strictWholeEnvy_relabel_iff ρ γ v X i j).mpr hh
  have hAC' : StrictWholeEnvy w safeOld 0 2 := edge 0 2
    (by simpa only [ρ0,ρ2] using hAC)
  have hCD' : StrictWholeEnvy w safeOld 2 3 := edge 2 3
    (by simpa only [ρ2,ρ3] using hCD)
  have hpair' : MarkDebt w safeOld 8 1 2 4 := by
    have hh := (markDebt_relabel_iff ρ γ v X 8 1 2 4).mpr
      (by simpa only [γ8,ρ1,ρ2,γ4] using hpair)
    simpa only [hAlloc] using hh
  have crop : value w 1 ({2,3,8} : Finset Good) =
      value v B (insert x ((X t).erase m)) := by
    have hh := safe_two_pro_value_relabel_crop ρ γ v X 1 0 8 1
    have hset : insert (8 : Good) (({1,2,3} : Finset Good).erase 1) = {2,3,8} := by decide
    rw [hAlloc, show safeOld (0 : Agent) = ({1,2,3} : Finset Good) from rfl,
      hset, ρ1, ρ0, γ8, γ1] at hh
    exact hh
  have hP1 : value w 1 ({4,5} : Finset Good) = value v B (X B) := by
    simpa [safeOld,ρ1] using packet 1 1
  have hcrop' : value w 1 ({4,5} : Finset Good) < value w 1 {2,3,8} := by
    rw [hP1,crop]
    exact hcrop
  have hQ3 : value w 3 ({6,7} : Finset Good) = value v D (X D) := by
    simpa [safeOld,ρ3] using packet 3 3
  have hQ2 : value w 2 ({6,7} : Finset Good) = value v r (X D) := by
    simpa [safeOld,ρ2,ρ3] using packet 2 3
  have hveto' : value w 3 ({6,7} : Finset Good) <
      w 3 (γ.symm a) + w 3 5 := by
    rw [hQ3]
    simpa only [w,relabelValuation,ρ3,γ5,Equiv.apply_symm_apply] using hva
  rcases safe_two_direct_bare_q_refund_residue hn' he' hf' hm'
      hT' hB' mixed' hAC' hCD' hcrop' hpair' hab' hveto' with hfull | hpx | hpb
  · exact Or.inl (unrelabel_complete_efx ρ γ hfull)
  · right
    refine ⟨a,b,ha,hb,hab,hH,hva,Or.inl ?_⟩
    rw [hQ2] at hpx
    simpa only [w,relabelValuation,ρ2,γ4,γ8] using hpx
  · right
    refine ⟨a,b,ha,hb,hab,hH,hva,Or.inr ?_⟩
    rw [hQ2] at hpb
    simpa only [w,relabelValuation,ρ2,γ4,Equiv.apply_symm_apply] using hpb

end Pro4AllShared

#print Pro4AllShared.EightMaximum.safe_two_bare_refund_facts
#print axioms Pro4AllShared.EightMaximum.safe_two_bare_refund_facts
#print Pro4AllShared.EightMaximum.complete_of_safe_two_bare_via_pair_q_veto_scoped
#print axioms Pro4AllShared.EightMaximum.complete_of_safe_two_bare_via_pair_q_veto_scoped
#print Pro4AllShared.EightMaximum.safe_two_bare_direct_q_veto_reduction
#print axioms Pro4AllShared.EightMaximum.safe_two_bare_direct_q_veto_reduction

