import Pro22TwoClans.ScalarLayouts
import Pro22TwoClans.ScalarTerminal
import Pro22TwoClans.ScalarNativeGeometry
import Pro22TwoClans.ScalarThin
import Pro22TwoClans.PacketMarkets

/-!
The original globally intersecting three-source scalar route.
The old physical occupancy is 2+1+1+0 lows, with sources 0,1,2.
                                                            
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

private theorem scalarFourRowCases (i : Agent) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> simp


def globalThreeOld (base : Agent → Good) (low : Fin 5 → Good) : Agent → Finset Good :=
  ![{base 0,low 0,low 1},{base 1,low 2},{base 2,low 3},{base 3}]

structure GlobalThreeContext (v : Valuation) (native : Agent → Good) (x y : Good)
    (B : Finset Good) (z : Agent → ℝ) (base : Agent → Good) (low : Fin 5 → Good)
    (lower : Agent → ℝ) (X : Agent → Finset Good) : Prop where
  nonnegative : Nonnegative v
  shift_nonnegative : ∀ i, 0 ≤ z i
  distinct : x ≠ y
  choice : ∀ i, native i = x ∨ native i = y
  fiber_x : ((Finset.univ : Finset Agent).filter (fun i => native i = x)).card = 2
  fiber_y : ((Finset.univ : Finset Agent).filter (fun i => native i = y)).card = 2
  strict : ∀ i g, g ≠ native i → v i g < v i (native i)
  native_core : ∀ i, native i ∈ B
  intersecting : ∀ P ∈ paidSupport v native (pureGoods x y),
    ∀ Q ∈ paidSupport v native (pureGoods x y), ∃ g, g ∈ P ∧ g ∈ Q
  inventory : ScalarInventory B base low
  shape : X = globalThreeOld base low
  maximum : CoreBoundedMaximum (coreShift v B z) B lower 8 X
  premium : ∀ i c, c ∈ B → ∀ q, q ∉ B → coreShift v B z i q ≤ coreShift v B z i c
  sources : ∀ i : Agent, i ≠ 3 → SeedSource (coreShift v B z) X i
  bare_nonsource : ¬ SeedSource (coreShift v B z) X 3

theorem GlobalThreeContext.shift_nonneg
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X) : Nonnegative (coreShift v B z) := by
  intro i g
  unfold coreShift
  split <;> linarith [h.nonnegative i g,h.shift_nonnegative i]

theorem GlobalThreeContext.bases
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X) : B = {base 0,base 1,base 2,base 3} := by
  ext g
  constructor
  · intro hg
    obtain ⟨i,hi⟩ := h.inventory.coreCover g hg
    fin_cases i <;> simp [← hi]
  · intro hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> exact h.inventory.core _

theorem GlobalThreeContext.free
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X) : ∀ i, low 4 ∉ X i := by
  intro i
  have hcore (j : Agent) : low 4 ≠ base j := (h.inventory.base_ne_low j 4).symm
  have hlo (j : Fin 5) (hj : j ≠ 4) : low 4 ≠ low j := (h.inventory.low_ne j 4 hj).symm
  fin_cases i <;> simp [h.shape,globalThreeOld,hcore,hlo 0 (by decide),hlo 1 (by decide),
    hlo 2 (by decide),hlo 3 (by decide)]

theorem GlobalThreeContext.load
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X) : physicalLoad X = 8 := by
  have h01 := h.inventory.low_ne 0 1 (by decide)
  simp [h.shape,globalThreeOld,physicalLoad,Fin.sum_univ_four,Finset.card_insert_of_notMem,
    h.inventory.base_ne_low,h01]

theorem GlobalThreeContext.raw_receipt
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X) (i : Agent) :
    value (coreShift v B z) i (X i) = value v i (X i) + z i :=
  coreShift_value v B z i (X i) (h.maximum.eligible.1.cores i)

theorem GlobalThreeContext.raw_source_budget
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X) (i j : Agent) (hj : j ≠ 3) :
    value v i (X j) ≤ value v i (X i) := by
  have hh := le_of_not_gt (h.sources j hj i)
  change value (coreShift v B z) i (X j) ≤ value (coreShift v B z) i (X i) at hh
  rw [coreShift_value v B z i (X j) (h.maximum.eligible.1.cores j),h.raw_receipt i] at hh
  linarith

theorem GlobalThreeContext.raw_core_budget
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X) (i j : Agent) (hj : j ≠ 3) :
    v i (base j) ≤ value v i (X i) := by
  have hb : base j ∈ X j := by fin_cases j <;> simp [h.shape,globalThreeOld]
  exact (Finset.single_le_sum (fun g _ => h.nonnegative i g) hb).trans (h.raw_source_budget i j hj)

theorem GlobalThreeContext.shift_core_budget
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X) (i j : Agent) (hj : j ≠ 3) :
    coreShift v B z i (base j) ≤ value (coreShift v B z) i (X i) := by
  rw [h.raw_receipt]
  simpa [coreShift,h.inventory.core j] using add_le_add_right (h.raw_core_budget i j hj) (z i)

theorem GlobalThreeContext.simple_heads
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X) (j : Agent) (hj : j ≠ 3) (l : Fin 5) :
    OldPaidHeads (coreShift v B z) X ({base j,low l} : Finset Good) := by
  intro i g hg
  have hcl := h.inventory.base_ne_low j l
  rcases Finset.mem_insert.mp hg with he | he
  · subst g
    have hh := (h.premium i (base j) (h.inventory.core j) (low l) (h.inventory.low l)).trans
      (h.shift_core_budget i j hj)
    simpa [value,hcl,hcl.symm] using hh
  · have he := Finset.mem_singleton.mp he
    subst g
    simpa [value,hcl,hcl.symm] using h.shift_core_budget i j hj

theorem GlobalThreeContext.append_complete
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X) (j : Agent)
    (hheads : OldPaidHeads (coreShift v B z) X (insert (low 4) (X j))) :
    ∃ Y, Complete Y ∧ LiteralEFX (coreShift v B z) Y ∧ oneCore B Y := by
  let Y := appendFree X j (low 4)
  have hY := h.maximum.eligible.1.append j (low 4) h.free
  have he := append_literalEFX_of_old_paid_heads (coreShift v B z) h.shift_nonneg X
    h.maximum.eligible.2.1 j (low 4) (h.free j) hheads
  have hload := physicalLoad_append X j (low 4) (h.free j)
  exact ⟨Y,hY.complete (by rw [h.load] at hload; omega),he,hY.cores⟩

theorem GlobalThreeContext.native_bare
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X) : native 3 = base 3 := by
  apply native_eq_bare_of_active_budgets v native (base 0) (base 1) (base 2) (base 3) X 3
    (h.strict 3) (by rw [← h.bases]; exact h.native_core 3)
  · intro c hc
    simp only [Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl
    · exact h.raw_core_budget 3 0 (by decide)
    · exact h.raw_core_budget 3 1 (by decide)
    · exact h.raw_core_budget 3 2 (by decide)
  · simp [h.shape,globalThreeOld,value]

theorem GlobalThreeContext.bare_predecessor
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X) :
    ∃ M : Agent, M ≠ 3 ∧ native M = base 3 ∧ value v M (X M) < v M (base 3) := by
  have hex : ∃ M, StrictWholeEnvy (coreShift v B z) X M 3 := by
    by_contra! hnone
    exact h.bare_nonsource hnone
  obtain ⟨M,hM⟩ := hex
  have hM3 : M ≠ 3 := fun he => by subst M; exact lt_irrefl _ hM
  have hgain : value v M (X M) < v M (base 3) := by
    change value (coreShift v B z) M (X M) < value (coreShift v B z) M (X 3) at hM
    rw [h.raw_receipt,coreShift_value v B z M (X 3) (h.maximum.eligible.1.cores 3)] at hM
    simpa [h.shape,globalThreeOld,value] using hM
  refine ⟨M,hM3,?_,hgain⟩
  apply native_eq_bare_of_active_budgets v native (base 0) (base 1) (base 2) (base 3) X M
    (h.strict M) (by rw [← h.bases]; exact h.native_core M) ?_ hgain.le
  intro c hc
  simp only [Finset.mem_insert,Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl
  · exact h.raw_core_budget M 0 (by decide)
  · exact h.raw_core_budget M 1 (by decide)
  · exact h.raw_core_budget M 2 (by decide)

theorem GlobalThreeContext.simple_pad_one
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X) : v 1 (low 4) ≤ v 1 (low 2) := by
  have hh := h.maximum.single_pad_ge_free h.premium 1 (base 1) (low 2) (low 4)
    (h.inventory.core 1) (h.inventory.low 2) (by simp [h.shape,globalThreeOld]) h.free
  simpa [coreShift,h.inventory.low] using hh

theorem GlobalThreeContext.simple_pad_two
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X) : v 2 (low 4) ≤ v 2 (low 3) := by
  have hh := h.maximum.single_pad_ge_free h.premium 2 (base 2) (low 3) (low 4)
    (h.inventory.core 2) (h.inventory.low 3) (by simp [h.shape,globalThreeOld]) h.free
  simpa [coreShift,h.inventory.low] using hh

theorem GlobalThreeContext.old_zero
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X) (i : Agent) :
    value (coreShift v B z) i (X 0) = coreShift v B z i (base 0) +
      coreShift v B z i (low 0) + coreShift v B z i (low 1) := by
  simp [h.shape,globalThreeOld,value,h.inventory.base_ne_low,h.inventory.low_ne 0 1 (by decide)]
  ring

theorem GlobalThreeContext.old_one
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X) (i : Agent) :
    value (coreShift v B z) i (X 1) = coreShift v B z i (base 1) + coreShift v B z i (low 2) := by
  simp [h.shape,globalThreeOld,value,h.inventory.base_ne_low]

theorem GlobalThreeContext.old_two
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X) (i : Agent) :
    value (coreShift v B z) i (X 2) = coreShift v B z i (base 2) + coreShift v B z i (low 3) := by
  simp [h.shape,globalThreeOld,value,h.inventory.base_ne_low]

theorem GlobalThreeContext.old_bare
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X) (i : Agent) :
    value (coreShift v B z) i (X 3) = coreShift v B z i (base 3) := by
  simp [h.shape,globalThreeOld,value]

theorem GlobalThreeContext.pair_value
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X) (i j : Agent) (l : Fin 5) :
    value (coreShift v B z) i ({base j,low l} : Finset Good) =
      coreShift v B z i (base j) + coreShift v B z i (low l) := by
  simp [value,h.inventory.base_ne_low]

theorem GlobalThreeContext.triple_value
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X) (i j : Agent) (a b : Fin 5) (hab : a ≠ b) :
    value (coreShift v B z) i ({base j,low a,low b} : Finset Good) =
      coreShift v B z i (base j) + coreShift v B z i (low a) + coreShift v B z i (low b) := by
  simp [value,h.inventory.base_ne_low,h.inventory.low_ne a b hab]
  ring

theorem GlobalThreeContext.no_old_paid_layout
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X)
    (e : Agent → Agent) (he : Function.Bijective e) (K : Agent → Finset (Fin 5))
    (hdis : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hsize : (∑ i : Agent, (K i).card) ≤ 4)
    (hheads : ∀ j, OldPaidHeads (coreShift v B z) X (scalarLayoutBy base low e K j))
    (hgains : ∀ i, value (coreShift v B z) i (X i) ≤
      value (coreShift v B z) i (scalarLayoutBy base low e K i))
    (hstrict : ∃ i, value (coreShift v B z) i (X i) <
      value (coreShift v B z) i (scalarLayoutBy base low e K i)) : False := by
  have hY := h.inventory.layoutBy e he K hdis
  have hload := h.inventory.layoutBy_load e he K
  exact h.maximum.no_strict_receipt hY
    (literalEFX_of_old_paid_packets (coreShift v B z) X _ hheads hgains)
    (by omega) hgains hstrict

/-- Two paid core-plus-low quotes pay every literal head of the triple;
the core deletion is bounded by the premium, even at zero raw prices. -/
theorem scalar_triple_heads_from_quotes
    (w : Valuation) (i : Agent) (c a b : Good) (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b)
    (q : ℝ) (hpremium : w i a ≤ w i c)
    (hA : w i c + w i a ≤ q) (hB : w i c + w i b ≤ q) :
    HeadBound w i ({c,a,b} : Finset Good) q := by
  apply head_insert_pair_le i (by simp [Finset.card_insert_of_notMem,hab] : ({a,b} : Finset Good).card = 2)
    c (by simp [hca,hcb]) q
  · simp only [value,Finset.sum_pair hab]
    linarith
  · intro g hg
    rcases Finset.mem_insert.mp hg with he | he
    · subst g
      exact hA
    · have he := Finset.mem_singleton.mp he
      subst g
      exact hB

theorem GlobalThreeContext.double_old_quote
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X) (a : Fin 5) (ha : a = 0 ∨ a = 1) (i : Agent) :
    coreShift v B z i (base 0) + coreShift v B z i (low a) ≤ value (coreShift v B z) i (X i) := by
  have hs := le_of_not_gt (h.sources 0 (by decide) i)
  change value (coreShift v B z) i (X 0) ≤ value (coreShift v B z) i (X i) at hs
  rw [h.old_zero] at hs
  rcases ha with rfl | rfl <;> linarith [h.shift_nonneg i (low 0),h.shift_nonneg i (low 1)]

theorem GlobalThreeContext.weak_double_heads
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X)
    (hweak : ∀ i, value (coreShift v B z) i ({base 0,low 4} : Finset Good) ≤ value (coreShift v B z) i (X i))
    (a : Fin 5) (ha : a = 0 ∨ a = 1) :
    OldPaidHeads (coreShift v B z) X ({base 0,low 4,low a} : Finset Good) := by
  have ha4 : (4 : Fin 5) ≠ a := by rcases ha with rfl | rfl <;> decide
  intro i
  apply scalar_triple_heads_from_quotes (coreShift v B z) i (base 0) (low 4) (low a)
    (h.inventory.base_ne_low 0 4) (h.inventory.base_ne_low 0 a) (h.inventory.low_ne 4 a ha4) _
    (h.premium i (base 0) (h.inventory.core 0) (low 4) (h.inventory.low 4))
  · simpa only [h.pair_value] using hweak i
  · exact h.double_old_quote a ha i

theorem GlobalThreeContext.double_sum_ge_free
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X) :
    coreShift v B z 0 (low 4) ≤ coreShift v B z 0 (low 0) + coreShift v B z 0 (low 1) := by
  by_contra! hgain
  have h01 := h.inventory.low_ne 0 1 (by decide)
  apply h.maximum.no_reachable_reset 0 0 (base 0) (low 4) {low 0,low 1} ∅
    (by simp [h.shape,globalThreeOld]) (by simp [h.inventory.base_ne_low])
    (h.inventory.base_ne_low 0 4).symm (h.inventory.core 0) h.free (h.inventory.low 4)
    (by simp) (by simp [h01])
  · change value (coreShift v B z) 0 (X 0) <
      value (coreShift v B z) 0 ({base 0,low 4} : Finset Good)
    rw [h.old_zero,h.pair_value]
    linarith
  · simpa using h.simple_heads 0 (by decide) 4
  · exact Relation.ReflTransGen.refl

theorem GlobalThreeContext.weak_double_pad_ge_free
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X)
    (hweak : ∀ i, value (coreShift v B z) i ({base 0,low 4} : Finset Good) ≤ value (coreShift v B z) i (X i)) :
    coreShift v B z 0 (low 4) ≤ coreShift v B z 0 (low 0) ∧
      coreShift v B z 0 (low 4) ≤ coreShift v B z 0 (low 1) := by
  have h01 := h.inventory.low_ne 0 1 (by decide)
  have reset (a b : Fin 5) (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
      (hab : a ≠ b) (hAB : ({low a,low b} : Finset Good) = {low 0,low 1}) :
      coreShift v B z 0 (low 4) ≤ coreShift v B z 0 (low a) := by
    by_contra! hgain
    apply h.maximum.no_reachable_reset 0 0 (base 0) (low 4) {low 0,low 1} {low b}
      (by simp [h.shape,globalThreeOld]) (by simp [h.inventory.base_ne_low])
      (h.inventory.base_ne_low 0 4).symm (h.inventory.core 0) h.free (h.inventory.low 4)
      (by rcases hb with rfl | rfl <;> simp) (by simp [h01])
    · have old : X 0 = ({base 0,low a,low b} : Finset Good) := by
        rw [h.shape,globalThreeOld]
        change insert (base 0) ({low 0,low 1} : Finset Good) = insert (base 0) ({low a,low b} : Finset Good)
        rw [hAB]
      rw [old,h.triple_value 0 0 a b hab,h.triple_value 0 0 4 b (by rcases hb with rfl | rfl <;> decide)]
      linarith
    · exact h.weak_double_heads hweak b hb
    · exact Relation.ReflTransGen.refl
  exact ⟨reset 0 1 (Or.inl rfl) (Or.inr rfl) (by decide) rfl,
    reset 1 0 (Or.inr rfl) (Or.inl rfl) (by decide) (by rw [Finset.pair_comm])⟩

theorem ScalarInventory.layoutBy_value
    {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    (h : ScalarInventory B base low) (w : Valuation) (i : Agent)
    (e : Agent → Agent) (K : Agent → Finset (Fin 5)) :
    value w i (scalarLayoutBy base low e K i) = w i (base (e i)) + ∑ a ∈ K i, w i (low a) := by
  have hc : base (e i) ∉ (K i).image low := by
    intro hh
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hh
    exact h.low a (ha.symm ▸ h.core (e i))
  rw [scalarLayoutBy,value_insert w i _ _ hc]
  congr 1
  unfold value
  exact Finset.sum_image (fun a _ b _ he => h.lowInjective he)

theorem GlobalThreeContext.bare_heads
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X) (j : Agent) :
    OldPaidHeads (coreShift v B z) X ({base j} : Finset Good) := by
  intro i g hg
  have he := Finset.mem_singleton.mp hg
  subst g
  simpa [value] using value_nonnegative (coreShift v B z) h.shift_nonneg i (X i)

theorem GlobalThreeContext.hard_quote_self
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X) (i : Agent) (hi : i ≠ 3) :
    value (coreShift v B z) i ({base i,low 4} : Finset Good) ≤ value (coreShift v B z) i (X i) := by
  rcases scalarFourRowCases i with rfl | rfl | rfl | rfl
  · rw [h.pair_value,h.old_zero]
    linarith [h.double_sum_ge_free]
  · rw [h.pair_value,h.old_one]
    have hh := h.simple_pad_one
    simpa [coreShift,h.inventory.low] using add_le_add_left hh (coreShift v B z 1 (base 1))
  · rw [h.pair_value,h.old_two]
    have hh := h.simple_pad_two
    simpa [coreShift,h.inventory.low] using add_le_add_left hh (coreShift v B z 2 (base 2))
  · exact False.elim (hi rfl)

/-- A source cycle of one-pad quotes is paid by retaining each simple
source's own pad and giving the double source the physical free label. -/
theorem GlobalThreeContext.no_hard_source_permutation
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X)
    (e : Equiv.Perm Agent) (he3 : e 3 = 3)
    (hquotes : ∀ i, e i ≠ i → value (coreShift v B z) i (X i) <
      value (coreShift v B z) i ({base (e i),low 4} : Finset Good))
    (hmoved : ∃ i, e i ≠ i) : False := by
  classical
  let K : Agent → Finset (Fin 5) :=
    ![if e 0 = 0 then {0,1} else {4},{2},{3},∅]
  have hdis : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by
    intro i j hij
    by_cases h0 : e 0 = 0 <;> rcases scalarFourRowCases i with rfl | rfl | rfl | rfl <;> rcases scalarFourRowCases j with rfl | rfl | rfl | rfl <;> simp_all [K]
  have hsize : (∑ i : Agent, (K i).card) ≤ 4 := by
    by_cases h0 : e 0 = 0 <;> simp [K,h0,Fin.sum_univ_four]
  have hne3 (i : Agent) (hi : i ≠ 3) : e i ≠ 3 :=
    fun he => hi (e.injective (he.trans he3.symm))
  have strict (i : Agent) (hi : e i ≠ i) :
      value (coreShift v B z) i (X i) < value (coreShift v B z) i (scalarLayoutBy base low e K i) := by
    have hq := hquotes i hi
    rw [h.pair_value] at hq
    rw [h.inventory.layoutBy_value]
    rcases scalarFourRowCases i with rfl | rfl | rfl | rfl
    · simpa [K,hi] using hq
    · simp only [K,Matrix.cons_val_one,Matrix.cons_val_zero,Finset.sum_singleton]
      have hp := h.maximum.single_pad_ge_free h.premium 1 (base 1) (low 2) (low 4)
        (h.inventory.core 1) (h.inventory.low 2) (by simp [h.shape,globalThreeOld]) h.free
      linarith
    · rw [show K 2 = ({3} : Finset (Fin 5)) from rfl, Finset.sum_singleton]
      have hp := h.maximum.single_pad_ge_free h.premium 2 (base 2) (low 3) (low 4)
        (h.inventory.core 2) (h.inventory.low 3) (by simp [h.shape,globalThreeOld]) h.free
      linarith
    · exact False.elim (hi he3)
  have hgains (i : Agent) : value (coreShift v B z) i (X i) ≤
      value (coreShift v B z) i (scalarLayoutBy base low e K i) := by
    by_cases hi : e i = i
    · rw [h.inventory.layoutBy_value,hi]
      rcases scalarFourRowCases i with rfl | rfl | rfl | rfl
      · rw [h.old_zero]
        simp [K,hi,add_assoc]
      · rw [h.old_one]
        simp [K]
      · rw [h.old_two]
        simp [K]
      · rw [h.old_bare]
        simp [K]
    · exact (strict i hi).le
  refine h.no_old_paid_layout e e.bijective K hdis hsize ?_ hgains ?_
  · intro j
    rcases scalarFourRowCases j with rfl | rfl | rfl | rfl
    · by_cases h0 : e 0 = 0
      · have heq : scalarLayoutBy base low e K 0 = X 0 := by simp [scalarLayoutBy,K,h0,h.shape,globalThreeOld]
        rw [heq]
        exact fun i g hg => h.maximum.eligible.2.1 i 0 g hg
      · simpa [scalarLayoutBy,K,h0] using h.simple_heads (e 0) (hne3 0 (by decide)) 4
    · simpa [scalarLayoutBy,K] using h.simple_heads (e 1) (hne3 1 (by decide)) 2
    · simpa [scalarLayoutBy,K] using h.simple_heads (e 2) (hne3 2 (by decide)) 3
    · simpa [scalarLayoutBy,K,he3] using h.bare_heads 3
  · obtain ⟨i,hi⟩ := hmoved
    exact ⟨i,strict i hi⟩

/-- Finite source-quote cycle exclusion from actual profitable core
permutations. Only targets outside the bare row are permitted. -/
theorem source_quote_acyclic_of_permutations
    (D : Agent → Agent → Prop) (bare : Agent)
    (hnext : ∀ i j, D i j → j ≠ bare) (hself : ∀ i, ¬ D i i)
    (hperm : ∀ e : Equiv.Perm Agent, e bare = bare →
      (∀ i, e i ≠ i → D i (e i)) → (∃ i, e i ≠ i) → False) :
    ∀ i, ¬ Relation.TransGen D i i := by
  intro i hc
  cases hc with
  | single hi => exact hself i hi
  | @tail j _ hr hji =>
    have hib : i ≠ bare := hnext j i hji
    have hij : i ≠ j := by
      intro he
      subst j
      exact hself i hji
    obtain ⟨L,hL,hchain,hlastEq⟩ := simple_chain_of_transGen hr hij
    have members (s : Agent) (K : List Agent) (hs : s ≠ bare)
        (hc : List.IsChain D (s :: K)) : ∀ a ∈ s :: K, a ≠ bare := by
      induction K generalizing s with
      | nil =>
        intro a ha
        have he := List.mem_singleton.mp ha
        simpa only [he] using hs
      | cons t K ih =>
        obtain ⟨hst,hrest⟩ := List.isChain_cons_cons.mp hc
        intro a ha
        rcases List.mem_cons.mp ha with he | he
        · exact he.symm ▸ hs
        · exact ih t (hnext s t hst) hrest a he
    have hnodes := members i L hib hchain
    have hbare : bare ∉ i :: L := fun hh => hnodes bare hh rfl
    let e := pathPerm i L
    have heBare : e bare = bare := pathPerm_fix_outside i L bare hbare
    have hclose : D (L.getLastD i) i := by simpa only [hlastEq] using hji
    apply hperm e heBare
    · intro k hk
      by_cases hkl : k = L.getLastD i
      · subst k
        simpa only [e,pathPerm_last] using hclose
      · have hkm : k ∈ i :: L := by
          by_contra hn
          exact hk (pathPerm_fix_outside i L k hn)
        exact pathPerm_relation_before_last D i L hL hchain k hkm hkl
    · refine ⟨L.getLastD i,?_⟩
      rw [show e (L.getLastD i) = i from pathPerm_last i L]
      exact fun he => hij (he.trans hlastEq)

def GlobalWeakQuote (w : Valuation) (X : Agent → Finset Good)
    (base : Agent → Good) (low : Fin 5 → Good) (i j : Agent) : Prop :=
  j ≠ 3 ∧ if j = 0 then
    ∃ a : Fin 5, (a = 0 ∨ a = 1) ∧ value w i (X i) < value w i ({base 0,low 4,low a} : Finset Good)
  else value w i (X i) < value w i ({base j,low 4} : Finset Good)

theorem GlobalThreeContext.hard_quote_acyclic
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X) :
    ∀ i, ¬ Relation.TransGen (ScalarSimpleQuote (coreShift v B z) X 3 base (low 4)) i i := by
  apply source_quote_acyclic_of_permutations _ 3
  · exact fun i j hh => hh.1
  · intro i hi
    exact (not_lt_of_ge (h.hard_quote_self i hi.1)) hi.2
  · intro e he3 hq hm
    exact h.no_hard_source_permutation e he3 (fun i hi => (hq i hi).2) hm

theorem GlobalThreeContext.weak_quote_self
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X)
    (hweak : ∀ i, value (coreShift v B z) i ({base 0,low 4} : Finset Good) ≤ value (coreShift v B z) i (X i))
    (i : Agent) : ¬ GlobalWeakQuote (coreShift v B z) X base low i i := by
  rintro ⟨hi,hq⟩
  by_cases hi0 : i = 0
  · subst i
    simp only [if_pos rfl] at hq
    obtain ⟨a,ha,hq⟩ := hq
    have hpad := h.weak_double_pad_ge_free hweak
    rw [h.old_zero,h.triple_value 0 0 4 a (by rcases ha with rfl | rfl <;> decide)] at hq
    rcases ha with rfl | rfl <;> linarith [hpad.1,hpad.2]
  · simp only [hi0,if_false] at hq
    exact (not_lt_of_ge (h.hard_quote_self i hi)) hq

theorem GlobalThreeContext.no_weak_source_permutation
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X)
    (hweak : ∀ i, value (coreShift v B z) i ({base 0,low 4} : Finset Good) ≤ value (coreShift v B z) i (X i))
    (e : Equiv.Perm Agent) (he3 : e 3 = 3)
    (hquotes : ∀ i, e i ≠ i → GlobalWeakQuote (coreShift v B z) X base low i (e i))
    (hmoved : ∃ i, e i ≠ i) : False := by
  classical
  by_cases he0 : e 0 = 0
  · apply h.no_hard_source_permutation e he3 ?_ hmoved
    intro i hi
    have hei : e i ≠ 0 := fun hh => hi (by
      have hi0 : i = 0 := e.injective (hh.trans he0.symm)
      simpa only [hi0] using he0)
    have hh := (hquotes i hi).2
    simpa only [hei,if_false] using hh
  let q := e.symm 0
  have heq : e q = 0 := e.apply_symm_apply 0
  have hq0 : q ≠ 0 := fun hh => he0 (hh ▸ heq)
  have hq3 : q ≠ 3 := by
    intro hh
    have hh' : (3 : Agent) = 0 := by simpa only [hh,he3] using heq
    exact (by decide : (3 : Agent) ≠ 0) hh'
  have hqm : e q ≠ q := by rw [heq]; exact hq0.symm
  have hqQuote := (hquotes q hqm).2
  rw [heq] at hqQuote
  simp only [if_pos rfl] at hqQuote
  obtain ⟨a,ha,hqa⟩ := hqQuote
  let b : Fin 5 := if a = 0 then 1 else 0
  have hb : b = 0 ∨ b = 1 := by rcases ha with rfl | rfl <;> simp [b]
  have hab : a ≠ b := by rcases ha with rfl | rfl <;> simp [b]
  have h4a : (4 : Fin 5) ≠ a := by rcases ha with rfl | rfl <;> decide
  let K : Agent → Finset (Fin 5) := fun i =>
    if i = 3 then ∅ else if i = q then {4,a} else if i = 0 then {b} else if i = 1 then {2} else {3}
  have hq12 : q = 1 ∨ q = 2 := by
    rcases scalarFourRowCases q with hq' | hq' | hq' | hq'
    · exact False.elim (hq0 hq')
    · exact Or.inl hq'
    · exact Or.inr hq'
    · exact False.elim (hq3 hq')
  have hdis : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by
    rcases ha with ha | ha <;> rcases hq12 with hq' | hq' <;>
      simp only [K,b,ha,hq'] <;> decide
  have hsize : (∑ i : Agent, (K i).card) ≤ 4 := by
    rcases ha with ha | ha <;> rcases hq12 with hq' | hq' <;>
      simp only [K,b,ha,hq'] <;> decide
  have hne3 (i : Agent) (hi : i ≠ 3) : e i ≠ 3 := fun hh => hi (e.injective (hh.trans he3.symm))
  have hpad := h.weak_double_pad_ge_free hweak
  have hbpad : coreShift v B z 0 (low 4) ≤ coreShift v B z 0 (low b) := by
    rcases hb with hh | hh
    · simpa only [hh] using hpad.1
    · simpa only [hh] using hpad.2
  have hheadQ : scalarLayoutBy base low e K q = ({base 0,low 4,low a} : Finset Good) := by
    simp [scalarLayoutBy,K,hq3,heq]
  have hhead0 : scalarLayoutBy base low e K 0 = ({base (e 0),low b} : Finset Good) := by
    simp [scalarLayoutBy,K,hq0.symm]
  have strict (i : Agent) (hi : e i ≠ i) :
      value (coreShift v B z) i (X i) < value (coreShift v B z) i (scalarLayoutBy base low e K i) := by
    by_cases hiq : i = q
    · subst i
      rw [hheadQ]
      exact hqa
    by_cases hi0 : i = 0
    · subst i
      have hquote := (hquotes 0 he0).2
      simp only [he0,if_false] at hquote
      rw [hhead0,h.pair_value]
      rw [h.pair_value] at hquote
      linarith
    have hquote := (hquotes i hi).2
    have hei0 : e i ≠ 0 := fun hh => hiq (e.injective (hh.trans heq.symm))
    simp only [hei0,if_false] at hquote
    rw [h.pair_value] at hquote
    rw [h.inventory.layoutBy_value]
    rcases scalarFourRowCases i with rfl | rfl | rfl | rfl
    · exact False.elim (hi0 rfl)
    · have hK : K 1 = ({2} : Finset (Fin 5)) := by simp [K,hiq]
      rw [hK,Finset.sum_singleton]
      have hp := h.maximum.single_pad_ge_free h.premium 1 (base 1) (low 2) (low 4)
        (h.inventory.core 1) (h.inventory.low 2) (by simp [h.shape,globalThreeOld]) h.free
      linarith
    · simp only [K,show (2 : Agent) ≠ 3 by decide,if_false,hiq,if_false,
        show (2 : Agent) ≠ 0 by decide,show (2 : Agent) ≠ 1 by decide,Finset.sum_singleton]
      have hp := h.maximum.single_pad_ge_free h.premium 2 (base 2) (low 3) (low 4)
        (h.inventory.core 2) (h.inventory.low 3) (by simp [h.shape,globalThreeOld]) h.free
      linarith
    · exact False.elim (hi he3)
  have hgains (i : Agent) : value (coreShift v B z) i (X i) ≤
      value (coreShift v B z) i (scalarLayoutBy base low e K i) := by
    by_cases hi : e i = i
    · have hi0 : i ≠ 0 := fun hh => he0 (hh ▸ hi)
      have hiq : i ≠ q := fun hh => hqm (hh ▸ hi)
      rw [h.inventory.layoutBy_value,hi]
      rcases scalarFourRowCases i with rfl | rfl | rfl | rfl
      · exact False.elim (hi0 rfl)
      · rw [h.old_one]
        simp [K,hiq]
      · rw [h.old_two]
        simp [K,hiq]
      · rw [h.old_bare]
        simp [K]
    · exact (strict i hi).le
  apply h.no_old_paid_layout e e.bijective K hdis hsize ?_ hgains ⟨q,strict q hqm⟩
  intro j
  by_cases hjq : j = q
  · subst j
    rw [hheadQ]
    exact h.weak_double_heads hweak a ha
  by_cases hj0 : j = 0
  · subst j
    rw [hhead0]
    exact h.simple_heads (e 0) (hne3 0 (by decide)) b
  rcases scalarFourRowCases j with rfl | rfl | rfl | rfl
  · exact False.elim (hj0 rfl)
  · simpa [scalarLayoutBy,K,hjq] using h.simple_heads (e 1) (hne3 1 (by decide)) 2
  · simpa [scalarLayoutBy,K,hjq] using h.simple_heads (e 2) (hne3 2 (by decide)) 3
  · simpa [scalarLayoutBy,K,he3] using h.bare_heads 3

theorem GlobalThreeContext.weak_quote_acyclic
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X)
    (hweak : ∀ i, value (coreShift v B z) i ({base 0,low 4} : Finset Good) ≤ value (coreShift v B z) i (X i)) :
    ∀ i, ¬ Relation.TransGen (GlobalWeakQuote (coreShift v B z) X base low) i i := by
  apply source_quote_acyclic_of_permutations _ 3
  · exact fun i j hh => hh.1
  · exact h.weak_quote_self hweak
  · exact h.no_weak_source_permutation hweak

theorem GlobalThreeContext.simple_failed_quote
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X) (j : Agent) (hj : j = 1 ∨ j = 2)
    (hbad : ¬ OldPaidHeads (coreShift v B z) X (insert (low 4) (X j))) :
    ∃ i, value (coreShift v B z) i (X i) <
      value (coreShift v B z) i ({base j,low 4} : Finset Good) ∧
      ¬ Relation.ReflTransGen (StrictWholeEnvy (coreShift v B z) X) j i := by
  rcases hj with rfl | rfl
  · exact h.maximum.single_source_quote h.shift_nonneg h.premium 1 (h.sources 1 (by decide))
      (base 1) (low 2) (low 4) (h.inventory.core 1) (h.inventory.low 2)
      (by simp [h.shape,globalThreeOld]) h.free hbad
  · exact h.maximum.single_source_quote h.shift_nonneg h.premium 2 (h.sources 2 (by decide))
      (base 2) (low 3) (low 4) (h.inventory.core 2) (h.inventory.low 3)
      (by simp [h.shape,globalThreeOld]) h.free hbad

theorem GlobalThreeContext.double_failed_weak_quote
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X)
    (hweak : ∀ i, value (coreShift v B z) i ({base 0,low 4} : Finset Good) ≤ value (coreShift v B z) i (X i))
    (hbad : ¬ OldPaidHeads (coreShift v B z) X (insert (low 4) (X 0))) :
    ∃ (i : Agent) (a : Fin 5), (a = 0 ∨ a = 1) ∧ value (coreShift v B z) i (X i) <
      value (coreShift v B z) i ({base 0,low 4,low a} : Finset Good) := by
  classical
  have h01 := h.inventory.low_ne 0 1 (by decide)
  have h40 := h.inventory.low_ne 4 0 (by decide)
  have h41 := h.inventory.low_ne 4 1 (by decide)
  change ¬ (∀ i g, g ∈ insert (low 4) (X 0) →
    value (coreShift v B z) i ((insert (low 4) (X 0)).erase g) ≤ value (coreShift v B z) i (X i)) at hbad
  push_neg at hbad
  obtain ⟨i,g,hg,hdebt⟩ := hbad
  obtain ⟨Z,hZA,hsmall,⟨i,hi⟩,hheads⟩ := exists_literal_source_reset
    (coreShift v B z) h.shift_nonneg X 0 (base 0) (low 4) {low 0,low 1}
    (by simp [h.shape,globalThreeOld]) (by simp [h.inventory.base_ne_low])
    (by simp [h40,h41]) (h.inventory.base_ne_low 0 4).symm
    (fun i => h.premium i (base 0) (h.inventory.core 0) (low 4) (h.inventory.low 4))
    (fun i => le_of_not_gt (h.sources 0 (by decide) i)) ⟨i,g,hg,hdebt⟩
  have hZ0 : Z.card ≠ 0 := by
    intro he
    have hz := Finset.card_eq_zero.mp he
    rw [hz] at hi
    have hh : value (coreShift v B z) i (X i) < value (coreShift v B z) i ({base 0,low 4} : Finset Good) := by
      simpa using hi
    exact (not_lt_of_ge (hweak i)) hh
  have hZlt : Z.card < 2 := by simpa [h01] using hsmall
  have hZ1 : Z.card = 1 := by omega
  obtain ⟨a,hZa⟩ := Finset.card_eq_one.mp hZ1
  have ha : a ∈ ({low 0,low 1} : Finset Good) := hZA (by rw [hZa]; simp)
  rw [hZa] at hi
  rcases Finset.mem_insert.mp ha with he | he
  · refine ⟨i,0,Or.inl rfl,?_⟩
    simpa only [he] using hi
  · refine ⟨i,1,Or.inr rfl,?_⟩
    simpa only [Finset.mem_singleton.mp he] using hi

theorem GlobalThreeContext.ordinary_bare_arrow
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X) (M : Agent)
    (hgain : value v M (X M) < v M (base 3)) :
    StrictWholeEnvy (coreShift v B z) X M 3 := by
  change value (coreShift v B z) M (X M) < value (coreShift v B z) M (X 3)
  rw [h.raw_receipt,h.old_bare]
  simpa [coreShift,h.inventory.core 3] using add_lt_add_right hgain (z M)

theorem GlobalThreeContext.no_bare_single_mate_quote
    {v : Valuation} {native : Agent → Good} {x y : Good} {B : Finset Good} {z : Agent → ℝ}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : GlobalThreeContext v native x y B z base low lower X) (M : Agent) (hM : M = 1 ∨ M = 2)
    (hgain : value v M (X M) < v M (base 3)) :
    value (coreShift v B z) 3 ({base M,low 4} : Finset Good) ≤ value (coreShift v B z) 3 (X 3) := by
  by_contra! hquote
  have hr : Relation.ReflTransGen (StrictWholeEnvy (coreShift v B z) X) M 3 :=
    Relation.ReflTransGen.tail Relation.ReflTransGen.refl (h.ordinary_bare_arrow M hgain)
  rcases hM with rfl | rfl
  · exact h.maximum.no_reachable_single_quote h.premium 1 3 (base 1) (low 2) (low 4)
      (h.inventory.core 1) (h.inventory.low 2) (by simp [h.shape,globalThreeOld]) h.free hquote hr
  · exact h.maximum.no_reachable_single_quote h.premium 2 3 (base 2) (low 3) (low 4)
      (h.inventory.core 2) (h.inventory.low 3) (by simp [h.shape,globalThreeOld]) h.free hquote hr

end Pro22TwoClans
