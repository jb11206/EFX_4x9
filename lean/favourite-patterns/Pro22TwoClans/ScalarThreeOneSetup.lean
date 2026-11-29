import Pro22TwoClans.ScalarTwoTwoPackets
import Pro22TwoClans.ScalarCrossReset

/-! The exact two-source 3+1 scalar occupancy from the pinned third
method.  The four physical cores may change owners in a recut.
                                                 -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

def threeOneTails : Agent → Finset (Fin 5) := ![{0,1,2},{3},∅,∅]

def threeOneOld (base : Agent → Good) (low : Fin 5 → Good) : Agent → Finset Good :=
  scalarLayoutBy base low id threeOneTails

structure ScalarThreeOneContext (w : Valuation) (B : Finset Good)
    (base : Agent → Good) (low : Fin 5 → Good) (lower : Agent → ℝ)
    (X : Agent → Finset Good) : Prop where
  nonnegative : Nonnegative w
  inventory : ScalarInventory B base low
  shape : X = threeOneOld base low
  maximum : CoreBoundedMaximum w B lower 8 X
  premium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c
  source_zero : SeedSource w X 0
  source_one : SeedSource w X 1
  only_sources : ∀ i, SeedSource w X i → i = 0 ∨ i = 1

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : ScalarThreeOneContext w B base low lower X)

include h

theorem ScalarThreeOneContext.price_nonnegative (i j : Agent) (K : Finset (Fin 5)) :
    0 ≤ price w base low i j K := by
  rw [← packet_value h.inventory]
  exact value_nonnegative w h.nonnegative i _

theorem ScalarThreeOneContext.price_mono (i j : Agent) {K L : Finset (Fin 5)} (hKL : K ⊆ L) :
    price w base low i j K ≤ price w base low i j L := by
  have hh := Finset.sum_le_sum_of_subset_of_nonneg hKL (fun a _ _ => h.nonnegative i (low a))
  unfold price
  linarith

theorem ScalarThreeOneContext.two_heads (i j : Agent) (a b : Fin 5) (hab : a ≠ b)
    (q : ℝ) (hq : 0 ≤ q)
    (ha : price w base low i j {a} ≤ q) (hb : price w base low i j {b} ≤ q) :
    HeadBound w i (packet base low j {a,b}) q := by
  apply packet_head_bound h.inventory w h.premium i j {a,b} q hq
  intro c hc
  rcases Finset.mem_insert.mp hc with he | he
  · subst c
    simpa [hab,hab.symm] using hb
  · have he := Finset.mem_singleton.mp he
    subst c
    rw [Finset.erase_insert_of_ne hab,Finset.erase_singleton]
    exact ha

theorem ScalarThreeOneContext.three_heads (i j : Agent) (a b c : Fin 5)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (q : ℝ) (hq : 0 ≤ q)
    (hAB : price w base low i j {a,b} ≤ q)
    (hAC : price w base low i j {a,c} ≤ q)
    (hBC : price w base low i j {b,c} ≤ q) :
    HeadBound w i (packet base low j {a,b,c}) q := by
  apply packet_head_bound h.inventory w h.premium i j {a,b,c} q hq
  intro d hd
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl
  · simpa [hab,hac,hbc,hab.symm,hac.symm,hbc.symm] using hBC
  · rw [Finset.erase_insert_of_ne hab]
    simpa [hbc,hbc.symm] using hAC
  · rw [Finset.erase_insert_of_ne hac,Finset.erase_insert_of_ne hbc,Finset.erase_singleton]
    exact hAB

theorem ScalarThreeOneContext.old_packet (j : Agent) :
    X j = packet base low j (threeOneTails j) := by rw [h.shape]; rfl

theorem ScalarThreeOneContext.old_price (i j : Agent) :
    value w i (X j) = price w base low i j (threeOneTails j) := by
  rw [h.old_packet,packet_value h.inventory]

theorem ScalarThreeOneContext.free : ∀ i, low 4 ∉ X i := by
  intro i
  rw [h.old_packet]
  simp only [packet,Finset.mem_insert,Finset.mem_image,not_or]
  refine ⟨(h.inventory.base_ne_low i 4).symm,?_⟩
  rintro ⟨a,ha,he⟩
  have ha4 : a = 4 := h.inventory.lowInjective he
  fin_cases i <;> simp [threeOneTails,ha4] at ha

theorem ScalarThreeOneContext.load : physicalLoad X = 8 := by
  rw [h.shape,threeOneOld,h.inventory.layoutBy_load id Function.bijective_id threeOneTails]
  norm_num [threeOneTails,Fin.sum_univ_four]

theorem ScalarThreeOneContext.source_budget (i j : Agent) (hj : j = 0 ∨ j = 1) :
    price w base low i j (threeOneTails j) ≤ value w i (X i) := by
  rw [← h.old_price]
  rcases hj with rfl | rfl
  · exact le_of_not_gt (h.source_zero i)
  · exact le_of_not_gt (h.source_one i)

theorem ScalarThreeOneContext.core_budget (i j : Agent) (hj : j = 0 ∨ j = 1) :
    w i (base j) ≤ value w i (X i) := by
  have hnon : 0 ≤ ∑ a ∈ threeOneTails j, w i (low a) :=
    Finset.sum_nonneg (fun a _ => h.nonnegative i (low a))
  have hh := h.source_budget i j hj
  unfold price at hh
  linarith

theorem ScalarThreeOneContext.source_subpacket (i j : Agent) (hj : j = 0 ∨ j = 1)
    (K : Finset (Fin 5)) (hK : K ⊆ threeOneTails j) :
    price w base low i j K ≤ value w i (X i) := by
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hK (fun a _ _ => h.nonnegative i (low a))
  have hh := h.source_budget i j hj
  unfold price at hh ⊢
  linarith

theorem ScalarThreeOneContext.bare_packet (j : Agent) (hj0 : j ≠ 0) (hj1 : j ≠ 1) :
    X j = {base j} := by
  fin_cases j <;> simp_all [h.old_packet,packet,threeOneTails]

theorem ScalarThreeOneContext.simple_heads (j : Agent) (hj : j = 0 ∨ j = 1) (a : Fin 5) :
    OldPaidHeads w X (packet base low j {a}) := by
  apply layout_old_paid h.inventory w h.nonnegative h.premium X j {a}
  intro i b hb
  have he := Finset.mem_singleton.mp hb
  subst b
  simpa [price] using h.core_budget i j hj

theorem ScalarThreeOneContext.bare_heads (j : Agent) :
    OldPaidHeads w X (packet base low j ∅) := by
  apply layout_old_paid h.inventory w h.nonnegative h.premium X j ∅
  intro i b hb
  simpa using hb

theorem ScalarThreeOneContext.no_layout
    (e : Agent → Agent) (he : Function.Bijective e) (K : Agent → Finset (Fin 5))
    (hdis : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hsize : (∑ i : Agent, (K i).card) ≤ 4)
    (hE : LiteralEFX w (scalarLayoutBy base low e K))
    (hgains : ∀ i, value w i (X i) ≤ price w base low i (e i) (K i))
    (hstrict : ∃ i, value w i (X i) < price w base low i (e i) (K i)) : False := by
  have hY := h.inventory.layoutBy e he K hdis
  have hload := h.inventory.layoutBy_load e he K
  apply h.maximum.no_strict_receipt hY hE (by omega)
  · intro i
    simpa only [show scalarLayoutBy base low e K i = packet base low (e i) (K i) from rfl,
      packet_value h.inventory] using hgains i
  · obtain ⟨i,hi⟩ := hstrict
    refine ⟨i,?_⟩
    simpa only [show scalarLayoutBy base low e K i = packet base low (e i) (K i) from rfl,
      packet_value h.inventory] using hi

theorem ScalarThreeOneContext.append_complete (j : Agent)
    (hheads : OldPaidHeads w X (insert (low 4) (X j))) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let Y := appendFree X j (low 4)
  have hY := h.maximum.eligible.1.append j (low 4) h.free
  have hE := append_literalEFX_of_old_paid_heads w h.nonnegative X h.maximum.eligible.2.1
    j (low 4) (h.free j) hheads
  have hload := physicalLoad_append X j (low 4) (h.free j)
  exact ⟨Y,hY.complete (by rw [h.load] at hload; omega),hE,hY.cores⟩

theorem ScalarThreeOneContext.no_reachable_C_quote
    (i : Agent) (K : Finset (Fin 5)) (hK : K ⊆ ({0,1,2} : Finset (Fin 5)))
    (hcard : K.card < 3)
    (hquote : value w i (X i) < price w base low i 0 (insert 4 K))
    (hheads : OldPaidHeads w X (packet base low 0 (insert 4 K))) :
    ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 0 i := by
  intro hr
  apply h.maximum.no_reachable_reset 0 i (base 0) (low 4)
    (({0,1,2} : Finset (Fin 5)).image low) (K.image low)
    (by simpa [threeOneTails,packet] using h.old_packet 0)
    (by intro hm; obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hm; exact h.inventory.base_ne_low 0 a ha.symm)
    (h.inventory.base_ne_low 0 4).symm (h.inventory.core 0) h.free (h.inventory.low 4)
    (Finset.image_subset_image hK)
    (by rw [Finset.card_image_of_injective _ h.inventory.lowInjective,
      Finset.card_image_of_injective _ h.inventory.lowInjective,
      show ({0,1,2} : Finset (Fin 5)).card = 3 by decide]; exact hcard)
  · simpa [packet,Finset.image_insert,← packet_value h.inventory] using hquote
  · simpa [packet,Finset.image_insert] using hheads
  · exact hr

theorem ScalarThreeOneContext.no_reachable_D_quote (i : Agent)
    (hquote : value w i (X i) < price w base low i 1 {4}) :
    ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 1 i := by
  apply h.maximum.no_reachable_single_quote h.premium 1 i (base 1) (low 3) (low 4)
    (h.inventory.core 1) (h.inventory.low 3)
    (by simpa [packet,threeOneTails] using h.old_packet 1) h.free
  simpa [packet,← packet_value h.inventory] using hquote

theorem ScalarThreeOneContext.simple_pad_ge_free : w 1 (low 4) ≤ w 1 (low 3) := by
  exact h.maximum.single_pad_ge_free h.premium 1 (base 1) (low 3) (low 4)
    (h.inventory.core 1) (h.inventory.low 3)
    (by simpa [packet,threeOneTails] using h.old_packet 1) h.free

theorem ScalarThreeOneContext.simple_failed_quote
    (hbad : ¬ OldPaidHeads w X (insert (low 4) (X 1))) :
    ∃ i, value w i (X i) < price w base low i 1 {4} ∧
      ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 1 i := by
  obtain ⟨i,hi,hreach⟩ := h.maximum.single_source_quote h.nonnegative h.premium 1 h.source_one
    (base 1) (low 3) (low 4) (h.inventory.core 1) (h.inventory.low 3)
    (by simpa [packet,threeOneTails] using h.old_packet 1) h.free hbad
  exact ⟨i,by simpa [price,value,h.inventory.base_ne_low] using hi,hreach⟩

theorem ScalarThreeOneContext.source_reach (i : Agent) :
    Relation.ReflTransGen (StrictWholeEnvy w X) 0 i ∨
      Relation.ReflTransGen (StrictWholeEnvy w X) 1 i := by
  obtain ⟨s,hs,hr⟩ := h.maximum.some_source_reaches i
  rcases h.only_sources s hs with rfl | rfl
  · exact Or.inl hr
  · exact Or.inr hr

end

end Pro22TwoClans
