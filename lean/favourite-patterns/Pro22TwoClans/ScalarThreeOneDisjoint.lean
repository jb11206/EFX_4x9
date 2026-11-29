import Pro22TwoClans.ScalarThreeOneSConeComplete

/-! The actual disjoint two-source graph in the 3+1 occupancy.  These
lemmas record only old receipts and physical path turnovers; no terminal
existence assertion is an assumption.  UNCHECKED pending pinned replay. -/

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

structure DisjointThreeOneContext (w : Valuation) (B : Finset Good)
    (base : Agent → Good) (low : Fin 5 → Good) (lower : Agent → ℝ)
    (X : Agent → Finset Good) : Prop where
  old : ScalarThreeOneContext w B base low lower X
  graph : ∀ i j, StrictWholeEnvy w X i j ↔
    (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2)

def disjointCrossMap (i j r : Agent) : Agent :=
  if r = i then 0 else if r = j then 1 else if r = 0 ∨ r = 3 then 3 else 2

theorem disjointCrossMap_bijective (i j : Agent) (hi : i = 1 ∨ i = 2)
    (hj : j = 0 ∨ j = 3) : Function.Bijective (disjointCrossMap i j) := by
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  all_goals decide

noncomputable def disjointCrossPerm (i j : Agent) (hi : i = 1 ∨ i = 2)
    (hj : j = 0 ∨ j = 3) : Equiv.Perm Agent :=
  Equiv.ofBijective (disjointCrossMap i j) (disjointCrossMap_bijective i j hi hj)

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : DisjointThreeOneContext w B base low lower X)

include h

theorem DisjointThreeOneContext.S_reaches (i : Agent) (hi : i = 0 ∨ i = 3) :
    Relation.ReflTransGen (StrictWholeEnvy w X) 0 i := by
  rcases hi with rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ((h.graph 0 3).mpr (by simp))

theorem DisjointThreeOneContext.T_reaches (i : Agent) (hi : i = 1 ∨ i = 2) :
    Relation.ReflTransGen (StrictWholeEnvy w X) 1 i := by
  rcases hi with rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ((h.graph 1 2).mpr (by simp))

theorem DisjointThreeOneContext.not_S_reaches (i : Agent) (hi : i = 1 ∨ i = 2) :
    ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 0 i := by
  rcases hi with rfl | rfl
  · intro hr
    exact (by decide : (0 : Agent) ≠ 1)
      (source_reachable_only_itself w X 0 1 h.old.source_one hr)
  · intro hr
    rcases two_source_reach_two (StrictWholeEnvy w X) h.old.source_zero h.old.source_one
        (by simp [StrictWholeEnvy]) hr with he | he
    · simpa [h.graph] using he
    · have hh := (h.graph 3 2).mp he.2
      simp at hh

theorem DisjointThreeOneContext.not_T_reaches (i : Agent) (hi : i = 0 ∨ i = 3) :
    ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 1 i := by
  rcases hi with rfl | rfl
  · intro hr
    exact (by decide : (1 : Agent) ≠ 0)
      (source_reachable_only_itself w X 1 0 h.old.source_zero hr)
  · intro hr
    let e : Equiv.Perm Agent := Equiv.swap 0 1
    have he2 : e 2 = 2 := by decide
    have he3 : e 3 = 3 := by decide
    let E : Agent → Agent → Prop := fun i j => StrictWholeEnvy w X (e i) (e j)
    have h0 (i : Agent) : ¬ E i 0 := by simpa [E,e] using h.old.source_one (e i)
    have h1 (i : Agent) : ¬ E i 1 := by simpa [E,e] using h.old.source_zero (e i)
    have hr' : Relation.ReflTransGen E 0 3 := by
      apply (scalar_reach_rename_iff (StrictWholeEnvy w X) e 0 3).mpr
      simpa [he3,e] using hr
    rcases two_source_reach_three E h0 h1 (by simp [E,e,StrictWholeEnvy]) hr' with he | he
    · have hh : StrictWholeEnvy w X 1 3 := by simpa [E,he2,he3,e] using he
      simpa [h.graph] using hh
    · have hh : StrictWholeEnvy w X 2 3 := by simpa [E,he2,he3,e] using he.2
      simpa [h.graph] using hh

theorem DisjointThreeOneContext.old_budget (i j : Agent)
    (hij : ¬ ((i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2))) :
    value w i (X j) ≤ value w i (X i) := by
  apply le_of_not_gt
  intro he
  exact hij ((h.graph i j).mp he)

theorem DisjointThreeOneContext.sink_budget (i : Agent) (hi : i = 2 ∨ i = 3) (j : Agent) :
    value w i (X j) ≤ value w i (X i) := by
  apply h.old_budget
  rcases hi with rfl | rfl <;> simp

theorem DisjointThreeOneContext.S_gain : value w 0 (X 0) < w 0 (base 3) := by
  have hh := (h.graph 0 3).mpr (by simp)
  change value w 0 (X 0) < value w 0 (X 3) at hh
  simpa [h.old.old_price,threeOneTails,price] using hh

theorem DisjointThreeOneContext.T_gain : value w 1 (X 1) < w 1 (base 2) := by
  have hh := (h.graph 1 2).mpr (by simp)
  change value w 1 (X 1) < value w 1 (X 2) at hh
  simpa [h.old.old_price,threeOneTails,price] using hh

theorem DisjointThreeOneContext.S_buys_F : w 0 (base 2) ≤ value w 0 (X 0) := by
  simpa [h.old.old_price,threeOneTails,price] using h.old_budget 0 2 (by simp)

theorem DisjointThreeOneContext.T_buys_G : w 1 (base 3) ≤ value w 1 (X 1) := by
  simpa [h.old.old_price,threeOneTails,price] using h.old_budget 1 3 (by simp)

theorem DisjointThreeOneContext.I_buys_G : w 2 (base 3) ≤ w 2 (base 2) := by
  simpa [h.old.old_price,threeOneTails,price] using h.sink_budget 2 (Or.inl rfl) 3

theorem DisjointThreeOneContext.J_buys_F : w 3 (base 2) ≤ w 3 (base 3) := by
  simpa [h.old.old_price,threeOneTails,price] using h.sink_budget 3 (Or.inr rfl) 2

theorem DisjointThreeOneContext.force_C
    (j : Agent) (hj : j = 0 ∨ j = 3) (K L : Finset (Fin 5))
    (hd : Disjoint K L) (hsize : K.card + L.card ≤ 4)
    (hquote : value w j (X j) < price w base low j 1 L)
    (hC : OldPaidHeads w X (packet base low 0 K))
    (hD : OldPaidHeads w X (packet base low 1 L)) :
    ∀ i, i = 1 ∨ i = 2 → price w base low i 0 K ≤ value w i (X i) := by
  intro i hi
  by_contra! hbad
  obtain ⟨hij,e,hei,hej,hother⟩ := h.old.cross_paths i j (h.not_S_reaches i hi)
    (h.not_T_reaches j hj)
  exact h.old.no_old_paid_turnover_gain i j hij e hei hej K L hd hsize hC hD
    hbad.le hquote.le (Or.inl hbad) hother

theorem DisjointThreeOneContext.force_D
    (i : Agent) (hi : i = 1 ∨ i = 2) (K L : Finset (Fin 5))
    (hd : Disjoint K L) (hsize : K.card + L.card ≤ 4)
    (hquote : value w i (X i) < price w base low i 0 K)
    (hC : OldPaidHeads w X (packet base low 0 K))
    (hD : OldPaidHeads w X (packet base low 1 L)) :
    ∀ j, j = 0 ∨ j = 3 → price w base low j 1 L ≤ value w j (X j) := by
  intro j hj
  by_contra! hbad
  obtain ⟨hij,e,hei,hej,hother⟩ := h.old.cross_paths i j (h.not_S_reaches i hi)
    (h.not_T_reaches j hj)
  exact h.old.no_old_paid_turnover_gain i j hij e hei hej K L hd hsize hC hD
    hquote.le hbad.le (Or.inl hquote) hother

theorem DisjointThreeOneContext.force_D_on_T
    (j : Agent) (hj : j = 0 ∨ j = 3) (K L : Finset (Fin 5))
    (hd : Disjoint K L) (hsize : K.card + L.card ≤ 4)
    (hquote : value w j (X j) < price w base low j 0 K)
    (hC : OldPaidHeads w X (packet base low 0 K))
    (hD : OldPaidHeads w X (packet base low 1 L)) :
    ∀ i, i = 1 ∨ i = 2 → price w base low i 1 L ≤ value w i (X i) := by
  intro i hi
  by_contra! hbad
  obtain ⟨hij,e,hei,hej,hother⟩ := h.old.cross_paths i j (h.not_S_reaches i hi)
    (h.not_T_reaches j hj)
  let f := e.trans (Equiv.swap 0 1)
  have hfj : f j = 0 := by simp [f,Equiv.trans_apply,hej]
  have hfi : f i = 1 := by simp [f,Equiv.trans_apply,hei]
  have hkeep (r : Agent) (hrj : r ≠ j) (hri : r ≠ i) :
      value w r (X r) ≤ value w r (X (f r)) := by
    have hr0 : e r ≠ 0 := fun hh => hri (e.injective (hh.trans hei.symm))
    have hr1 : e r ≠ 1 := fun hh => hrj (e.injective (hh.trans hej.symm))
    simpa [f,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne hr0 hr1]
      using hother r hri hrj
  exact h.old.no_old_paid_turnover_gain j i hij.symm f hfj hfi K L hd hsize hC hD
    hquote.le hbad.le (Or.inl hquote) hkeep

theorem DisjointThreeOneContext.cross_map_other
    (i j : Agent) (hi : i = 1 ∨ i = 2) (hj : j = 0 ∨ j = 3)
    (r : Agent) (hri : r ≠ i) (hrj : r ≠ j) :
    value w r (X r) ≤ value w r (X (disjointCrossPerm i j hi hj r)) := by
  change value w r (X r) ≤ value w r (X (disjointCrossMap i j r))
  by_cases hr : r = 0 ∨ r = 3
  · rcases hr with rfl | rfl
    · simpa [disjointCrossMap,hri,hrj,h.old.old_price,threeOneTails,price] using h.S_gain.le
    · simp [disjointCrossMap,hri,hrj]
  · have hr' : r = 1 ∨ r = 2 := by fin_cases r <;> simp_all
    rcases hr' with rfl | rfl
    · simpa [disjointCrossMap,hri,hrj,h.old.old_price,threeOneTails,price] using h.T_gain.le
    · simp [disjointCrossMap,hri,hrj]

/-- Crossing a C quote opposite a left D quote: the other left row
really receives the bare G core.  Its head budget can therefore be G,
even when its old source receipt was smaller. -/
theorem DisjointThreeOneContext.force_C_with_G
    (j : Agent) (hj : j = 0 ∨ j = 3) (K L : Finset (Fin 5))
    (hd : Disjoint K L) (hsize : K.card + L.card ≤ 4)
    (hquote : value w j (X j) < price w base low j 1 L)
    (hCj : HeadBound w j (packet base low 0 K) (value w j (X j)))
    (hCr : ∀ r, r = 1 ∨ r = 2 → HeadBound w r (packet base low 0 K) (value w r (X r)))
    (hCl : ∀ r, r = 0 ∨ r = 3 → r ≠ j → HeadBound w r (packet base low 0 K) (w r (base 3)))
    (hD : OldPaidHeads w X (packet base low 1 L)) :
    ∀ i, i = 1 ∨ i = 2 → price w base low i 0 K ≤ value w i (X i) := by
  intro i hi
  by_contra! hbad
  have hij : i ≠ j := by rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide
  let e := disjointCrossPerm i j hi hj
  have hei : e i = 0 := by simp [e,disjointCrossPerm,disjointCrossMap]
  have hej : e j = 1 := by simp [e,disjointCrossPerm,disjointCrossMap,hij.symm]
  have hother := h.cross_map_other i j hi hj
  let Y := pooledTurnover X e i j (packet base low 0 K) (packet base low 1 L)
  have gains (r : Agent) : value w r (X r) ≤ value w r (Y r) := by
    by_cases hri : r = i
    · subst r
      simpa [Y,pooledTurnover,packet_value h.old.inventory] using hbad.le
    by_cases hrj : r = j
    · subst r
      simpa [Y,pooledTurnover,hij.symm,packet_value h.old.inventory] using hquote.le
    · simpa [Y,pooledTurnover,hri,hrj] using hother r hri hrj
  apply h.old.no_turnover_gain i j hij e hei hej K L hd hsize ?_
    hbad.le hquote.le (Or.inl hbad) hother
  apply h.old.turnover_efx i j e hei hej K L
  · intro r g hg
    by_cases hri : r = i
    · subst r
      simpa [Y,pooledTurnover] using value_erase_le w h.old.nonnegative i _ g hg
    by_cases hrj : r = j
    · subst r
      exact (hCj g hg).trans (gains j)
    by_cases hrl : r = 0 ∨ r = 3
    · have hb : value w r (Y r) = w r (base 3) := by
        simp [Y,pooledTurnover,hri,hrj,e,disjointCrossPerm,disjointCrossMap,hrl,
          h.old.old_price,threeOneTails,price]
      rw [hb]
      exact hCl r hrl hrj g hg
    · have hrr : r = 1 ∨ r = 2 := by fin_cases r <;> simp_all
      exact (hCr r hrr g hg).trans (gains r)
  · intro r g hg
    exact (hD r g hg).trans (gains r)

/-- A strict own-C gain at S can force a D quote anywhere on the T
path.  Only the actual new S receipt, rather than its old price, must
pay the D heads at S. -/
theorem DisjointThreeOneContext.force_D_with_S_gain
    (K L : Finset (Fin 5)) (hd : Disjoint K L) (hsize : K.card + L.card ≤ 4)
    (hquote : value w 0 (X 0) < price w base low 0 0 K)
    (hC : ∀ r, r ≠ 0 → HeadBound w r (packet base low 0 K) (value w r (X r)))
    (hD0 : HeadBound w 0 (packet base low 1 L) (price w base low 0 0 K))
    (hD : ∀ r, r ≠ 0 → HeadBound w r (packet base low 1 L) (value w r (X r))) :
    ∀ i, i = 1 ∨ i = 2 → price w base low i 1 L ≤ value w i (X i) := by
  intro i hi
  by_contra! hbad
  obtain ⟨h0i,e,he0,hei,hother⟩ := h.old.root_T_path i (h.T_reaches i hi)
  let Y := pooledTurnover X e 0 i (packet base low 0 K) (packet base low 1 L)
  have gains (r : Agent) : value w r (X r) ≤ value w r (Y r) := by
    by_cases hr0 : r = 0
    · subst r
      simpa [Y,pooledTurnover,packet_value h.old.inventory] using hquote.le
    by_cases hri : r = i
    · subst r
      simpa [Y,pooledTurnover,h0i.symm,packet_value h.old.inventory] using hbad.le
    · simpa [Y,pooledTurnover,hr0,hri] using hother r hr0 hri
  apply h.old.no_turnover_gain 0 i h0i e he0 hei K L hd hsize ?_
    hquote.le hbad.le (Or.inl hquote) hother
  apply h.old.turnover_efx 0 i e he0 hei K L
  · intro r g hg
    by_cases hr0 : r = 0
    · subst r
      simpa [Y,pooledTurnover] using value_erase_le w h.old.nonnegative 0 _ g hg
    · exact (hC r hr0 g hg).trans (gains r)
  · intro r g hg
    by_cases hr0 : r = 0
    · subst r
      simpa [Y,pooledTurnover,packet_value h.old.inventory] using hD0 g hg
    · exact (hD r hr0 g hg).trans (gains r)

theorem DisjointThreeOneContext.finish_layout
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
