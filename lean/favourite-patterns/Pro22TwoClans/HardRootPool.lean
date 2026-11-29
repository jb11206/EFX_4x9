import Pro22TwoClans.HardSourceReduction
import Pro22TwoClans.ScalarPeaks

/-!
# Physical source-pool moves for the hard root chain

The C packet uses any at-most-two physical old source lows from x,y,t;
the hard root takes D+q.  All stock, core retention, and cardinality
bounds are checked before the path and price arguments are applied.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

variable {w : Valuation} {priority : Equiv.Perm Agent}
  {C D F G x y t p q : Good} {X : Agent → Finset Good}

theorem DoubleSingleConfig.source_pool_low
    (h : DoubleSingleConfig w priority C D F G x y t p q X)
    (g : Good) (hg : g ∈ ({x,y,t} : Finset Good)) : g ∉ ({C,D,F,G} : Finset Good) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl
  · exact h.inventory.low 0
  · exact h.inventory.low 1
  · exact h.inventory.low 2

theorem DoubleSingleConfig.root_pool_state
    (h : DoubleSingleConfig w priority C D F G x y t p q X)
    (U : Finset Good) (hU : U ⊆ ({x,y,t} : Finset Good)) (hcard : U.card ≤ 2)
    (i : Agent) (hi0 : i ≠ 0) (e : Equiv.Perm Agent) (hei : e i = 0) (he0 : e 0 = 1) :
    PartialCoreState {C,D,F,G} (pooledTurnover X e i 0 (insert C U) {D,q}) ∧
      physicalLoad (pooledTurnover X e i 0 (insert C U) {D,q}) ≤ 8 := by
  classical
  have hCU : C ∉ U := fun hm => h.source_pool_low C (hU hm) (by simp)
  have hDU : D ∉ U := fun hm => h.source_pool_low D (hU hm) (by simp)
  have hqU : q ∉ U := by
    intro hm
    have hh := hU hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with he | he | he
    · exact (h.inventory.low_ne 0 4 (by decide)) he.symm
    · exact (h.inventory.low_ne 1 4 (by decide)) he.symm
    · exact (h.inventory.low_ne 2 4 (by decide)) he.symm
  have hCD : C ≠ D := h.inventory.core_ne 0 1 (by decide)
  have hCq : C ≠ q := h.inventory.base_ne_low 0 4
  have hDq : D ≠ q := h.inventory.base_ne_low 1 4
  have hstock : insert C U ∪ ({D,q} : Finset Good) ⊆ insert q (X 0 ∪ X 1) := by
    intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · rcases Finset.mem_insert.mp hg with he | he
      · subst g
        simp [h.shape]
      · have hm := hU he
        simp only [Finset.mem_insert,Finset.mem_singleton] at hm
        rcases hm with rfl | rfl | rfl <;> simp [h.shape]
    · simp only [Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl | rfl <;> simp [h.shape]
  have hd : Disjoint (insert C U) ({D,q} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro g hg hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg hr
    rcases hr with dd|qq
    · subst g
      exact hg.elim hCD.symm hDU
    · subst g
      exact hg.elim hCq.symm hqU
  have hQcore : ∃! c, c ∈ ({C,D,F,G} : Finset Good) ∧ c ∈ insert C U := by
    refine ⟨C,⟨by simp,by simp⟩,?_⟩
    intro c hc
    rcases Finset.mem_insert.mp hc.2 with he | he
    · exact he
    · exact False.elim (h.source_pool_low c (hU he) hc.1)
  have hRcore : ∃! c, c ∈ ({C,D,F,G} : Finset Good) ∧ c ∈ ({D,q} : Finset Good) := by
    refine ⟨D,⟨by simp,by simp⟩,?_⟩
    intro c hc
    have hm : c = D ∨ c = q := by simpa using hc.2
    rcases hm with he | he
    · exact he
    · exact False.elim (h.inventory.low 4 (he ▸ hc.1))
  have hkeep : ∀ c ∈ ({C,D,F,G} : Finset Good), c ∈ X 0 ∪ X 1 → c ∈ insert C U ∪ ({D,q} : Finset Good) := by
    intro c hc hm
    rcases Finset.mem_union.mp hm with hm | hm
    · have he : c = C := (h.maximum.state.cores 0).unique
        ⟨hc,hm⟩ ⟨by simp,by simp [h.shape]⟩
      simp [he]
    · have he : c = D := (h.maximum.state.cores 1).unique
        ⟨hc,hm⟩ ⟨by simp,by simp [h.shape]⟩
      simp [he]
  have hQsize : (insert C U).card ≤ (X 0).card := by
    rw [Finset.card_insert_of_notMem hCU]
    have hh : (X 0).card = 3 := by
      simp [h.shape,(show C≠x from h.inventory.base_ne_low 0 0),(show C≠y from h.inventory.base_ne_low 0 1),
        (show x≠y from h.inventory.low_ne 0 1 (by decide))]
    omega
  have hRsize : ({D,q} : Finset Good).card ≤ (X 1).card := by
    simp [h.shape,hDq,(show D≠t from h.inventory.base_ne_low 1 2)]
  exact ⟨pooled_turnover_state h.maximum.state 0 1 i 0 hi0 e hei he0
      (insert C U) {D,q} q h.free hstock hd hQcore hRcore hkeep,
    (pooled_turnover_load X 0 1 i 0 hi0 e hei he0 (insert C U) {D,q} hQsize hRsize).trans
      h.bounded.eligible.2.2.1⟩

/-- Any old-paid C-packet quote on the actual T cone crosses the hard
root D+q receipt, contradicting the selected maximum. -/
theorem DoubleSingleConfig.no_root_pool_quote
    (h : DoubleSingleConfig w priority C D F G x y t p q X)
    (hD : value w 0 (X 0) < w 0 D + w 0 q)
    (U : Finset Good) (hU : U ⊆ ({x,y,t} : Finset Good)) (hcard : U.card ≤ 2)
    (hheads : OldPaidHeads w X (insert C U))
    (i : Agent) (hr : Relation.ReflTransGen (StrictWholeEnvy w X) 1 i)
    (hquote : value w i (X i) < value w i (insert C U)) : False := by
  have hi0 : i ≠ 0 := by
    intro he
    subst i
    exact (by decide : (1 : Agent) ≠ 0) (source_reachable_only_itself w X 1 0 h.sourceS hr)
  obtain ⟨e,hei,he0,hother⟩ := h.cross_T_path_at_root i hr
  let Y := pooledTurnover X e i 0 (insert C U) {D,q}
  have stock := h.root_pool_state U hU hcard i hi0 e hei he0
  have hDq : D ≠ q := h.inventory.base_ne_low 1 4
  have hgains (k : Agent) : value w k (X k) ≤ value w k (Y k) := by
    by_cases hki : k = i
    · subst k
      simpa [Y,pooledTurnover] using hquote.le
    by_cases hk0 : k = 0
    · subst k
      simpa [Y,pooledTurnover,hi0.symm,value,hDq] using hD.le
    · simpa [Y,pooledTurnover,hki,hk0] using hother k hki hk0
  have hE := pooled_turnover_literalEFX w X h.maximum.efx e i 0 (insert C U) {D,q}
    hheads (h.raw_pair_heads D (Or.inr (Or.inl rfl)) 4) hgains
  exact h.bounded.no_strict_receipt stock.1 hE stock.2 hgains
    ⟨i,by simpa [Y,pooledTurnover] using hquote⟩

structure HardRootChainConfig (w : Valuation) (priority : Equiv.Perm Agent)
    (C D F G x y t p q : Good) (X : Agent → Finset Good) : Prop where
  old : DoubleSingleConfig w priority C D F G x y t p q X
  hardD : value w 0 (X 0) < w 0 D + w 0 q
  hardC : value w 3 (X 3) < w 3 C + w 3 q
  arrowTI : StrictWholeEnvy w X 1 2
  arrowIJ : StrictWholeEnvy w X 2 3
  peakFirst : PeakFirst w {x,y,t,p,q} priority

end Pro22TwoClans
