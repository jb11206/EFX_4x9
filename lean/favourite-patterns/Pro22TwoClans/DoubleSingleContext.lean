import Pro22TwoClans.WeakNonsourceComplete
import Pro22TwoClans.ScalarReindex

/-!
# The actual two-source double/single scalar context

This records physical stock and a preselected lex maximum, then proves
the own-source reach exclusions used by the weak and hard repair cases.
No completion theorem is a field of the context.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

structure DoubleSingleConfig (w : Valuation) (priority : Equiv.Perm Agent)
    (C D F G x y t p q : Good) (X : Agent → Finset Good) : Prop where
  nonnegative : Nonnegative w
  inventory : ScalarInventory {C,D,F,G} (![C,D,F,G] : Agent → Good)
    (![x,y,t,p,q] : Fin 5 → Good)
  maximum : ScalarLexMaximum w {C,D,F,G} priority X
  shape : X = ![{C,x,y},{D,t},{F,p},{G}]
  premium : ∀ i c, c ∈ ({C,D,F,G} : Finset Good) →
    ∀ l, l ∉ ({C,D,F,G} : Finset Good) → w i l ≤ w i c
  sourceS : SeedSource w X 0
  sourceT : SeedSource w X 1
  onlySources : ∀ s, SeedSource w X s → s = 0 ∨ s = 1
  free : ∀ i, q ∉ X i

variable {w : Valuation} {priority : Equiv.Perm Agent}
  {C D F G x y t p q : Good} {X : Agent → Finset Good}

theorem DoubleSingleConfig.bounded
    (h : DoubleSingleConfig w priority C D F G x y t p q X) :
    CoreBoundedMaximum w {C,D,F,G} (fun i => value w i (X i)) 8 X :=
  h.maximum.toCoreBoundedMaximum h.nonnegative h.premium

theorem DoubleSingleConfig.sourceC
    (h : DoubleSingleConfig w priority C D F G x y t p q X) (i : Agent) :
    w i C + w i x + w i y ≤ value w i (X i) := by
  have hh : value w i (X 0) ≤ value w i (X i) := le_of_not_gt (h.sourceS i)
  have hCx : C ≠ x := h.inventory.base_ne_low 0 0
  have hCy : C ≠ y := h.inventory.base_ne_low 0 1
  have hxy : x ≠ y := h.inventory.low_ne 0 1 (by decide)
  simpa [h.shape,value,hCx,hCy,hxy,add_assoc] using hh

theorem DoubleSingleConfig.sourceD
    (h : DoubleSingleConfig w priority C D F G x y t p q X) (i : Agent) :
    w i D + w i t ≤ value w i (X i) := by
  have hh : value w i (X 1) ≤ value w i (X i) := le_of_not_gt (h.sourceT i)
  have hDt : D ≠ t := h.inventory.base_ne_low 1 2
  simpa [h.shape,value,hDt] using hh

theorem DoubleSingleConfig.value_mixed
    (h : DoubleSingleConfig w priority C D F G x y t p q X) (i : Agent) :
    value w i ({C,x,q} : Finset Good) = w i C + w i x + w i q := by
  have hCx : C ≠ x := h.inventory.base_ne_low 0 0
  have hCq : C ≠ q := h.inventory.base_ne_low 0 4
  have hxq : x ≠ q := h.inventory.low_ne 0 4 (by decide)
  simp [value,hCx,hCq,hxq,add_assoc]

theorem DoubleSingleConfig.mixed_heads
    (h : DoubleSingleConfig w priority C D F G x y t p q X)
    (hweak : ∀ i, w i C + w i q ≤ value w i (X i)) :
    OldPaidHeads w X ({C,x,q} : Finset Good) := by
  intro i g hg
  have hCx : w i C + w i x ≤ value w i (X i) := by
    linarith [h.sourceC i,h.nonnegative i y]
  exact opposite_triple_heads w i C x q (h.inventory.base_ne_low 0 0)
    (h.inventory.base_ne_low 0 4) (h.inventory.low_ne 0 4 (by decide)) _
    (h.premium i C (by simp) q (h.inventory.low 4)) hCx (hweak i) g hg

/-- Any strict mixed C quote has no old S path.  This includes S itself. -/
theorem DoubleSingleConfig.no_S_reaches_mixed
    (h : DoubleSingleConfig w priority C D F G x y t p q X)
    (hweak : ∀ i, w i C + w i q ≤ value w i (X i))
    (i : Agent) (hquote : value w i (X i) < w i C + w i x + w i q) :
    ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 0 i := by
  intro hr
  have hset : insert C (insert q ({x} : Finset Good)) = ({C,x,q} : Finset Good) := by
    ext g
    simp [or_comm,or_left_comm,or_assoc]
  exact h.bounded.no_reachable_reset 0 i C q {x,y} {x}
    (by simp [h.shape])
    (by
      have hCx : C≠x := h.inventory.base_ne_low 0 0
      have hCy : C≠y := h.inventory.base_ne_low 0 1
      simp [hCx,hCy])
    (h.inventory.base_ne_low 0 4).symm (by simp) h.free (h.inventory.low 4)
    (by simp) (by
      have hxy : x≠y := h.inventory.low_ne 0 1 (by decide)
      simp [hxy])
    (by simpa [hset,h.value_mixed i] using hquote)
    (by simpa [hset] using h.mixed_heads hweak) hr

theorem DoubleSingleConfig.T_reaches_mixed
    (h : DoubleSingleConfig w priority C D F G x y t p q X)
    (hweak : ∀ i, w i C + w i q ≤ value w i (X i))
    (i : Agent) (hquote : value w i (X i) < w i C + w i x + w i q) :
    Relation.ReflTransGen (StrictWholeEnvy w X) 1 i := by
  obtain ⟨s,hs,hr⟩ := h.bounded.some_source_reaches i
  rcases h.onlySources s hs with rfl | rfl
  · exact False.elim (h.no_S_reaches_mixed hweak i hquote hr)
  · exact hr

theorem DoubleSingleConfig.no_T_reaches_D_quote
    (h : DoubleSingleConfig w priority C D F G x y t p q X)
    (i : Agent) (hquote : value w i (X i) < w i D + w i q) :
    ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 1 i := by
  apply h.bounded.no_reachable_single_quote h.premium 1 i D t q (by simp)
    (h.inventory.low 2) (by simp [h.shape]) h.free
  have hDq : D≠q := h.inventory.base_ne_low 1 4
  rwa [value_physical_pair w i hDq]

theorem DoubleSingleConfig.S_reaches_D_quote
    (h : DoubleSingleConfig w priority C D F G x y t p q X)
    (i : Agent) (hquote : value w i (X i) < w i D + w i q) :
    Relation.ReflTransGen (StrictWholeEnvy w X) 0 i := by
  obtain ⟨s,hs,hr⟩ := h.bounded.some_source_reaches i
  rcases h.onlySources s hs with rfl | rfl
  · exact hr
  · exact False.elim (h.no_T_reaches_D_quote i hquote hr)

theorem DoubleSingleConfig.source_y_ge_free
    (h : DoubleSingleConfig w priority C D F G x y t p q X)
    (hweak : ∀ i, w i C + w i q ≤ value w i (X i)) : w 0 q ≤ w 0 y := by
  by_contra! hbad
  have hquote : value w 0 (X 0) < w 0 C + w 0 x + w 0 q := by
    have hCx : C ≠ x := h.inventory.base_ne_low 0 0
    have hCy : C ≠ y := h.inventory.base_ne_low 0 1
    have hxy : x ≠ y := h.inventory.low_ne 0 1 (by decide)
    have he : value w 0 (X 0) = w 0 C + w 0 x + w 0 y := by
      simp [h.shape,value,hCx,hCy,hxy,add_assoc]
    rw [he]
    linarith only [hbad]
  exact h.no_S_reaches_mixed hweak 0 hquote Relation.ReflTransGen.refl

/-- Physical pooled C+x+q / D+y turnover, with the actual old strict
path gains supplied separately.  Its EFX proof is internal. -/
theorem DoubleSingleConfig.no_cross_mixed_dy
    (h : DoubleSingleConfig w priority C D F G x y t p q X)
    (hweak : ∀ a, w a C + w a q ≤ value w a (X a))
    (i j : Agent) (hij : i ≠ j) (e : Equiv.Perm Agent)
    (hei : e i = 0) (hej : e j = 1)
    (hQgain : value w i (X i) < w i C + w i x + w i q)
    (hRgain : value w j (X j) < w j D + w j y)
    (hother : ∀ k, k ≠ i → k ≠ j → value w k (X k) ≤ value w k (X (e k))) : False := by
  classical
  let Q : Finset Good := {C,x,q}
  let R : Finset Good := {D,y}
  have hCD : C ≠ D := fun he => (by decide : (0 : Agent) ≠ 1)
    (h.inventory.coreInjective he)
  have hCx : C ≠ x := h.inventory.base_ne_low 0 0
  have hCy : C ≠ y := h.inventory.base_ne_low 0 1
  have hCq : C ≠ q := h.inventory.base_ne_low 0 4
  have hDx : D ≠ x := h.inventory.base_ne_low 1 0
  have hDy : D ≠ y := h.inventory.base_ne_low 1 1
  have hDq : D ≠ q := h.inventory.base_ne_low 1 4
  have hxy : x ≠ y := h.inventory.low_ne 0 1 (by decide)
  have hxq : x ≠ q := h.inventory.low_ne 0 4 (by decide)
  have hyq : y ≠ q := h.inventory.low_ne 1 4 (by decide)
  have hstock : Q ∪ R ⊆ insert q (X 0 ∪ X 1) := by
    intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · simp only [Q,Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl <;> simp [h.shape]
    · simp only [R,Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl | rfl <;> simp [h.shape]
  have hQR : Disjoint Q R := by
    apply Finset.disjoint_left.mpr
    intro g hg hu
    simp only [Q,R,Finset.mem_insert,Finset.mem_singleton] at hg hu
    rcases hg with rfl|rfl|rfl
    · exact hu.elim hCD hCy
    · exact hu.elim hDx.symm hxy
    · exact hu.elim hDq.symm hyq.symm
  have hQc : ∃! c, c ∈ ({C,D,F,G} : Finset Good) ∧ c ∈ Q := by
    refine ⟨C,⟨by simp,by simp [Q]⟩,?_⟩
    intro c hc
    have hm : c = C ∨ c = x ∨ c = q := by simpa [Q] using hc.2
    rcases hm with he | he | he
    · exact he
    · exact False.elim (h.inventory.low 0 (he ▸ hc.1))
    · exact False.elim (h.inventory.low 4 (he ▸ hc.1))
  have hRc : ∃! c, c ∈ ({C,D,F,G} : Finset Good) ∧ c ∈ R := by
    refine ⟨D,⟨by simp,by simp [R]⟩,?_⟩
    intro c hc
    have hm : c = D ∨ c = y := by simpa [R] using hc.2
    rcases hm with he | he
    · exact he
    · exact False.elim (h.inventory.low 1 (he ▸ hc.1))
  have hkeep : ∀ c ∈ ({C,D,F,G} : Finset Good), c ∈ X 0 ∪ X 1 → c ∈ Q ∪ R := by
    intro c hc hm
    rcases Finset.mem_union.mp hm with hm | hm
    · have he : c = C := (h.maximum.state.cores 0).unique
        ⟨hc,hm⟩ ⟨by simp,by simp [h.shape]⟩
      simp [Q,R,he]
    · have he : c = D := (h.maximum.state.cores 1).unique
        ⟨hc,hm⟩ ⟨by simp,by simp [h.shape]⟩
      simp [Q,R,he]
  have hQsize : Q.card ≤ (X 0).card := by simp [Q,h.shape,hCx,hCq,hxq,hCy,hxy]
  have hRsize : R.card ≤ (X 1).card := by
    have hDt : D≠t := h.inventory.base_ne_low 1 2
    simp [R,h.shape,hDy,hDt]
  let Y := pooledTurnover X e i j Q R
  have hs : PartialCoreState {C,D,F,G} Y := pooled_turnover_state h.maximum.state
    0 1 i j hij e hei hej Q R q h.free hstock hQR hQc hRc hkeep
  have hgains (a : Agent) : value w a (X a) ≤ value w a (Y a) := by
    by_cases ha : a = i
    · subst a
      simpa [Y,pooledTurnover,Q,h.value_mixed i] using hQgain.le
    by_cases ha' : a = j
    · subst a
      simpa [Y,pooledTurnover,hij.symm,R,value,hDy] using hRgain.le
    · simpa [Y,pooledTurnover,ha,ha'] using hother a ha ha'
  have hRheads : OldPaidHeads w X R := scalar_pair_quote_heads w X h.maximum.efx
    1 D t y (h.inventory.base_ne_low 1 2) hDy (by simp [h.shape])
    (fun a => h.premium a D (by simp) y (h.inventory.low 1))
  have hE := pooled_turnover_literalEFX w X h.maximum.efx e i j Q R
    (h.mixed_heads hweak) hRheads hgains
  have hl : physicalLoad Y ≤ 8 :=
    (pooled_turnover_load X 0 1 i j hij e hei hej Q R hQsize hRsize).trans h.bounded.eligible.2.2.1
  exact h.bounded.no_strict_receipt hs hE hl hgains
    ⟨i,by simpa [Y,pooledTurnover,Q,h.value_mixed i] using hQgain⟩

/-- A mixed weak-C witness anywhere forces the hard D quote to be paid
at S.  The proof follows that witness's actual T path. -/
theorem DoubleSingleConfig.root_D_paid
    (h : DoubleSingleConfig w priority C D F G x y t p q X)
    (hweak : ∀ i, w i C + w i q ≤ value w i (X i))
    (b : Agent) (hquote : value w b (X b) < w b C + w b x + w b q) :
    w 0 D + w 0 q ≤ value w 0 (X 0) := by
  classical
  by_contra! hbad
  have hDy : value w 0 (X 0) < w 0 D + w 0 y := by
    linarith [h.source_y_ge_free hweak]
  have hreach := h.T_reaches_mixed hweak b hquote
  obtain ⟨M,hnd,hchain,hlast⟩ := scalar_simple_path_of_reach hreach
  have hzero : (0 : Agent) ∉ 1 :: M := by
    intro hz
    have hr := (scalar_path_reaches_member (StrictWholeEnvy w X) 1 M hchain 0 hz).1
    exact (by decide : (1 : Agent) ≠ 0) (source_reachable_only_itself w X 1 0 h.sourceS hr)
  have hb0 : b ≠ 0 := by
    intro he
    have hb : b ∈ 1 :: M := hlast ▸ scalar_path_last_mem 1 M
    exact hzero (he ▸ hb)
  have hd : ∀ a, a ∈ (0 :: ([] : List Agent)) → a ∉ 1 :: M := by
    intro a ha
    have he : a = 0 := by simpa using ha
    simpa [he] using hzero
  obtain ⟨e,he0,heb,hother⟩ := crossed_scalar_path_permutation w X 0 1 [] M
    (by simp) hnd (by simp) hchain hd
  have he0' : e 0 = 1 := by simpa using he0
  have heb' : e b = 0 := by rw [← hlast]; exact heb
  apply h.no_cross_mixed_dy hweak b 0 hb0 e heb' he0' hquote hDy
  intro a hab ha0
  exact hother a (by simpa using ha0) (by rw [hlast]; exact hab)

end Pro22TwoClans
