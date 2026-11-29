import Pro22TwoClans.HardRootChainPriority

/-!
# Genuine physical peaks forced by the hard root residue

The bare row's free low strictly dominates every other physical pair.
The preselected peak-first order then makes the source root peak at p;
all alternative physical labels are explicitly excluded.  The resulting
p>q root price forces the actual T pad improvement used in the final cut.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

variable {w : Valuation} {priority : Equiv.Perm Agent}
  {C D F G x y t p q : Good} {X : Agent → Finset Good}

theorem HardRootChainConfig.bare_peak
    (h : HardRootChainConfig w priority C D F G x y t p q X) :
    PhysicalLowPeak w {x,y,t,p,q} 3 := by
  classical
  have hxy : x ≠ y := h.old.inventory.low_ne 0 1 (by decide)
  have hxt : x ≠ t := h.old.inventory.low_ne 0 2 (by decide)
  have hyt : y ≠ t := h.old.inventory.low_ne 1 2 (by decide)
  have hxyPrice : w 3 p + w 3 x + w 3 y < w 3 q := by
    have hh := h.source_pair_lt_F {x,y} (by simp) (by simp [hxy])
    have hh' : w 3 C + w 3 x + w 3 y < w 3 F := by
      simpa [value,(show C≠x from h.old.inventory.base_ne_low 0 0),(show C≠y from h.old.inventory.base_ne_low 0 1),hxy,add_assoc] using hh
    linarith [h.bare_buys_old_marked,h.hardC]
  have hxtPrice : w 3 p + w 3 x + w 3 t < w 3 q := by
    have hh := h.source_pair_lt_F {x,t} (by simp) (by simp [hxt])
    have hh' : w 3 C + w 3 x + w 3 t < w 3 F := by
      simpa [value,(show C≠x from h.old.inventory.base_ne_low 0 0),(show C≠t from h.old.inventory.base_ne_low 0 2),hxt,add_assoc] using hh
    linarith [h.bare_buys_old_marked,h.hardC]
  have hytPrice : w 3 p + w 3 y + w 3 t < w 3 q := by
    have hh := h.source_pair_lt_F {y,t} (by simp) (by simp [hyt])
    have hh' : w 3 C + w 3 y + w 3 t < w 3 F := by
      simpa [value,(show C≠y from h.old.inventory.base_ne_low 0 1),(show C≠t from h.old.inventory.base_ne_low 0 2),hyt,add_assoc] using hh
    linarith [h.bare_buys_old_marked,h.hardC]
  refine ⟨q,by simp,?_⟩
  intro U hU hc
  obtain ⟨r,s,hrs,he⟩ := Finset.card_eq_two.mp hc
  subst U
  have mem_four (g : Good) (hg : g ∈ ({r,s} : Finset Good)) : g = x ∨ g = y ∨ g = t ∨ g = p := by
    have hm := hU hg
    have hneq := (Finset.mem_erase.mp hm).1
    have hl := (Finset.mem_erase.mp hm).2
    simp only [Finset.mem_insert,Finset.mem_singleton] at hl
    rcases hl with he | he | he | he | he
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (Or.inl he))
    · exact Or.inr (Or.inr (Or.inr he))
    · exact False.elim (hneq he)
  have hr := mem_four r (by simp)
  have hs := mem_four s (by simp)
  rw [value_physical_pair w 3 hrs]
  rcases hr with hr|hr|hr|hr <;> rcases hs with hs|hs|hs|hs
  all_goals (subst r; subst s)
  all_goals try exact False.elim (hrs rfl)
  all_goals linarith [h.old.nonnegative 3 x,h.old.nonnegative 3 y,
    h.old.nonnegative 3 t,h.old.nonnegative 3 p]

theorem HardRootChainConfig.root_p_gt_free
    (h : HardRootChainConfig w priority C D F G x y t p q X) : w 0 q < w 0 p := by
  have hp := h.peakFirst.earlier_peak 0 3 h.root_precedes_bare h.bare_peak
  obtain ⟨m,hm,hpeak⟩ := hp
  have hxy : x ≠ y := h.old.inventory.low_ne 0 1 (by decide)
  have hxq : x ≠ q := h.old.inventory.low_ne 0 4 (by decide)
  have hyq : y ≠ q := h.old.inventory.low_ne 1 4 (by decide)
  have hxt : x ≠ t := h.old.inventory.low_ne 0 2 (by decide)
  have htq : t ≠ q := h.old.inventory.low_ne 2 4 (by decide)
  have hxp : x ≠ p := h.old.inventory.low_ne 0 3 (by decide)
  have hpq : p ≠ q := h.old.inventory.low_ne 3 4 (by decide)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hm
  rcases hm with hm|hm|hm|hm|hm
  all_goals subst m
  · have hh := hpeak {q,y} (by
      intro g hg
      simp only [Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl | rfl <;> simp [hxq.symm,hxy.symm]) (by simp [hyq.symm])
    rw [value_physical_pair w 0 hyq.symm] at hh
    have hx : w 0 x < w 0 q := h.root_native_lt_free 0 (Or.inl rfl)
    exact False.elim (by linarith [h.old.nonnegative 0 y])
  · have hh := hpeak {q,x} (by
      intro g hg
      simp only [Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl | rfl <;> simp [hyq.symm,hxy]) (by simp [hxq.symm])
    rw [value_physical_pair w 0 hxq.symm] at hh
    have hy : w 0 y < w 0 q := h.root_native_lt_free 1 (Or.inr rfl)
    exact False.elim (by linarith [h.old.nonnegative 0 x])
  · have hh := hpeak {q,x} (by
      intro g hg
      simp only [Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl | rfl <;> simp [htq.symm,hxt]) (by simp [hxq.symm])
    rw [value_physical_pair w 0 hxq.symm] at hh
    exact False.elim (by linarith [h.root_t_lt_free,h.old.nonnegative 0 x])
  · have hh := hpeak {q,x} (by
      intro g hg
      simp only [Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl | rfl <;> simp [hpq.symm,hxp]) (by simp [hxq.symm])
    rw [value_physical_pair w 0 hxq.symm] at hh
    linarith [h.old.nonnegative 0 x]
  · have hh := hpeak {x,y} (by
      intro g hg
      simp only [Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl | rfl <;> simp [hxq,hyq]) (by simp [hxy])
    rw [value_physical_pair w 0 hxy] at hh
    exact False.elim ((not_lt_of_ge h.root_free_le_old_pair) hh)

/-- If T's F price reached D, move old p to the hard root and keep t
at T; the resulting three-low physical state strictly improves. -/
theorem HardRootChainConfig.T_F_lt_D
    (h : HardRootChainConfig w priority C D F G x y t p q X) : w 1 F < w 1 D := by
  classical
  by_contra! hbad
  let Y : Agent → Finset Good := ![{D,p},{F,t},{G},{C,q}]
  let e : Agent → Agent := ![1,2,3,0]
  let K : Agent → Finset (Fin 5) := ![{3},{2},∅,{4}]
  have hb : Function.Bijective e := by decide
  have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by decide
  have he : Y = scalarLayoutBy (![C,D,F,G] : Agent → Good)
      (![x,y,t,p,q] : Fin 5 → Good) e K := by
    funext i
    fin_cases i <;> simp [Y,scalarLayoutBy,e,K,Equiv.swap_apply_def]
  have hs : PartialCoreState {C,D,F,G} Y := by rw [he]; exact h.old.inventory.layoutBy e hb K hd
  have hl : physicalLoad Y ≤ 8 := by rw [he,h.old.inventory.layoutBy_load e hb K]; decide
  have hDp : D≠p := h.old.inventory.base_ne_low 1 3
  have hFt : F≠t := h.old.inventory.base_ne_low 2 2
  have hCq : C≠q := h.old.inventory.base_ne_low 0 4
  have hgains (i : Agent) : value w i (X i) ≤ value w i (Y i) := by
    fin_cases i
    · have hh : value w 0 (X 0) < w 0 D + w 0 p := by linarith [h.hardD,h.root_p_gt_free]
      simpa [Y,value,hDp] using hh.le
    · have hold : value w 1 (X 1) = w 1 D + w 1 t := by
        simp [h.old.shape,value,(show D≠t from h.old.inventory.base_ne_low 1 2)]
      have news : value w 1 (Y 1)=w 1 F+w 1 t := by simp [Y,value,hFt]
      change value w 1 (X 1)≤value w 1 (Y 1)
      rw [hold,news]
      linarith only [hbad]
    · simpa [Y,h.old.shape] using h.arrowIJ.le
    · simpa [Y,value,hCq] using h.hardC.le
  have hheads (j : Agent) : OldPaidHeads w X (Y j) := by
    fin_cases j
    · exact h.old.raw_pair_heads D (Or.inr (Or.inl rfl)) 3
    · exact h.old.raw_pair_heads F (Or.inr (Or.inr rfl)) 2
    · intro i g hg
      have hh := h.old.maximum.efx i 3 g (by simpa [Y,h.old.shape] using hg)
      simpa [Y,h.old.shape] using hh
    · exact h.old.raw_pair_heads C (Or.inl rfl) 4
  exact h.old.bounded.no_strict_receipt hs (literalEFX_of_old_paid_packets w X Y hheads hgains)
    hl hgains ⟨3,by simpa [Y,value,hCq] using h.hardC⟩

theorem HardRootChainConfig.T_t_lt_p
    (h : HardRootChainConfig w priority C D F G x y t p q X) : w 1 t < w 1 p := by
  have hh : w 1 D + w 1 t < w 1 F + w 1 p := by
    simpa [StrictWholeEnvy,h.old.shape,value,(show D≠t from h.old.inventory.base_ne_low 1 2),
      (show F≠p from h.old.inventory.base_ne_low 2 3)] using h.arrowTI
  linarith [h.T_F_lt_D]

theorem HardRootChainConfig.source_pair_whole_paid
    (h : HardRootChainConfig w priority C D F G x y t p q X)
    (U : Finset Good) (hU : U ⊆ ({x,y,t} : Finset Good)) (hc : U.card = 2)
    (i : Agent) (hi : i ≠ 0) : value w i (insert C U) ≤ value w i (X i) := by
  by_contra! hbad
  exact h.old.no_root_pool_quote h.hardD U hU hc.le (h.source_pair_heads U hU hc)
    i (h.T_reaches i hi) hbad

end Pro22TwoClans
