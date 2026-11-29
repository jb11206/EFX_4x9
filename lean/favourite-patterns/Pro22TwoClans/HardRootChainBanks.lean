import Pro22TwoClans.HardRootPool

/-!
# Exact old price banks on the hard root chain

The native x/y replacements and the C+t bank are forced by actual
physical strict improvements.  The old marked F+p price at the bare
row follows from acyclicity of the actual I-to-J arrow.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

variable {w : Valuation} {priority : Equiv.Perm Agent}
  {C D F G x y t p q : Good} {X : Agent → Finset Good}

theorem HardRootChainConfig.T_reaches
    (h : HardRootChainConfig w priority C D F G x y t p q X)
    (i : Agent) (hi : i ≠ 0) : Relation.ReflTransGen (StrictWholeEnvy w X) 1 i := by
  fin_cases i
  · exact False.elim (hi rfl)
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single h.arrowTI
  · exact (Relation.ReflTransGen.single h.arrowTI).trans (Relation.ReflTransGen.single h.arrowIJ)

theorem HardRootChainConfig.root_C_paid
    (h : HardRootChainConfig w priority C D F G x y t p q X) :
    w 0 C + w 0 q ≤ value w 0 (X 0) := h.old.C_paid_on_S_cone 0 Relation.ReflTransGen.refl

theorem HardRootChainConfig.bare_D_paid
    (h : HardRootChainConfig w priority C D F G x y t p q X) :
    w 3 D + w 3 q ≤ value w 3 (X 3) := h.old.D_paid_on_T_cone 3 (h.T_reaches 3 (by decide))

theorem HardRootChainConfig.root_D_gt_C
    (h : HardRootChainConfig w priority C D F G x y t p q X) : w 0 C < w 0 D := by
  linarith [h.hardD,h.root_C_paid]

theorem HardRootChainConfig.bare_C_gt_D
    (h : HardRootChainConfig w priority C D F G x y t p q X) : w 3 D < w 3 C := by
  linarith [h.hardC,h.bare_D_paid]

theorem HardRootChainConfig.root_t_lt_free
    (h : HardRootChainConfig w priority C D F G x y t p q X) : w 0 t < w 0 q := by
  linarith [h.hardD,h.old.sourceD 0]

theorem HardRootChainConfig.root_free_le_old_pair
    (h : HardRootChainConfig w priority C D F G x y t p q X) : w 0 q ≤ w 0 x + w 0 y := by
  have hh := h.root_C_paid
  have he : value w 0 (X 0) = w 0 C + w 0 x + w 0 y := by
    simp [h.old.shape,value,(show C≠x from h.old.inventory.base_ne_low 0 0),(show C≠y from h.old.inventory.base_ne_low 0 1),
      (show x≠y from h.old.inventory.low_ne 0 1 (by decide)),add_assoc]
  rw [he] at hh
  linarith

/-- A root old pad at least q would fund the physical D+pad / C+q
exchange, with F+p and G following the actual T-to-I-to-J chain. -/
theorem HardRootChainConfig.root_native_lt_free
    (h : HardRootChainConfig w priority C D F G x y t p q X)
    (k : Fin 5) (hk : k = 0 ∨ k = 1) :
    w 0 ((![x,y,t,p,q] : Fin 5 → Good) k) < w 0 q := by
  classical
  by_contra! hbad
  let u := (![x,y,t,p,q] : Fin 5 → Good) k
  let Y : Agent → Finset Good := ![{D,u},{F,p},{G},{C,q}]
  let e : Agent → Agent := ![1,2,3,0]
  let K : Agent → Finset (Fin 5) := ![{k},{3},∅,{4}]
  have hb : Function.Bijective e := by decide
  have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by
    rcases hk with rfl | rfl <;> decide
  have he : Y = scalarLayoutBy (![C,D,F,G] : Agent → Good)
      (![x,y,t,p,q] : Fin 5 → Good) e K := by
    funext i
    fin_cases i <;> simp [Y,u,scalarLayoutBy,e,K,Equiv.swap_apply_def]
  have hs : PartialCoreState {C,D,F,G} Y := by rw [he]; exact h.old.inventory.layoutBy e hb K hd
  have hl : physicalLoad Y ≤ 8 := by
    rw [he,h.old.inventory.layoutBy_load e hb K]
    rcases hk with rfl | rfl <;> decide
  have hDu : D ≠ u := h.old.inventory.base_ne_low 1 k
  have hCq : C ≠ q := h.old.inventory.base_ne_low 0 4
  have hgains (i : Agent) : value w i (X i) ≤ value w i (Y i) := by
    fin_cases i
    · have hh : value w 0 (X 0) < w 0 D + w 0 u := by linarith [h.hardD]
      simpa [Y,value,hDu] using hh.le
    · simpa [Y,h.old.shape] using h.arrowTI.le
    · simpa [Y,h.old.shape] using h.arrowIJ.le
    · simpa [Y,value,hCq] using h.hardC.le
  have hheads (j : Agent) : OldPaidHeads w X (Y j) := by
    fin_cases j
    · exact h.old.raw_pair_heads D (Or.inr (Or.inl rfl)) k
    · intro i g hg
      have hh := h.old.maximum.efx i 2 g (by simpa [Y,h.old.shape] using hg)
      simpa [Y,h.old.shape] using hh
    · intro i g hg
      have hh := h.old.maximum.efx i 3 g (by simpa [Y,h.old.shape] using hg)
      simpa [Y,h.old.shape] using hh
    · exact h.old.raw_pair_heads C (Or.inl rfl) 4
  have hE := literalEFX_of_old_paid_packets w X Y hheads hgains
  exact h.old.bounded.no_strict_receipt hs hE hl hgains
    ⟨3,by simpa [Y,value,hCq] using h.hardC⟩

theorem HardRootChainConfig.Ct_paid
    (h : HardRootChainConfig w priority C D F G x y t p q X) (i : Agent) :
    w i C + w i t ≤ value w i (X i) := by
  by_cases hi : i = 0
  · subst i
    linarith [h.root_C_paid,h.root_t_lt_free]
  · by_contra! hbad
    apply h.old.no_root_pool_quote h.hardD {t} (by simp) (by simp)
      (h.old.raw_pair_heads C (Or.inl rfl) 2) i (h.T_reaches i hi)
    simpa [value,(show C≠t from h.old.inventory.base_ne_low 0 2)] using hbad

theorem HardRootChainConfig.C_source_low_paid
    (h : HardRootChainConfig w priority C D F G x y t p q X)
    (i : Agent) (g : Good) (hg : g ∈ ({x,y,t} : Finset Good)) :
    w i C + w i g ≤ value w i (X i) := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl
  · linarith [h.old.sourceC i,h.old.nonnegative i y]
  · linarith [h.old.sourceC i,h.old.nonnegative i x]
  · exact h.Ct_paid i

/-- Every two-pad C packet from the three actual old source lows has
all its literal heads bought by the old receipts. -/
theorem HardRootChainConfig.source_pair_heads
    (h : HardRootChainConfig w priority C D F G x y t p q X)
    (U : Finset Good) (hU : U ⊆ ({x,y,t} : Finset Good)) (hc : U.card = 2) :
    OldPaidHeads w X (insert C U) := by
  obtain ⟨r,s,hrs,he⟩ := Finset.card_eq_two.mp hc
  subst U
  have hr : r ∈ ({x,y,t} : Finset Good) := hU (by simp)
  have hs : s ∈ ({x,y,t} : Finset Good) := hU (by simp)
  have hCr : C ≠ r := fun he => h.old.source_pool_low r hr (by simp [← he])
  have hCs : C ≠ s := fun he => h.old.source_pool_low s hs (by simp [← he])
  intro i g hg
  exact opposite_triple_heads w i C r s hCr hCs hrs _
    (h.old.premium i C (by simp) s (h.old.source_pool_low s hs))
    (h.C_source_low_paid i r hr) (h.C_source_low_paid i s hs) g hg

theorem HardRootChainConfig.bare_buys_old_marked
    (h : HardRootChainConfig w priority C D F G x y t p q X) :
    w 3 F + w 3 p ≤ value w 3 (X 3) := by
  have hno : ¬ StrictWholeEnvy w X 3 2 := by
    intro he
    exact h.old.bounded.envy_acyclic 2 ((Relation.TransGen.single h.arrowIJ).tail he)
  have hh : value w 3 (X 2) ≤ value w 3 (X 3) := le_of_not_gt hno
  simpa [h.old.shape,value,(show F≠p from h.old.inventory.base_ne_low 2 3)] using hh

end Pro22TwoClans
