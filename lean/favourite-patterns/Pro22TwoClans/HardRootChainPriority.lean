import Pro22TwoClans.HardRootChainBanks

/-!
# Priority and actual source-pair failures on the hard root chain

Both thin endpoint orders are checked.  The surviving source-first
order forces the bare F price above every actual two-pad C packet from
x,y,t, by a fully physical earlier-root improvement.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

variable {w : Valuation} {priority : Equiv.Perm Agent}
  {C D F G x y t p q : Good} {X : Agent → Finset Good}

theorem HardRootChainConfig.no_thin_trial
    (h : HardRootChainConfig w priority C D F G x y t p q X)
    (padC : Bool)
    (horder : priority.symm (if padC then (3 : Agent) else 0) <
      priority.symm (if padC then (0 : Agent) else 3))
    (hF : w (if padC then 0 else 3) F ≤ w (if padC then 0 else 3) (if padC then D else C)) : False := by
  obtain ⟨e,he3,he0,hother⟩ := h.old.cross_T_path_at_root 3 (h.T_reaches 3 (by decide))
  let Y := pooledTurnover X e 3 0 (optionalScalarPad padC C q) (optionalScalarPad (!padC) D q)
  let winner : Agent := if padC then 3 else 0
  let later : Agent := if padC then 0 else 3
  have stock := h.old.thin_turnover_state padC 3 0 (by decide) e he3 he0
  have hCq : C ≠ q := h.old.inventory.base_ne_low 0 4
  have hDq : D ≠ q := h.old.inventory.base_ne_low 1 4
  have hgains (i : Agent) (hi : i ≠ later) : value w i (X i) ≤ value w i (Y i) := by
    cases padC
    · by_cases hi0 : i = 0
      · subst i
        simpa [Y,pooledTurnover,optionalScalarPad,value,hDq] using h.hardD.le
      · simpa [Y,pooledTurnover,show i ≠ 3 from hi,hi0] using hother i hi hi0
    · by_cases hi3 : i = 3
      · subst i
        simpa [Y,pooledTurnover,optionalScalarPad,value,hCq] using h.hardC.le
      · simpa [Y,pooledTurnover,hi3,show i ≠ 0 from hi] using hother i hi3 hi
  have hprice : value w later (Y later) = w later (if padC then D else C) := by
    cases padC <;> simp [later,Y,pooledTurnover,optionalScalarPad,value]
  have hpayC : w later C ≤ value w later (Y later) := by
    rw [hprice]
    cases padC
    · exact le_rfl
    · exact h.root_D_gt_C.le
  have hpayD : w later D ≤ value w later (Y later) := by
    rw [hprice]
    cases padC
    · exact h.bare_C_gt_D.le
    · exact le_rfl
  have hpayF : w later F ≤ value w later (Y later) := by rw [hprice]; exact hF
  have hE := h.old.thin_turnover_literalEFX padC 3 0 (by decide) e he3 he0 later hgains hpayC hpayD hpayF
  apply h.old.maximum.no_gain_before_later_loss h.old.nonnegative h.old.premium
    Y stock.1 hE stock.2 winner later horder hgains
  cases padC
  · simpa [winner,Y,pooledTurnover,optionalScalarPad,value,hDq] using h.hardD
  · simpa [winner,Y,pooledTurnover,optionalScalarPad,value,hCq] using h.hardC

theorem HardRootChainConfig.root_precedes_bare
    (h : HardRootChainConfig w priority C D F G x y t p q X) :
    priority.symm (0 : Agent) < priority.symm (3 : Agent) := by
  classical
  have hne : priority.symm (0 : Agent) ≠ priority.symm (3 : Agent) := by
    intro he
    have hh := priority.symm.injective he
    norm_num at hh
  rcases lt_or_gt_of_ne hne with horder | horder
  · exact horder
  by_cases hFD : w 0 F ≤ w 0 D
  · exact False.elim (h.no_thin_trial true horder hFD)
  let Y : Agent → Finset Good := ![{F},{D,t},{G},{C,q}]
  let e : Agent → Agent := ![2,1,3,0]
  let K : Agent → Finset (Fin 5) := ![∅,{2},∅,{4}]
  have hb : Function.Bijective e := by decide
  have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by decide
  have he : Y = scalarLayoutBy (![C,D,F,G] : Agent → Good)
      (![x,y,t,p,q] : Fin 5 → Good) e K := by
    funext i
    fin_cases i <;> simp [Y,scalarLayoutBy,e,K,Equiv.swap_apply_def]
  have hs : PartialCoreState {C,D,F,G} Y := by rw [he]; exact h.old.inventory.layoutBy e hb K hd
  have hl : physicalLoad Y ≤ 8 := by rw [he,h.old.inventory.layoutBy_load e hb K]; decide
  have hCq : C ≠ q := h.old.inventory.base_ne_low 0 4
  have hgains (i : Agent) (hi : i ≠ 0) : value w i (X i) ≤ value w i (Y i) := by
    fin_cases i
    · exact False.elim (hi rfl)
    · simp [Y,h.old.shape]
    · simpa [Y,h.old.shape] using h.arrowIJ.le
    · simpa [Y,value,hCq] using h.hardC.le
  have hCpay (i : Agent) : w i C ≤ value w i (Y i) := by
    by_cases hi : i = 0
    · subst i
      have hh : w 0 C ≤ w 0 F := h.root_D_gt_C.le.trans (le_of_not_ge hFD)
      simpa [Y,value] using hh
    · exact (h.old.rawC i).trans (hgains i hi)
  have hDpay (i : Agent) : w i D ≤ value w i (Y i) := by
    by_cases hi : i = 0
    · subst i
      simpa [Y,value] using (le_of_not_ge hFD : w 0 D ≤ w 0 F)
    · exact (h.old.rawD i).trans (hgains i hi)
  have hblocks (i : Agent) : Y i = ({C,q} : Finset Good) ∨ Y i = {D,t} ∨ Y i = {F} ∨ Y i = {G} := by
    fin_cases i <;> simp [Y]
  have hE := two_packets_two_bare_literalEFX w h.old.nonnegative {C,q} {D,t} F G Y hblocks
    (fun i => opposite_pair_heads w i C q hCq _
      (h.old.premium i C (by simp) q (h.old.inventory.low 4)) (hCpay i))
    (fun i => opposite_pair_heads w i D t (h.old.inventory.base_ne_low 1 2) _
      (h.old.premium i D (by simp) t (h.old.inventory.low 2)) (hDpay i))
  exact False.elim (h.old.maximum.no_gain_before_later_loss h.old.nonnegative h.old.premium
    Y hs hE hl 3 0 horder hgains (by simpa [Y,value,hCq] using h.hardC))

theorem HardRootChainConfig.bare_C_lt_F
    (h : HardRootChainConfig w priority C D F G x y t p q X) : w 3 C < w 3 F := by
  apply lt_of_not_ge
  intro hh
  exact h.no_thin_trial false h.root_precedes_bare hh

/-- Every actual pair from x,y,t fails the bare F whole-price test;
otherwise the source root strictly gains before the sole possible loser. -/
theorem HardRootChainConfig.source_pair_lt_F
    (h : HardRootChainConfig w priority C D F G x y t p q X)
    (U : Finset Good) (hU : U ⊆ ({x,y,t} : Finset Good)) (hc : U.card = 2) :
    value w 3 (insert C U) < w 3 F := by
  classical
  by_contra! hbad
  let f : Agent → Agent := ![1,2,3,0]
  let e : Equiv.Perm Agent := Equiv.ofBijective f (by decide)
  let W := insert C U
  let Z : Finset Good := {D,q}
  let Y : Agent → Finset Good := ![Z,{F,p},{G},W]
  have hY : Y = pooledTurnover X e 3 0 W Z := by
    funext i
    fin_cases i <;> simp [Y,pooledTurnover,e,f,h.old.shape,Equiv.swap_apply_def]
  have stock : PartialCoreState {C,D,F,G} Y ∧ physicalLoad Y ≤ 8 := by
    rw [hY]
    exact h.old.root_pool_state U hU hc.le 3 (by decide) e rfl rfl
  have hDq : D ≠ q := h.old.inventory.base_ne_low 1 4
  have hFp : F ≠ p := h.old.inventory.base_ne_low 2 3
  have hgains (i : Agent) (hi : i ≠ 3) : value w i (X i) ≤ value w i (Y i) := by
    fin_cases i
    · simpa [Y,Z,value,hDq] using h.hardD.le
    · simpa [Y,h.old.shape] using h.arrowTI.le
    · simpa [Y,h.old.shape] using h.arrowIJ.le
    · exact False.elim (hi rfl)
  have hWheads (i : Agent) (g : Good) (hg : g ∈ W) :
      value w i (W.erase g) ≤ value w i (Y i) := by
    by_cases hi : i = 3
    · subst i
      exact value_erase_le w h.old.nonnegative 3 W g hg
    · exact (h.source_pair_heads U hU hc i g hg).trans (hgains i hi)
  have hDpay (i : Agent) : w i D ≤ value w i (Y i) := by
    by_cases hi : i = 3
    · subst i
      have hCW : w 3 C ≤ value w 3 W := by
        have hh := value_subset_monotone h.old.nonnegative 3
          (show ({C} : Finset Good) ⊆ W by simp [W])
        simpa [value] using hh
      exact h.bare_C_gt_D.le.trans hCW
    · exact (h.old.rawD i).trans (hgains i hi)
  have hFpay (i : Agent) : w i F ≤ value w i (Y i) := by
    by_cases hi : i = 3
    · subst i
      exact hbad
    · exact (h.old.rawF i).trans (hgains i hi)
  have hblocks (i : Agent) : Y i = W ∨ Y i = Z ∨ Y i = {F,p} ∨ Y i = {G} := by
    fin_cases i <;> simp [Y]
  have hE := opposite_four_packets w h.old.nonnegative W Z F p G hFp
    (fun i => h.old.premium i F (by simp) p (h.old.inventory.low 3)) Y hblocks hWheads
    (fun i => opposite_pair_heads w i D q hDq _
      (h.old.premium i D (by simp) q (h.old.inventory.low 4)) (hDpay i)) hFpay
  exact h.old.maximum.no_gain_before_later_loss h.old.nonnegative h.old.premium
    Y stock.1 hE stock.2 0 3 h.root_precedes_bare hgains
    (by simpa [Y,Z,value,hDq] using h.hardD)

end Pro22TwoClans
