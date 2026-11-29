import Pro22TwoClans.ScalarThinTurnover

/-!
# Hard D at the source root and hard C at the marked outsider

The actual T-to-I path may be direct or pass through the bare outsider.
Both fixed-priority orders close by thin source turnovers; the remaining
F-dominant price order closes without moving the T path.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

variable {w : Valuation} {priority : Equiv.Perm Agent}
  {C D F G x y t p q : Good} {X : Agent → Finset Good}

theorem DoubleSingleConfig.cross_T_path_at_root
    (h : DoubleSingleConfig w priority C D F G x y t p q X)
    (i : Agent) (hr : Relation.ReflTransGen (StrictWholeEnvy w X) 1 i) :
    ∃ e : Equiv.Perm Agent, e i = 0 ∧ e 0 = 1 ∧
      ∀ k, k ≠ i → k ≠ 0 → value w k (X k) ≤ value w k (X (e k)) := by
  obtain ⟨M,hnd,hchain,hlast⟩ := scalar_simple_path_of_reach hr
  have hzero : (0 : Agent) ∉ 1 :: M := by
    intro hz
    have hh := (scalar_path_reaches_member (StrictWholeEnvy w X) 1 M hchain 0 hz).1
    exact (by decide : (1 : Agent) ≠ 0) (source_reachable_only_itself w X 1 0 h.sourceS hh)
  have hd : ∀ a, a ∈ (0 :: ([] : List Agent)) → a ∉ 1 :: M := by
    intro a ha
    have he : a = 0 := by simpa using ha
    simpa [he] using hzero
  obtain ⟨e,he0,hei,hother⟩ := crossed_scalar_path_permutation w X 0 1 [] M
    (by simp) hnd (by simp) hchain hd
  refine ⟨e,by rw [← hlast]; exact hei,by simpa using he0,?_⟩
  intro k hki hk0
  exact hother k (by simpa using hk0) (by rw [hlast]; exact hki)

/-- The full marked hard-root component uses only the actual two raw
strict quotes; all path, pad, and price-order facts are derived. -/
theorem no_hard_D_root_C_marked
    (h : DoubleSingleConfig w priority C D F G x y t p q X)
    (hD : value w 0 (X 0) < w 0 D + w 0 q)
    (hC : value w 2 (X 2) < w 2 C + w 2 q) : False := by
  classical
  have hT := h.T_reaches_C_quote 2 hC
  obtain ⟨e,he2,he0,hother⟩ := h.cross_T_path_at_root 2 hT
  have hCD0 : w 0 C < w 0 D := by
    linarith [h.C_paid_on_S_cone 0 Relation.ReflTransGen.refl]
  have hDC2 : w 2 D < w 2 C := by linarith [h.D_paid_on_T_cone 2 hT]
  have hp := h.bounded.single_pad_ge_free h.premium 2 F p q
    (by simp) (h.inventory.low 3) (by simp [h.shape]) h.free
  have hold2 : value w 2 (X 2) = w 2 F + w 2 p := by
    simp [h.shape,value,(show F≠p from h.inventory.base_ne_low 2 3)]
  have hFC2 : w 2 F < w 2 C := by linarith
  have hCq : C ≠ q := h.inventory.base_ne_low 0 4
  have hDq : D ≠ q := h.inventory.base_ne_low 1 4
  by_cases horder : priority.symm (0 : Agent) < priority.symm (2 : Agent)
  · let Y := pooledTurnover X e 2 0 (optionalScalarPad false C q) (optionalScalarPad true D q)
    have stock := h.thin_turnover_state false 2 0 (by decide) e he2 he0
    have hgains (i : Agent) (hi : i ≠ 2) : value w i (X i) ≤ value w i (Y i) := by
      by_cases hi0 : i = 0
      · subst i
        simpa [Y,pooledTurnover,optionalScalarPad,value,hDq] using hD.le
      · simpa [Y,pooledTurnover,hi,hi0] using hother i hi hi0
    have hprice : value w 2 (Y 2) = w 2 C := by simp [Y,pooledTurnover,optionalScalarPad,value]
    have hE := h.thin_turnover_literalEFX false 2 0 (by decide) e he2 he0 2 hgains
      (by change w 2 C ≤ value w 2 (Y 2); rw [hprice])
      (by change w 2 D ≤ value w 2 (Y 2); rw [hprice]; exact hDC2.le)
      (by change w 2 F ≤ value w 2 (Y 2); rw [hprice]; exact hFC2.le)
    apply h.maximum.no_gain_before_later_loss h.nonnegative h.premium
      Y stock.1 hE stock.2 0 2 horder hgains
    simpa [Y,pooledTurnover,optionalScalarPad,value,hDq] using hD
  have horder' : priority.symm (2 : Agent) < priority.symm (0 : Agent) := by
    have hne : priority.symm (2 : Agent) ≠ priority.symm (0 : Agent) := by
      intro he
      have hh := priority.symm.injective he
      norm_num at hh
    rcases lt_or_gt_of_ne hne with he | he
    · exact he
    · exact False.elim (horder he)
  by_cases hFD : w 0 F ≤ w 0 D
  · let Y := pooledTurnover X e 2 0 (optionalScalarPad true C q) (optionalScalarPad false D q)
    have stock := h.thin_turnover_state true 2 0 (by decide) e he2 he0
    have hgains (i : Agent) (hi : i ≠ 0) : value w i (X i) ≤ value w i (Y i) := by
      by_cases hi2 : i = 2
      · subst i
        simpa [Y,pooledTurnover,optionalScalarPad,value,hCq] using hC.le
      · simpa [Y,pooledTurnover,hi2,hi] using hother i hi2 hi
    have hprice : value w 0 (Y 0) = w 0 D := by simp [Y,pooledTurnover,optionalScalarPad,value]
    have hE := h.thin_turnover_literalEFX true 2 0 (by decide) e he2 he0 0 hgains
      (by change w 0 C ≤ value w 0 (Y 0); rw [hprice]; exact hCD0.le)
      (by change w 0 D ≤ value w 0 (Y 0); rw [hprice])
      (by change w 0 F ≤ value w 0 (Y 0); rw [hprice]; exact hFD)
    apply h.maximum.no_gain_before_later_loss h.nonnegative h.premium
      Y stock.1 hE stock.2 2 0 horder' hgains
    simpa [Y,pooledTurnover,optionalScalarPad,value,hCq] using hC
  let Y : Agent → Finset Good := ![{F},{D,t},{C,q},{G}]
  let e' : Agent → Agent := ![2,1,0,3]
  let K : Agent → Finset (Fin 5) := ![∅,{2},{4},∅]
  have hb : Function.Bijective e' := by decide
  have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by decide
  have he : Y = scalarLayoutBy (![C,D,F,G] : Agent → Good)
      (![x,y,t,p,q] : Fin 5 → Good) e' K := by
    funext i
    fin_cases i <;> simp [Y,scalarLayoutBy,e',K]
  have hs : PartialCoreState {C,D,F,G} Y := by
    rw [he]
    exact h.inventory.layoutBy e' hb K hd
  have hl : physicalLoad Y ≤ 8 := by rw [he,h.inventory.layoutBy_load e' hb K]; decide
  have hgains (i : Agent) (hi : i ≠ 0) : value w i (X i) ≤ value w i (Y i) := by
    fin_cases i
    · exact False.elim (hi rfl)
    · simp [Y,h.shape]
    · simpa [Y,value,hCq] using hC.le
    · simp [Y,h.shape]
  have hDpay (i : Agent) : w i D ≤ value w i (Y i) := by
    by_cases hi : i = 0
    · subst i
      simpa [Y,value] using (le_of_not_ge hFD : w 0 D ≤ w 0 F)
    · exact (h.rawD i).trans (hgains i hi)
  have hCpay (i : Agent) : w i C ≤ value w i (Y i) := by
    by_cases hi : i = 0
    · subst i
      have hh : w 0 C ≤ w 0 F := hCD0.le.trans (le_of_not_ge hFD)
      simpa [Y,value] using hh
    · exact (h.rawC i).trans (hgains i hi)
  have hblocks (i : Agent) : Y i = ({D,t} : Finset Good) ∨ Y i = {C,q} ∨ Y i = {F} ∨ Y i = {G} := by
    fin_cases i <;> simp [Y]
  have hE := two_packets_two_bare_literalEFX w h.nonnegative {D,t} {C,q} F G Y hblocks
    (fun i => opposite_pair_heads w i D t (h.inventory.base_ne_low 1 2) _
      (h.premium i D (by simp) t (h.inventory.low 2)) (hDpay i))
    (fun i => opposite_pair_heads w i C q hCq _
      (h.premium i C (by simp) q (h.inventory.low 4)) (hCpay i))
  apply h.maximum.no_gain_before_later_loss h.nonnegative h.premium Y hs hE hl
    2 0 horder' hgains
  simpa [Y,value,hCq] using hC

end Pro22TwoClans
