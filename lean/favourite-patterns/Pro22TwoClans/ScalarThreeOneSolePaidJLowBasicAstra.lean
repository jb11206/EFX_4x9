import Pro22TwoClans.ScalarThreeOneSolePaidJMarketTurnoverAstra

/-!
# Compatible low-G J failure: exact split and G-double reduction

Every displayed cut is a complete physical allocation.  The reduction
retains both I/T paired inequalities and only purchases an actual mixed
head after its physical receipt has been proved.  UNCHECKED.
-/

set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

structure SolePaidJLowPrices (w : Valuation) (B : Finset Good)
    (base : Agent → Good) (low : Fin 5 → Good) (lower : Agent → ℝ)
    (X : Agent → Finset Good) : Prop where
  ctx : SolePaidJContext w B base low lower X
  D_one_S : price w base low 0 1 {1} ≤ w 0 (base 3)
  D_two_S : price w base low 0 1 {2} ≤ w 0 (base 3)
  low_G : w 0 (base 3) < price w base low 0 1 {4}

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : SolePaidJLowPrices w B base low lower X)

include h

theorem SolePaidJLowPrices.swap_remainders :
    SolePaidJLowPrices w B base (fun a => low (Equiv.swap 1 2 a)) lower X := by
  exact ⟨h.ctx.swap_remainders,by simpa [price,Equiv.swap_apply_def] using h.D_two_S,
    by simpa [price,Equiv.swap_apply_def] using h.D_one_S,by simpa [price,Equiv.swap_apply_def] using h.low_G⟩

private theorem finish_cores (e : Agent → Agent) (he : Function.Bijective e)
    (Bnk : Agent → Finset (Fin 5))
    (hd : ∀ i j, i ≠ j → Disjoint (Bnk i) (Bnk j))
    (hc : (∑ i : Agent, (Bnk i).card) = 5)
    (pay : ∀ i j a, a ∈ Bnk j → price w base low i j ((Bnk j).erase a) ≤
      price w base low i (e i) (Bnk (e i))) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  apply h.ctx.finish_layout e he (Bnk ∘ e)
  · intro i j hij
    exact hd (e i) (e j) (fun hh => hij (he.1 hh))
  · simp only [Function.comp_apply]
    exact (Equiv.sum_comp (Equiv.ofBijective e he) (fun i => (Bnk i).card)).trans hc
  · intro i j _ a ha
    exact pay i (e j) a ha

abbrev soleLowBank (d g : Fin 5) : Agent → Finset (Fin 5) :=
  ![{3,0},{4,d},∅,{g}]

abbrev SoleLowSplitSafe (w : Valuation) (base : Agent → Good) (low : Fin 5 → Good)
    (i : Agent) (d g : Fin 5) (q : ℝ) : Prop :=
  ∀ c a, a ∈ soleLowBank d g c →
    price w base low i c ((soleLowBank d g c).erase a) ≤ q

private theorem split_safe (i : Agent) (d g : Fin 5)
    (hd4 : (4 : Fin 5) ≠ d) (q : ℝ)
    (cta : price w base low i 0 {3} ≤ q)
    (caa : price w base low i 0 {0} ≤ q)
    (dva : price w base low i 1 {4} ≤ q)
    (dda : price w base low i 1 {d} ≤ q)
    (ga : w i (base 3) ≤ q) : SoleLowSplitSafe w base low i d g q := by
  intro c a ha
  fin_cases c
  · change a ∈ ({3,0} : Finset (Fin 5)) at ha
    rcases (show a = 3 ∨ a = 0 by simpa using ha) with rfl|rfl
    · exact caa
    · exact cta
  · change a ∈ ({4,d} : Finset (Fin 5)) at ha
    change price w base low i 1 (({4,d} : Finset (Fin 5)).erase a) ≤ q
    rcases (show a = 4 ∨ a = d by simpa using ha) with he|he
    · subst a
      rw [Finset.erase_insert (by simpa using hd4)]
      exact dda
    · subst a
      rw [Finset.erase_insert_of_ne hd4,Finset.erase_singleton,Finset.insert_empty]
      exact dva
  · simpa [soleLowBank] using ha
  · have ha' : a = g := by simpa [soleLowBank] using ha
    subst a
    change price w base low i 3 (({g} : Finset (Fin 5)).erase g) ≤ q
    simpa [price] using ga

private theorem right_F (i : Agent) (hi : i = 1 ∨ i = 2) : value w i (X i) ≤ w i (base 2) := by
  rcases hi with rfl|rfl
  · exact h.ctx.sole.nh.disjoint.T_gain.le
  · simp [h.ctx.old.old_price,threeOneTails,price]

private theorem old_J : value w 3 (X 3) = w 3 (base 3) := by simp [h.ctx.old.old_price,threeOneTails,price]

private theorem old_Ca (i : Agent) : price w base low i 0 {0} ≤ value w i (X i) :=
  h.ctx.old.source_subpacket i 0 (Or.inl rfl) {0} (by decide)

private theorem old_Dother (i : Agent) (hi : i ≠ 0)
    (d : Fin 5) (hd : d = 1 ∨ d = 2) : price w base low i 1 {d} ≤ value w i (X i) := by
  by_cases h3 : i = 3
  · subst i; rw [old_J h]; exact h.ctx.D_remainder_J d hd
  · exact h.ctx.D_remainder_right d hd i (by fin_cases i <;> simp_all)

private theorem core_pad (i c : Agent) (a : Fin 5) : w i (base c) ≤ price w base low i c {a} := by
  simp only [price,Finset.sum_singleton]
  linarith [h.ctx.old.nonnegative i (low a)]

private theorem old_Gright (i : Agent) (hi : i = 1 ∨ i = 2) : w i (base 3) ≤ value w i (X i) := by
  have hh := h.ctx.sole.nh.disjoint.old_budget i 3 (by rcases hi with rfl|rfl <;> decide)
  simpa [h.ctx.old.old_price,threeOneTails,price] using hh

private theorem safe_F (i : Agent) (hi : i = 1 ∨ i = 2)
    (d g : Fin 5) (hd : d = 1 ∨ d = 2) :
    SoleLowSplitSafe w base low i d g (price w base low i 2 ∅) := by
  have gain : value w i (X i) ≤ price w base low i 2 ∅ := by simpa [price] using right_F h i hi
  have hi0 : i ≠ 0 := by rcases hi with rfl|rfl <;> decide
  exact split_safe h i d g (by rcases hd with rfl|rfl <;> decide) _
    ((h.ctx.sole.plain_C i).trans gain) ((old_Ca h i).trans gain)
    ((h.ctx.sole.sole_D i hi0).trans gain) ((old_Dother h i hi0 d hd).trans gain)
    ((old_Gright h i hi).trans gain)

private theorem safe_J (d g : Fin 5) (hd : d = 1 ∨ d = 2) (c : Agent)
    (hc : value w 3 (X 3) ≤ price w base low 3 c (soleLowBank d g c)) :
    SoleLowSplitSafe w base low 3 d g (price w base low 3 c (soleLowBank d g c)) :=
  split_safe h 3 d g (by rcases hd with rfl|rfl <;> decide) _
    ((h.ctx.sole.plain_C 3).trans hc) ((old_Ca h 3).trans hc)
    ((h.ctx.sole.sole_D 3 (by decide)).trans hc) ((old_Dother h 3 (by decide) d hd).trans hc)
    ((old_J h).symm.le.trans hc)

private theorem safe_S_D (d g : Fin 5) (hd : d = 1 ∨ d = 2) :
    SoleLowSplitSafe w base low 0 d g (price w base low 0 1 {4,d}) := by
  have sg := h.ctx.sole.nh.disjoint.S_gain.le
  have hE : price w base low 0 1 {4} ≤ price w base low 0 1 {4,d} := by
    apply h.ctx.old.price_mono
    exact Finset.singleton_subset_iff.mpr (by simp)
  have hg := h.low_G.le.trans hE
  have hdv : price w base low 0 1 {d} ≤ w 0 (base 3) := by
    rcases hd with rfl|rfl
    · exact h.D_one_S
    · exact h.D_two_S
  exact split_safe h 0 d g (by rcases hd with rfl|rfl <;> decide) _
    ((h.ctx.sole.plain_C 0).trans (sg.trans hg)) ((old_Ca h 0).trans (sg.trans hg))
    hE (hdv.trans hg) hg

private theorem split_roles (r : Agent) (hr : r = 1 ∨ r = 2)
    (d g : Fin 5) (hd : d = 1 ∨ d = 2) (hg : g = 1 ∨ g = 2) (hdg : d ≠ g)
    (e : Agent → Agent) (he : Function.Bijective e)
    (hF : ∀ i, i = 1 ∨ i = 2 → i ≠ r → e i = 2)
    (s : SoleLowSplitSafe w base low 0 d g (price w base low 0 (e 0) (soleLowBank d g (e 0))))
    (j : SoleLowSplitSafe w base low 3 d g (price w base low 3 (e 3) (soleLowBank d g (e 3))))
    (p : SoleLowSplitSafe w base low r d g (price w base low r (e r) (soleLowBank d g (e r)))) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  apply finish_cores h e he (soleLowBank d g)
  · rcases hd with rfl|rfl <;> rcases hg with rfl|rfl <;> first | exact False.elim (hdg rfl) | decide
  · rcases hd with rfl|rfl <;> rcases hg with rfl|rfl <;> first | exact False.elim (hdg rfl) | decide
  · intro i
    by_cases hi0 : i = 0
    · subst i; exact s
    by_cases hi3 : i = 3
    · subst i; exact j
    by_cases hir : i = r
    · subst i; exact p
    have hi : i = 1 ∨ i = 2 := by fin_cases i <;> simp_all
    rw [hF i hi hir]
    exact safe_F h i hi d g hd

/-- Common terminal when a right row takes the padded G. Its actual
price must buy the four one-tail heads, not the rival wholes. -/
private theorem K_layout (r : Agent) (hr : r = 1 ∨ r = 2) (d g : Fin 5)
    (hd : d = 1 ∨ d = 2) (hg : g = 1 ∨ g = 2) (hdg : d ≠ g)
    (hE : price w base low r 1 {4} ≤ price w base low r 3 {g})
    (hD : price w base low r 1 {d} ≤ price w base low r 3 {g})
    (hP : price w base low r 0 {3} ≤ price w base low r 3 {g})
    (hA : price w base low r 0 {0} ≤ price w base low r 3 {g}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let e : Agent → Agent := ![1,if r = 1 then 3 else 2,if r = 2 then 3 else 2,0]
  have h3 : e 3 = 0 := rfl
  have hR : e r = 3 := by rcases hr with rfl|rfl <;> decide
  refine split_roles h r hr d g hd hg hdg e (by rcases hr with rfl|rfl <;> decide) ?_ ?_ ?_ ?_
  · intro i hi hne; rcases hr with rfl|rfl <;> rcases hi with rfl|rfl <;> first | contradiction | decide
  · exact safe_S_D h d g hd
  · rw [h3]
    exact safe_J h d g hd 0 ((old_J h).le.trans h.ctx.offender_J.le)
  · rw [hR]
    exact split_safe h r d g (by rcases hd with rfl|rfl <;> decide) _ hP hA hE hD (core_pad h r 3 g)

theorem SolePaidJLowPrices.split_K_complete
    (r : Agent) (hr : r = 1 ∨ r = 2)
    (hE : price w base low r 1 {4} ≤ price w base low r 3 {2})
    (hD : price w base low r 1 {1} ≤ price w base low r 3 {2})
    (hP : price w base low r 0 {3} ≤ price w base low r 3 {2})
    (hA : price w base low r 0 {0} ≤ price w base low r 3 {2}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y :=
  K_layout h r hr 1 2 (Or.inl rfl) (Or.inr rfl) (by decide) hE hD hP hA

theorem SolePaidJLowPrices.spend_F_one_complete
    (r : Agent) (hr : r = 1 ∨ r = 2)
    (hF : w r (base 2) < price w base low r 3 {1}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  have gain := (right_F h r hr).trans hF.le
  exact K_layout h r hr 2 1 (Or.inr rfl) (Or.inl rfl) (by decide)
    ((h.ctx.sole.sole_D r (by rcases hr with rfl|rfl <;> decide)).trans gain)
    ((old_Dother h r (by rcases hr with rfl|rfl <;> decide) 2 (Or.inr rfl)).trans gain)
    ((h.ctx.sole.plain_C r).trans gain) ((old_Ca h r).trans gain)

theorem SolePaidJLowPrices.split_U_complete
    (r : Agent) (hr : r = 1 ∨ r = 2)
    (hU : price w base low r 1 {4,1} ≤ price w base low r 0 {3,0})
    (hG : w r (base 3) ≤ price w base low r 0 {3,0}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let e : Agent → Agent := ![1,if r = 1 then 0 else 2,if r = 2 then 0 else 2,3]
  have hR : e r = 0 := by rcases hr with rfl|rfl <;> decide
  refine split_roles h r hr 1 2 (Or.inl rfl) (Or.inr rfl) (by decide)
      e (by rcases hr with rfl|rfl <;> decide) ?_ ?_ ?_ ?_
  · intro i hi hne; rcases hr with rfl|rfl <;> rcases hi with rfl|rfl <;> first | contradiction | decide
  · exact safe_S_D h 1 2 (Or.inl rfl)
  · exact safe_J h 1 2 (Or.inl rfl) 3 ((old_J h).le.trans (core_pad h 3 3 2))
  · rw [hR]
    exact split_safe h r 1 2 (by decide) _
      (h.ctx.old.price_mono r 0 (by decide)) (h.ctx.old.price_mono r 0 (by decide))
      ((h.ctx.old.price_mono r 1 (by decide : ({4} : Finset (Fin 5)) ⊆ {4,1})).trans hU)
      ((h.ctx.old.price_mono r 1 (by decide : ({1} : Finset (Fin 5)) ⊆ {4,1})).trans hU) hG

theorem SolePaidJLowPrices.split_B_complete
    (r : Agent) (hr : r = 1 ∨ r = 2)
    (hU : price w base low r 0 {3,0} ≤ price w base low r 1 {4,1})
    (hG : w r (base 3) ≤ price w base low r 1 {4,1})
    (hleft : price w base low 0 1 {4} ≤ price w base low 0 3 {2}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let e : Agent → Agent := ![3,if r = 1 then 1 else 2,if r = 2 then 1 else 2,0]
  have hR : e r = 1 := by rcases hr with rfl|rfl <;> decide
  refine split_roles h r hr 1 2 (Or.inl rfl) (Or.inr rfl) (by decide)
      e (by rcases hr with rfl|rfl <;> decide) ?_ ?_ ?_ ?_
  · intro i hi hne; rcases hr with rfl|rfl <;> rcases hi with rfl|rfl <;> first | contradiction | decide
  · have grow := core_pad h 0 3 2
    have sgain := h.ctx.sole.nh.disjoint.S_gain.le.trans grow
    exact split_safe h 0 1 2 (by decide) _
      ((h.ctx.sole.plain_C 0).trans sgain) ((old_Ca h 0).trans sgain)
      hleft (h.D_one_S.trans grow) grow
  · exact safe_J h 1 2 (Or.inl rfl) 0 ((old_J h).le.trans h.ctx.offender_J.le)
  · rw [hR]
    exact split_safe h r 1 2 (by decide) _
      ((h.ctx.old.price_mono r 0 (by decide : ({3} : Finset (Fin 5)) ⊆ {3,0})).trans hU)
      ((h.ctx.old.price_mono r 0 (by decide : ({0} : Finset (Fin 5)) ⊆ {3,0})).trans hU)
      (h.ctx.old.price_mono r 1 (by decide)) (h.ctx.old.price_mono r 1 (by decide)) hG

/-- The remaining entrance compares the actual two G tails against
the E and U packets, with a physically bare F. -/
abbrev soleLowDoubleBank : Agent → Finset (Fin 5) := ![{3,0},{4},∅,{1,2}]

abbrev SoleLowDoubleSafe (w : Valuation) (base : Agent → Good) (low : Fin 5 → Good)
    (i : Agent) (q : ℝ) : Prop :=
  ∀ c a, a ∈ soleLowDoubleBank c →
    price w base low i c ((soleLowDoubleBank c).erase a) ≤ q

private theorem double_safe (i : Agent) (q : ℝ)
    (cta : price w base low i 0 {3} ≤ q) (caa : price w base low i 0 {0} ≤ q)
    (da : w i (base 1) ≤ q)
    (g1 : price w base low i 3 {1} ≤ q) (g2 : price w base low i 3 {2} ≤ q) :
    SoleLowDoubleSafe w base low i q := by
  intro c a ha
  fin_cases c
  · change a ∈ ({3,0} : Finset (Fin 5)) at ha
    rcases (show a = 3 ∨ a = 0 by simpa using ha) with rfl|rfl
    · exact caa
    · exact cta
  · have ha' : a = 4 := by simpa [soleLowDoubleBank] using ha
    subst a
    change price w base low i 1 (({4} : Finset (Fin 5)).erase 4) ≤ q
    simpa [price] using da
  · simpa [soleLowDoubleBank] using ha
  · change a ∈ ({1,2} : Finset (Fin 5)) at ha
    rcases (show a = 1 ∨ a = 2 by simpa using ha) with rfl|rfl
    · exact g2
    · exact g1

private theorem double_old (i : Agent) (q : ℝ) (old : value w i (X i) ≤ q)
    (g1 : price w base low i 3 {1} ≤ q) (g2 : price w base low i 3 {2} ≤ q) :
    SoleLowDoubleSafe w base low i q :=
  double_safe h i q ((h.ctx.sole.plain_C i).trans old) ((old_Ca h i).trans old)
    ((h.ctx.old.core_budget i 1 (Or.inr rfl)).trans old) g1 g2

private theorem double_roles (r : Agent) (hr : r = 1 ∨ r = 2)
    (e : Agent → Agent) (he : Function.Bijective e)
    (hF : ∀ i, i = 1 ∨ i = 2 → i ≠ r → e i = 2)
    (h1 : ∀ i, i = 1 ∨ i = 2 → price w base low i 3 {1} ≤ w i (base 2))
    (h2 : ∀ i, i = 1 ∨ i = 2 → price w base low i 3 {2} ≤ w i (base 2))
    (s : SoleLowDoubleSafe w base low 0 (price w base low 0 (e 0) (soleLowDoubleBank (e 0))))
    (j : SoleLowDoubleSafe w base low 3 (price w base low 3 (e 3) (soleLowDoubleBank (e 3))))
    (p : SoleLowDoubleSafe w base low r (price w base low r (e r) (soleLowDoubleBank (e r)))) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  apply finish_cores h e he soleLowDoubleBank (by decide) (by decide)
  intro i
  by_cases hi0 : i = 0
  · subst i; exact s
  by_cases hi3 : i = 3
  · subst i; exact j
  by_cases hir : i = r
  · subst i; exact p
  have hi : i = 1 ∨ i = 2 := by fin_cases i <;> simp_all
  rw [hF i hi hir]
  exact double_old h i _
    (by simpa [soleLowDoubleBank,price] using right_F h i hi)
    (by simpa [soleLowDoubleBank,price] using h1 i hi)
    (by simpa [soleLowDoubleBank,price] using h2 i hi)

theorem SolePaidJLowPrices.G_double_complete
    (r : Agent) (hr : r = 1 ∨ r = 2)
    (hS1 : price w base low 0 3 {1} ≤ price w base low 0 1 {4})
    (hS2 : price w base low 0 3 {2} ≤ price w base low 0 1 {4})
    (hJ1 : price w base low 3 3 {1} ≤ price w base low 3 0 {3,0})
    (hJ2 : price w base low 3 3 {2} ≤ price w base low 3 0 {3,0})
    (hF1 : ∀ i, i = 1 ∨ i = 2 → price w base low i 3 {1} ≤ w i (base 2))
    (hF2 : ∀ i, i = 1 ∨ i = 2 → price w base low i 3 {2} ≤ w i (base 2))
    (hD : w r (base 1) ≤ price w base low r 3 {1,2})
    (hP : price w base low r 0 {3} ≤ price w base low r 3 {1,2})
    (hA : price w base low r 0 {0} ≤ price w base low r 3 {1,2}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let e : Agent → Agent := ![1,if r = 1 then 3 else 2,if r = 2 then 3 else 2,0]
  have hR : e r = 3 := by rcases hr with rfl|rfl <;> decide
  refine double_roles h r hr e (by rcases hr with rfl|rfl <;> decide) ?_ hF1 hF2 ?_ ?_ ?_
  · intro i hi hn; rcases hr with rfl|rfl <;> rcases hi with rfl|rfl <;> first | contradiction | decide
  · exact double_old h 0 _ h.ctx.sole.S_veto.le hS1 hS2
  · exact double_old h 3 _ ((old_J h).le.trans h.ctx.offender_J.le) hJ1 hJ2
  · rw [hR]
    exact double_safe h r _ hP hA hD
      (h.ctx.old.price_mono r 3 (by decide)) (h.ctx.old.price_mono r 3 (by decide))

theorem SolePaidJLowPrices.G_double_E_complete
    (r : Agent) (hr : r = 1 ∨ r = 2)
    (hS1 : price w base low 0 3 {1} ≤ price w base low 0 1 {4})
    (hS2 : price w base low 0 3 {2} ≤ price w base low 0 1 {4})
    (hJ1 : price w base low 3 3 {1} ≤ price w base low 3 0 {3,0})
    (hJ2 : price w base low 3 3 {2} ≤ price w base low 3 0 {3,0})
    (hF1 : ∀ i, i = 1 ∨ i = 2 → price w base low i 3 {1} ≤ w i (base 2))
    (hF2 : ∀ i, i = 1 ∨ i = 2 → price w base low i 3 {2} ≤ w i (base 2))
    (hU : price w base low r 0 {3,0} ≤ price w base low r 1 {4})
    (hX : price w base low r 3 {1,2} ≤ price w base low r 1 {4}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let e : Agent → Agent := ![3,if r = 1 then 1 else 2,if r = 2 then 1 else 2,0]
  have hR : e r = 1 := by rcases hr with rfl|rfl <;> decide
  refine double_roles h r hr e (by rcases hr with rfl|rfl <;> decide) ?_ hF1 hF2 ?_ ?_ ?_
  · intro i hi hn; rcases hr with rfl|rfl <;> rcases hi with rfl|rfl <;> first | contradiction | decide
  · change SoleLowDoubleSafe w base low 0 (price w base low 0 3 {1,2})
    exact double_old h 0 _
      (h.ctx.sole.nh.disjoint.S_gain.le.trans ((core_pad h 0 3 1).trans (h.ctx.old.price_mono 0 3 (by decide))))
      (h.ctx.old.price_mono 0 3 (by decide)) (h.ctx.old.price_mono 0 3 (by decide))
  · exact double_old h 3 _ ((old_J h).le.trans h.ctx.offender_J.le) hJ1 hJ2
  · rw [hR]
    exact double_safe h r _
      ((h.ctx.old.price_mono r 0 (by decide : ({3} : Finset (Fin 5)) ⊆ {3,0})).trans hU)
      ((h.ctx.old.price_mono r 0 (by decide : ({0} : Finset (Fin 5)) ⊆ {3,0})).trans hU)
      (core_pad h r 1 4)
      ((h.ctx.old.price_mono r 3 (by decide : ({1} : Finset (Fin 5)) ⊆ {1,2})).trans hX)
      ((h.ctx.old.price_mono r 3 (by decide : ({2} : Finset (Fin 5)) ⊆ {1,2})).trans hX)

theorem SolePaidJLowPrices.G_double_U_complete
    (r : Agent) (hr : r = 1 ∨ r = 2)
    (hS1 : price w base low 0 3 {1} ≤ price w base low 0 1 {4})
    (hS2 : price w base low 0 3 {2} ≤ price w base low 0 1 {4})
    (hJ1 : price w base low 3 3 {1} ≤ price w base low 3 0 {3,0})
    (hJ2 : price w base low 3 3 {2} ≤ price w base low 3 0 {3,0})
    (hF1 : ∀ i, i = 1 ∨ i = 2 → price w base low i 3 {1} ≤ w i (base 2))
    (hF2 : ∀ i, i = 1 ∨ i = 2 → price w base low i 3 {2} ≤ w i (base 2))
    (hE : price w base low r 1 {4} ≤ price w base low r 0 {3,0})
    (hX : price w base low r 3 {1,2} ≤ price w base low r 0 {3,0}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let e : Agent → Agent := ![1,if r = 1 then 0 else 2,if r = 2 then 0 else 2,3]
  have hR : e r = 0 := by rcases hr with rfl|rfl <;> decide
  refine double_roles h r hr e (by rcases hr with rfl|rfl <;> decide) ?_ hF1 hF2 ?_ ?_ ?_
  · intro i hi hn; rcases hr with rfl|rfl <;> rcases hi with rfl|rfl <;> first | contradiction | decide
  · exact double_old h 0 _ h.ctx.sole.S_veto.le hS1 hS2
  · change SoleLowDoubleSafe w base low 3 (price w base low 3 3 {1,2})
    exact double_old h 3 _
      ((old_J h).le.trans ((core_pad h 3 3 1).trans (h.ctx.old.price_mono 3 3 (by decide))))
      (h.ctx.old.price_mono 3 3 (by decide)) (h.ctx.old.price_mono 3 3 (by decide))
  · rw [hR]
    exact double_safe h r _
      (h.ctx.old.price_mono r 0 (by decide)) (h.ctx.old.price_mono r 0 (by decide))
      ((core_pad h r 1 4).trans hE)
      ((h.ctx.old.price_mono r 3 (by decide : ({1} : Finset (Fin 5)) ⊆ {1,2})).trans hX)
      ((h.ctx.old.price_mono r 3 (by decide : ({2} : Finset (Fin 5)) ⊆ {1,2})).trans hX)

end
end Pro22TwoClans
