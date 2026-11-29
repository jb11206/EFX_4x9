import Pro22TwoClans.ScalarThreeOneHardCrossSetup

/-!
# Forced mixed prices in the hard crossed 3+1 market

The C+t+x invoices at I and T are forced by actual opposite-source
turnovers.  S receives its old strictly desired bare G; no nonexistent
old receipt floor at S is used.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

theorem exists_first_low_max (w : Valuation) (low : Fin 5 → Good) (i : Agent)
    (A : Finset (Fin 5)) (hne : A.Nonempty) :
    ∃ a ∈ A, (∀ b ∈ A, w i (low b) ≤ w i (low a)) ∧
      (∀ b ∈ A, w i (low b) = w i (low a) → low a ≤ low b) := by
  classical
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image A (fun k => w i (low k)) hne
  let T := A.filter (fun k => w i (low k) = w i (low m))
  have hT : T.Nonempty := ⟨m,by simp [T,hm]⟩
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image T low hT
  have haA := (Finset.mem_filter.mp ha).1
  have hae := (Finset.mem_filter.mp ha).2
  refine ⟨a,haA,?_,?_⟩
  · intro b hb
    rw [hae]
    exact hmax b hb
  · intro b hb he
    exact hmin b (Finset.mem_filter.mpr ⟨hb,he.trans hae⟩)

theorem exists_first_original_max (w : Valuation) (low : Fin 5 → Good) (i : Agent) :
    ∃ a ∈ ({0,1,2} : Finset (Fin 5)),
      (∀ b ∈ ({0,1,2} : Finset (Fin 5)), w i (low b) ≤ w i (low a)) ∧
      (∀ b ∈ ({0,1,2} : Finset (Fin 5)), w i (low b) = w i (low a) → low a ≤ low b) := by
  classical
  let A : Finset (Fin 5) := {0,1,2}
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image A (fun k => w i (low k)) (by simp [A])
  let T := A.filter (fun k => w i (low k) = w i (low m))
  have hT : T.Nonempty := ⟨m,by simp [T,hm]⟩
  obtain ⟨a,ha,hmin⟩ := Finset.exists_min_image T low hT
  have haA := (Finset.mem_filter.mp ha).1
  have hae := (Finset.mem_filter.mp ha).2
  refine ⟨a,haA,?_,?_⟩
  · intro b hb
    rw [hae]
    exact hmax b hb
  · intro b hb he
    exact hmin b (Finset.mem_filter.mpr ⟨hb,he.trans hae⟩)

theorem original_max_after_swap (w : Valuation) (low : Fin 5 → Good) (i : Agent)
    (a : Fin 5) (ha : a ∈ ({0,1,2} : Finset (Fin 5)))
    (hm : ∀ b ∈ ({0,1,2} : Finset (Fin 5)), w i (low b) ≤ w i (low a)) :
    ∀ b ∈ ({0,1,2} : Finset (Fin 5)),
      w i (low (Equiv.swap 0 a b)) ≤ w i (low (Equiv.swap 0 a 0)) := by
  intro b hb
  have he : Equiv.swap 0 a b ∈ ({0,1,2} : Finset (Fin 5)) := by
    fin_cases a <;> fin_cases b <;> simp_all <;> decide
  simpa using hm (Equiv.swap 0 a b) he

theorem original_swap_mem (a b : Fin 5)
    (ha : a ∈ ({0,1,2} : Finset (Fin 5))) (hb : b ∈ ({0,1,2} : Finset (Fin 5))) :
    Equiv.swap 0 a b ∈ ({0,1,2} : Finset (Fin 5)) := by
  fin_cases a <;> fin_cases b <;> simp_all <;> decide

theorem original_swap_three (a : Fin 5) (ha : a ∈ ({0,1,2} : Finset (Fin 5))) :
    Equiv.swap 0 a 3 = 3 := by fin_cases a <;> simp_all <;> decide

theorem original_swap_four (a : Fin 5) (ha : a ∈ ({0,1,2} : Finset (Fin 5))) :
    Equiv.swap 0 a 4 = 4 := by fin_cases a <;> simp_all <;> decide

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : HardCrossContext w B base low lower X)

include h

theorem HardCrossContext.cross_T_endpoint (i : Agent) (hi : i = 1 ∨ i = 2) :
    ∃ e : Equiv.Perm Agent, e i = 0 ∧ e 3 = 1 ∧ e 0 = 3 ∧
      ∀ r, r ≠ i → r ≠ 3 → value w r (X r) ≤ value w r (X (e r)) := by
  rcases hi with rfl | rfl
  · let e : Equiv.Perm Agent := Equiv.ofBijective (![3,0,2,1] : Agent → Agent) (by decide)
    refine ⟨e,rfl,rfl,rfl,?_⟩
    intro r hr1 hr3
    fin_cases r
    · exact h.arrow_SJ.le
    · exact False.elim (hr1 rfl)
    · exact le_rfl
    · exact False.elim (hr3 rfl)
  · let e : Equiv.Perm Agent := Equiv.ofBijective (![3,2,0,1] : Agent → Agent) (by decide)
    refine ⟨e,rfl,rfl,rfl,?_⟩
    intro r hr2 hr3
    fin_cases r
    · exact h.arrow_SJ.le
    · exact h.arrow_TI.le
    · exact False.elim (hr2 rfl)
    · exact False.elim (hr3 rfl)

theorem HardCrossContext.plain_C_nonS (i : Agent) (hi : i ≠ 0) :
    price w base low i 0 {3} ≤ value w i (X i) := by
  fin_cases i
  · exact False.elim (hi rfl)
  · exact h.force_plain_C 1 (Or.inl rfl)
  · exact h.force_plain_C 2 (Or.inr rfl)
  · simpa [h.receipt,threeOneTails,price] using h.plain_C_J

theorem HardCrossContext.force_small_C
    (hplainS : price w base low 0 0 {3} ≤ w 0 (base 3))
    (i : Agent) (hi : i = 1 ∨ i = 2)
    (a : Fin 5) (ha : a ∈ ({0,1,2} : Finset (Fin 5))) :
    price w base low i 0 {3,a} ≤ value w i (X i) := by
  by_contra! hbad
  have hi0 : i ≠ 0 := by rcases hi with rfl | rfl <;> decide
  have hi3 : i ≠ 3 := by rcases hi with rfl | rfl <;> decide
  have ha3 : a ≠ 3 := by fin_cases a <;> simp_all
  have ha4 : a ≠ 4 := by fin_cases a <;> simp_all
  obtain ⟨e,hei,he3,he0,hother⟩ := h.cross_T_endpoint i hi
  let Y := pooledTurnover X e i 3 (packet base low 0 {3,a}) (packet base low 1 {4})
  have gains (r : Agent) : value w r (X r) ≤ value w r (Y r) := by
    by_cases hri : r = i
    · subst r
      simpa [Y,pooledTurnover,packet_value h.old.inventory] using hbad.le
    by_cases hr3 : r = 3
    · subst r
      simpa [Y,pooledTurnover,hi3.symm,packet_value h.old.inventory] using h.hardD.le
    · simpa [Y,pooledTurnover,hri,hr3] using hother r hri hr3
  have hY0 : value w 0 (Y 0) = w 0 (base 3) := by
    simp [Y,pooledTurnover,hi0.symm,he0,h.old.old_price,threeOneTails,price]
  have hC (r : Agent) : HeadBound w r (packet base low 0 {3,a}) (value w r (Y r)) := by
    by_cases hr0 : r = 0
    · subst r
      rw [hY0]
      apply packet_two_heads h.old.inventory w h.old.nonnegative h.old.premium 0 0 3 a ha3.symm
      · simpa [price] using hplainS
      · have hs := h.old.source_subpacket 0 0 (Or.inl rfl) {a}
          (by simpa [threeOneTails] using ha)
        have hg := h.arrow_SJ.le
        change value w 0 (X 0) ≤ value w 0 (X 3) at hg
        simpa [price,h.old.old_price,threeOneTails] using hs.trans hg
    · have hp := h.plain_C_nonS r hr0
      have haPaid := h.old.source_subpacket r 0 (Or.inl rfl) {a}
        (by simpa [threeOneTails] using ha)
      have hh := packet_two_heads h.old.inventory w h.old.nonnegative h.old.premium
        r 0 3 a ha3.symm (value w r (X r))
        (by simpa [price] using hp) (by simpa [price] using haPaid)
      exact fun g hg => (hh g hg).trans (gains r)
  apply h.old.no_turnover_gain i 3 hi3 e hei he3 {3,a} {4}
    (by simp [ha4,ha4.symm]) (by simp [ha3,ha3.symm]) ?_
    hbad.le h.hardD.le (Or.inl hbad) hother
  apply h.old.turnover_efx i 3 e hei he3 {3,a} {4} hC
  intro r g hg
  exact (h.old.simple_heads 1 (Or.inr rfl) 4 r g hg).trans (gains r)

theorem HardCrossContext.free_gt_Tpad_add_original_I
    (hplainS : price w base low 0 0 {3} ≤ w 0 (base 3))
    (a : Fin 5) (ha : a ∈ ({0,1,2} : Finset (Fin 5))) :
    w 2 (low 3) + w 2 (low a) < w 2 (low 4) := by
  have hh := h.force_small_C hplainS 2 (Or.inr rfl) a ha
  have hc := h.hardC
  have ha3 : a ≠ 3 := by fin_cases a <;> simp_all
  simp [price,ha3,ha3.symm] at hh hc
  linarith

omit h in
theorem ScalarThreeOneContext.permute_originals
    (old : ScalarThreeOneContext w B base low lower X)
    (e : Equiv.Perm (Fin 5)) (he3 : e 3 = 3) (he4 : e 4 = 4) :
    ScalarThreeOneContext w B base (fun k => low (e k)) lower X := by
  have himage : ({0,1,2} : Finset (Fin 5)).image e = {0,1,2} := by
    apply Finset.eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hk
      have ha3 : a ≠ 3 := by fin_cases a <;> simp_all
      have ha4 : a ≠ 4 := by fin_cases a <;> simp_all
      have h3 : e a ≠ 3 := fun hh => ha3 (e.injective (hh.trans he3.symm))
      have h4 : e a ≠ 4 := fun hh => ha4 (e.injective (hh.trans he4.symm))
      have hh : e a = 0 ∨ e a = 1 ∨ e a = 2 := by omega
      simpa using hh
    · rw [Finset.card_image_of_injective _ e.injective]
  refine {
    nonnegative := old.nonnegative
    inventory := old.inventory.permute_lows e
    shape := ?_
    maximum := old.maximum
    premium := old.premium
    source_zero := old.source_zero
    source_one := old.source_one
    only_sources := old.only_sources }
  rw [old.shape]
  funext i
  fin_cases i
  · change insert (base 0) (({0,1,2} : Finset (Fin 5)).image low) =
      insert (base 0) (({0,1,2} : Finset (Fin 5)).image (low ∘ e))
    rw [← Finset.image_image,himage]
  · simp [threeOneOld,scalarLayoutBy,threeOneTails,he3]
  · simp [threeOneOld,scalarLayoutBy,threeOneTails]
  · simp [threeOneOld,scalarLayoutBy,threeOneTails]

theorem HardCrossContext.permute_originals
    (e : Equiv.Perm (Fin 5)) (he3 : e 3 = 3) (he4 : e 4 = 4) :
    HardCrossContext w B base (fun k => low (e k)) lower X := by
  refine ⟨h.old.permute_originals e he3 he4,?_,?_⟩
  · simpa [price,he4] using h.hardC
  · simpa [price,he4] using h.hardD

omit h in
/-- Tail-only relabelling keeps the actual state and the physical tie
order. It names a selected original as index zero. -/
theorem ScalarThreeOneContext.swap_original
    (old : ScalarThreeOneContext w B base low lower X)
    (a : Fin 5) (ha : a ∈ ({0,1,2} : Finset (Fin 5))) :
    ScalarThreeOneContext w B base (fun k => low (Equiv.swap 0 a k)) lower X :=
  old.permute_originals (Equiv.swap 0 a) (original_swap_three a ha) (original_swap_four a ha)

theorem HardCrossContext.swap_original (a : Fin 5)
    (ha : a ∈ ({0,1,2} : Finset (Fin 5))) :
    HardCrossContext w B base (fun k => low (Equiv.swap 0 a k)) lower X :=
  h.permute_originals (Equiv.swap 0 a) (original_swap_three a ha) (original_swap_four a ha)

end

end Pro22TwoClans
