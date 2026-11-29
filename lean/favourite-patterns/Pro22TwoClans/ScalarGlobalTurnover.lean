import Pro22TwoClans.ScalarGlobalGeometry

/-! Physical quote-path turnovers for the original global intersecting
three-source argument. UNCHECKED pending the pinned Lean replay. -/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

def globalSimplePad (i : Agent) : Fin 5 := if i = 1 then 2 else 3

section

variable {v : Valuation} {native : Agent → Good} {x y : Good}
  {B : Finset Good} {z : Agent → ℝ} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}

variable (h : GlobalThreeContext v native x y B z base low lower X)

include h

theorem GlobalThreeContext.bare_shift_gain (M : Agent)
    (hgain : value v M (X M) < v M (base 3)) :
    value (coreShift v B z) M (X M) < coreShift v B z M (base 3) := by
  rw [h.raw_receipt]
  simpa [coreShift,h.inventory.core] using add_lt_add_right hgain (z M)

theorem GlobalThreeContext.simple_pad_shift (i : Agent) (hi : i = 1 ∨ i = 2) :
    coreShift v B z i (low 4) ≤ coreShift v B z i (low (globalSimplePad i)) := by
  rcases hi with rfl | rfl
  · simpa [coreShift,h.inventory.low,globalSimplePad] using h.simple_pad_one
  · simpa [coreShift,h.inventory.low,globalSimplePad] using h.simple_pad_two

theorem GlobalThreeContext.old_simple (i j : Agent) (hj : j = 1 ∨ j = 2) :
    value (coreShift v B z) i (X j) = coreShift v B z i (base j) +
      coreShift v B z i (low (globalSimplePad j)) := by
  rcases hj with rfl | rfl
  · simpa [globalSimplePad] using h.old_one i
  · simpa [globalSimplePad] using h.old_two i

/-- Turnover when the double source is fixed or receives the final bare
core.  Every changed opposing head is an old-paid raw core. -/
theorem GlobalThreeContext.no_hard_path_without_double_interior
    (M : Agent) (hM : M ≠ 3) (hgain : value v M (X M) < v M (base 3))
    (e : Equiv.Perm Agent) (heM : e M = 3) (he3 : e 3 ≠ 3)
    (hquotes : ∀ i, i ≠ M → e i ≠ i → value (coreShift v B z) i (X i) <
      value (coreShift v B z) i ({base (e i),low 4} : Finset Good))
    (hzero : e 0 = 0 ∨ M = 0) : False := by
  classical
  let K : Agent → Finset (Fin 5) := fun i =>
    if i = M then ∅ else if i = 3 then {4} else if i = 0 then {0,1}
    else {globalSimplePad i}
  have hdis : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by
    intro i j hij
    fin_cases M <;> fin_cases i <;> fin_cases j <;> simp_all [K,globalSimplePad]
  have hsize : (∑ i : Agent, (K i).card) ≤ 4 := by
    fin_cases M <;> simp_all [K,globalSimplePad,Fin.sum_univ_four]
  have hYM : scalarLayoutBy base low e K M = {base 3} := by simp [scalarLayoutBy,K,heM]
  have hstrictM : value (coreShift v B z) M (X M) <
      value (coreShift v B z) M (scalarLayoutBy base low e K M) := by
    rw [hYM]
    simpa [value] using h.bare_shift_gain M hgain
  have hcore (i : Agent) (hi : i ≠ M) : e i ≠ 3 :=
    fun he => hi (e.injective (he.trans heM.symm))
  have hfix0 (hi : (0 : Agent) ≠ M) : e 0 = 0 :=
    hzero.resolve_right (fun he => hi he.symm)
  have hYi (i : Agent) (hiM : i ≠ M) (hi0 : i ≠ 0) :
      scalarLayoutBy base low e K i =
        {base (e i),low (if i = 3 then 4 else globalSimplePad i)} := by
    by_cases hi3 : i = 3
    · subst i
      simp [scalarLayoutBy,K,hiM]
    · simp [scalarLayoutBy,K,hiM,hi0,hi3]
  have hgains (i : Agent) : value (coreShift v B z) i (X i) ≤
      value (coreShift v B z) i (scalarLayoutBy base low e K i) := by
    by_cases hiM : i = M
    · subst i
      exact hstrictM.le
    by_cases hi0 : i = 0
    · subst i
      have heq : scalarLayoutBy base low e K 0 = X 0 := by
        simp [scalarLayoutBy,K,hiM,hfix0 hiM,h.shape,globalThreeOld]
      rw [heq]
    by_cases hi3 : i = 3
    · subst i
      simpa [hYi 3 hiM hi0] using (hquotes 3 hiM he3).le
    have his : i = 1 ∨ i = 2 := by fin_cases i <;> simp_all
    rw [hYi i hiM hi0]
    simp only [hi3,if_false]
    by_cases hei : e i = i
    · rw [hei,h.pair_value,h.old_simple i i his]
    · have hq := hquotes i hiM hei
      rw [h.pair_value] at hq ⊢
      linarith [h.simple_pad_shift i his]
  apply h.no_old_paid_layout e e.bijective K hdis hsize ?_ hgains ⟨M,hstrictM⟩
  intro j
  by_cases hjM : j = M
  · subst j
    rw [hYM]
    exact h.bare_heads 3
  by_cases hj0 : j = 0
  · subst j
    have heq : scalarLayoutBy base low e K 0 = X 0 := by
      simp [scalarLayoutBy,K,hjM,hfix0 hjM,h.shape,globalThreeOld]
    rw [heq]
    exact fun i g hg => h.maximum.eligible.2.1 i 0 g hg
  · rw [hYi j hjM hj0]
    exact h.simple_heads (e j) (hcore j hjM) _

/-- The bare predecessor directly takes the double's actual weak quote.
The retained old pad at the double is the other physical old pad. -/
theorem GlobalThreeContext.no_weak_direct_double
    (M : Agent) (hM : M ≠ 3) (hgain : value v M (X M) < v M (base 3))
    (hweak : ∀ i, value (coreShift v B z) i ({base 0,low 4} : Finset Good) ≤
      value (coreShift v B z) i (X i))
    (e : Equiv.Perm Agent) (heM : e M = 3) (he3 : e 3 = 0)
    (hquotes : ∀ i, i ≠ M → e i ≠ i → GlobalWeakQuote (coreShift v B z) X base low i (e i)) : False := by
  classical
  have hq3 := (hquotes 3 hM.symm (by rw [he3]; decide)).2
  rw [he3] at hq3
  simp only [eq_self,ite_true] at hq3
  obtain ⟨a,ha,hqa⟩ := hq3
  let b : Fin 5 := if a = 0 then 1 else 0
  have hb : b = 0 ∨ b = 1 := by rcases ha with rfl | rfl <;> simp [b]
  have hab : a ≠ b := by rcases ha with rfl | rfl <;> simp [b]
  let K : Agent → Finset (Fin 5) := fun i =>
    if i = M then ∅ else if i = 3 then {4,a} else if i = 0 then {b}
    else {globalSimplePad i}
  have hdis : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by
    intro i j hij
    rcases ha with rfl | rfl <;> fin_cases M <;> fin_cases i <;> fin_cases j <;>
      simp_all [K,b,globalSimplePad]
  have hsize : (∑ i : Agent, (K i).card) ≤ 4 := by
    rcases ha with rfl | rfl <;> fin_cases M <;> simp_all [K,b,globalSimplePad,Fin.sum_univ_four]
  have hYM : scalarLayoutBy base low e K M = {base 3} := by simp [scalarLayoutBy,K,heM]
  have hY3 : scalarLayoutBy base low e K 3 = {base 0,low 4,low a} := by
    simp [scalarLayoutBy,K,hM.symm,he3]
  have hstrictM : value (coreShift v B z) M (X M) <
      value (coreShift v B z) M (scalarLayoutBy base low e K M) := by
    rw [hYM]
    simpa [value] using h.bare_shift_gain M hgain
  have hcore (i : Agent) (hi : i ≠ M) : e i ≠ 3 :=
    fun he => hi (e.injective (he.trans heM.symm))
  have hne0 (i : Agent) (hi : i ≠ 3) : e i ≠ 0 :=
    fun he => hi (e.injective (he.trans he3.symm))
  have hpad := h.weak_double_pad_ge_free hweak
  have hbpad : coreShift v B z 0 (low 4) ≤ coreShift v B z 0 (low b) := by
    rcases hb with hh | hh
    · simpa only [hh] using hpad.1
    · simpa only [hh] using hpad.2
  have hYi (i : Agent) (hiM : i ≠ M) (hi3 : i ≠ 3) :
      scalarLayoutBy base low e K i =
        {base (e i),low (if i = 0 then b else globalSimplePad i)} := by
    by_cases hi0 : i = 0
    · subst i
      simp [scalarLayoutBy,K,hiM]
    · simp [scalarLayoutBy,K,hiM,hi0,hi3]
  have hgains (i : Agent) : value (coreShift v B z) i (X i) ≤
      value (coreShift v B z) i (scalarLayoutBy base low e K i) := by
    by_cases hiM : i = M
    · subst i
      exact hstrictM.le
    by_cases hi3 : i = 3
    · subst i
      rw [hY3]
      exact hqa.le
    rw [hYi i hiM hi3]
    by_cases hi0 : i = 0
    · subst i
      simp only [eq_self,ite_true]
      have hq := (hquotes 0 hiM (hne0 0 (by decide))).2
      simp only [hne0 0 (by decide),if_false] at hq
      rw [h.pair_value] at hq ⊢
      linarith
    simp only [hi0,if_false]
    have his : i = 1 ∨ i = 2 := by fin_cases i <;> simp_all
    by_cases hei : e i = i
    · rw [hei,h.pair_value,h.old_simple i i his]
    · have hq := (hquotes i hiM hei).2
      simp only [hne0 i hi3,if_false] at hq
      rw [h.pair_value] at hq ⊢
      linarith [h.simple_pad_shift i his]
  apply h.no_old_paid_layout e e.bijective K hdis hsize ?_ hgains ⟨M,hstrictM⟩
  intro j
  by_cases hjM : j = M
  · subst j
    rw [hYM]
    exact h.bare_heads 3
  by_cases hj3 : j = 3
  · subst j
    rw [hY3]
    exact h.weak_double_heads hweak a ha
  · rw [hYi j hjM hj3]
    exact h.simple_heads (e j) (hcore j hjM) _

/-- General weak predecessor-pad turnover.  The only extra invoice is
the double's core with its simple predecessor's actual old pad. -/
theorem GlobalThreeContext.no_weak_simple_predecessor
    {M k : Agent} (n : GlobalThreeNatives v native x y base X M k)
    (hweak : ∀ i, value (coreShift v B z) i ({base 0,low 4} : Finset Good) ≤
      value (coreShift v B z) i (X i))
    (e : Equiv.Perm Agent) (heM : e M = 3) (he3 : e 3 ≠ 3)
    (Q : Agent) (hQ : Q = 1 ∨ Q = 2) (heQ : e Q = 0)
    (hquotes : ∀ i, i ≠ M → e i ≠ i → GlobalWeakQuote (coreShift v B z) X base low i (e i))
    (hcap : ∀ i, coreShift v B z i (base 0) + coreShift v B z i (low (globalSimplePad Q)) ≤
      coreShift v B z i (native i)) : False := by
  classical
  have hQ0 : Q ≠ 0 := by rcases hQ with rfl | rfl <;> decide
  have hQ3 : Q ≠ 3 := by rcases hQ with rfl | rfl <;> decide
  have hQM : Q ≠ M := by
    intro hh
    have hh' : (3 : Agent) = 0 := heM.symm.trans (hh ▸ heQ)
    exact (by decide : (3 : Agent) ≠ 0) hh'
  have hqQ := (hquotes Q hQM (by rw [heQ]; exact hQ0.symm)).2
  rw [heQ] at hqQ
  simp only [eq_self,ite_true] at hqQ
  obtain ⟨a,ha,hqa⟩ := hqQ
  let b : Fin 5 := if a = 0 then 1 else 0
  have hb : b = 0 ∨ b = 1 := by rcases ha with rfl | rfl <;> simp [b]
  have hpa : globalSimplePad Q ≠ a := by rcases hQ with rfl | rfl <;> rcases ha with rfl | rfl <;> decide
  let K : Agent → Finset (Fin 5) := fun i =>
    if i = M then ∅ else if i = Q then {globalSimplePad Q,a}
    else if i = 3 then {4} else if i = 0 then {b} else {globalSimplePad i}
  have hdis : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by
    intro i j hij
    rcases ha with rfl | rfl <;> rcases hQ with rfl | rfl <;>
      fin_cases M <;> fin_cases i <;> fin_cases j <;> simp_all [K,b,globalSimplePad]
  have hsize : (∑ i : Agent, (K i).card) ≤ 4 := by
    rcases ha with rfl | rfl <;> rcases hQ with rfl | rfl <;>
      fin_cases M <;> simp_all [K,b,globalSimplePad,Fin.sum_univ_four]
  have hYM : scalarLayoutBy base low e K M = {base 3} := by simp [scalarLayoutBy,K,heM]
  have hYQ : scalarLayoutBy base low e K Q = {base 0,low (globalSimplePad Q),low a} := by
    simp [scalarLayoutBy,K,hQM,heQ]
  have hstrictM : value (coreShift v B z) M (X M) <
      value (coreShift v B z) M (scalarLayoutBy base low e K M) := by
    rw [hYM]
    simpa [value] using h.bare_shift_gain M n.gain
  have hstrictQ : value (coreShift v B z) Q (X Q) <
      value (coreShift v B z) Q (scalarLayoutBy base low e K Q) := by
    rw [hYQ,h.triple_value Q 0 (globalSimplePad Q) a hpa]
    rw [h.triple_value Q 0 4 a (by rcases ha with rfl | rfl <;> decide)] at hqa
    linarith [h.simple_pad_shift Q hQ]
  have hcore (i : Agent) (hi : i ≠ M) : e i ≠ 3 :=
    fun he => hi (e.injective (he.trans heM.symm))
  have hne0 (i : Agent) (hi : i ≠ Q) : e i ≠ 0 :=
    fun he => hi (e.injective (he.trans heQ.symm))
  have hpad := h.weak_double_pad_ge_free hweak
  have hbpad : coreShift v B z 0 (low 4) ≤ coreShift v B z 0 (low b) := by
    rcases hb with hh | hh
    · simpa only [hh] using hpad.1
    · simpa only [hh] using hpad.2
  have hYi (i : Agent) (hiM : i ≠ M) (hiQ : i ≠ Q) :
      scalarLayoutBy base low e K i =
        {base (e i),low (if i = 3 then 4 else if i = 0 then b else globalSimplePad i)} := by
    by_cases hi3 : i = 3
    · subst i
      simp [scalarLayoutBy,K,hiM,hiQ]
    · by_cases hi0 : i = 0
      · subst i
        simp [scalarLayoutBy,K,hiM,hiQ]
      · simp [scalarLayoutBy,K,hiM,hiQ,hi0,hi3]
  have hgains (i : Agent) : value (coreShift v B z) i (X i) ≤
      value (coreShift v B z) i (scalarLayoutBy base low e K i) := by
    by_cases hiM : i = M
    · subst i
      exact hstrictM.le
    by_cases hiQ : i = Q
    · subst i
      exact hstrictQ.le
    rw [hYi i hiM hiQ]
    by_cases hi3 : i = 3
    · subst i
      have hh := (hquotes 3 hiM he3).2
      simp only [hne0 3 hiQ,if_false] at hh
      simpa only [eq_self,ite_true] using hh.le
    simp only [hi3,if_false]
    by_cases hi0 : i = 0
    · subst i
      simp only [eq_self,ite_true]
      have hq := (hquotes 0 hiM (hne0 0 hiQ)).2
      simp only [hne0 0 hiQ,if_false] at hq
      rw [h.pair_value] at hq ⊢
      linarith
    simp only [hi0,if_false]
    have his : i = 1 ∨ i = 2 := by fin_cases i <;> simp_all
    by_cases hei : e i = i
    · rw [hei,h.pair_value,h.old_simple i i his]
    · have hq := (hquotes i hiM hei).2
      simp only [hne0 i hiQ,if_false] at hq
      rw [h.pair_value] at hq ⊢
      linarith [h.simple_pad_shift i his]
  have hfloor (i : Agent) : coreShift v B z i (native i) ≤
      value (coreShift v B z) i (scalarLayoutBy base low e K i) := by
    by_cases hiM : i = M
    · subst i
      simp [hYM,n.mate,value]
    · exact (n.old_shifted_native_floor h i hiM).trans (hgains i)
  have hY := h.inventory.layoutBy e e.bijective K hdis
  have hload := h.inventory.layoutBy_load e e.bijective K
  apply h.maximum.no_strict_receipt hY ?_ (by omega) hgains ⟨M,hstrictM⟩
  intro i j g hg
  by_cases hjQ : j = Q
  · subst j
    rw [hYQ] at hg ⊢
    apply scalar_triple_heads_from_quotes (coreShift v B z) i (base 0)
      (low (globalSimplePad Q)) (low a) (h.inventory.base_ne_low 0 _)
      (h.inventory.base_ne_low 0 a) (h.inventory.low_ne _ a hpa) _
      (h.premium i (base 0) (h.inventory.core 0) _ (h.inventory.low _))
      ((hcap i).trans (hfloor i)) ((h.double_old_quote a ha i).trans (hgains i)) g hg
  have hheads : OldPaidHeads (coreShift v B z) X (scalarLayoutBy base low e K j) := by
    by_cases hjM : j = M
    · subst j
      rw [hYM]
      exact h.bare_heads 3
    · rw [hYi j hjM hjQ]
      exact h.simple_heads (e j) (hcore j hjM) _
  exact (hheads i g hg).trans (hgains i)

/-- Hard turnover retaining both physical double pads at its new simple
core. Its two new core-plus-pad invoices are paid from actual natives. -/
theorem GlobalThreeContext.no_hard_double_turnover
    {M k : Agent} (n : GlobalThreeNatives v native x y base X M k)
    (hM : M = 1 ∨ M = 2)
    (e : Equiv.Perm Agent) (heM : e M = 3) (he3 : e 3 ≠ 3) (he0 : e 0 = M)
    (hquotes : ∀ i, i ≠ M → e i ≠ i → value (coreShift v B z) i (X i) <
      value (coreShift v B z) i ({base (e i),low 4} : Finset Good))
    (hcap : ∀ i a, (a = 0 ∨ a = 1) →
      coreShift v B z i (base M) + coreShift v B z i (low a) ≤ coreShift v B z i (native i)) : False := by
  classical
  have hM0 : M ≠ 0 := by rcases hM with rfl | rfl <;> decide
  let K : Agent → Finset (Fin 5) := fun i =>
    if i = M then ∅ else if i = 0 then {0,1} else if i = 3 then {4} else {globalSimplePad i}
  have hdis : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by
    intro i j hij
    rcases hM with rfl | rfl <;> fin_cases i <;> fin_cases j <;> simp_all [K,globalSimplePad]
  have hsize : (∑ i : Agent, (K i).card) ≤ 4 := by
    rcases hM with rfl | rfl <;> simp [K,globalSimplePad,Fin.sum_univ_four]
  have hYM : scalarLayoutBy base low e K M = {base 3} := by simp [scalarLayoutBy,K,heM]
  have hY0 : scalarLayoutBy base low e K 0 = {base M,low 0,low 1} := by
    simp [scalarLayoutBy,K,hM0.symm,he0]
  have hstrictM : value (coreShift v B z) M (X M) <
      value (coreShift v B z) M (scalarLayoutBy base low e K M) := by
    rw [hYM]
    simpa [value] using h.bare_shift_gain M n.gain
  have hcore (i : Agent) (hi : i ≠ M) : e i ≠ 3 :=
    fun he => hi (e.injective (he.trans heM.symm))
  have hYi (i : Agent) (hiM : i ≠ M) (hi0 : i ≠ 0) :
      scalarLayoutBy base low e K i =
        {base (e i),low (if i = 3 then 4 else globalSimplePad i)} := by
    by_cases hi3 : i = 3
    · subst i
      simp [scalarLayoutBy,K,hiM]
    · simp [scalarLayoutBy,K,hiM,hi0,hi3]
  have hgains (i : Agent) : value (coreShift v B z) i (X i) ≤
      value (coreShift v B z) i (scalarLayoutBy base low e K i) := by
    by_cases hiM : i = M
    · subst i
      exact hstrictM.le
    by_cases hi0 : i = 0
    · subst i
      have hq := hquotes 0 hM0.symm (by rw [he0]; exact hM0)
      rw [he0,h.pair_value] at hq
      rw [hY0,h.triple_value 0 M 0 1 (by decide)]
      linarith [h.double_sum_ge_free]
    rw [hYi i hiM hi0]
    by_cases hi3 : i = 3
    · subst i
      simpa only [eq_self,ite_true] using (hquotes 3 n.mate_ne.symm he3).le
    simp only [hi3,if_false]
    have his : i = 1 ∨ i = 2 := by fin_cases i <;> simp_all
    by_cases hei : e i = i
    · rw [hei,h.pair_value,h.old_simple i i his]
    · have hq := hquotes i hiM hei
      rw [h.pair_value] at hq ⊢
      linarith [h.simple_pad_shift i his]
  have hfloor (i : Agent) : coreShift v B z i (native i) ≤
      value (coreShift v B z) i (scalarLayoutBy base low e K i) := by
    by_cases hiM : i = M
    · subst i
      simp [hYM,n.mate,value]
    · exact (n.old_shifted_native_floor h i hiM).trans (hgains i)
  have hY := h.inventory.layoutBy e e.bijective K hdis
  have hload := h.inventory.layoutBy_load e e.bijective K
  apply h.maximum.no_strict_receipt hY ?_ (by omega) hgains ⟨M,hstrictM⟩
  intro i j g hg
  by_cases hj0 : j = 0
  · subst j
    rw [hY0] at hg ⊢
    exact scalar_triple_heads_from_quotes (coreShift v B z) i (base M) (low 0) (low 1)
      (h.inventory.base_ne_low M 0) (h.inventory.base_ne_low M 1)
      (h.inventory.low_ne 0 1 (by decide)) _
      (h.premium i (base M) (h.inventory.core M) (low 0) (h.inventory.low 0))
      ((hcap i 0 (Or.inl rfl)).trans (hfloor i))
      ((hcap i 1 (Or.inr rfl)).trans (hfloor i)) g hg
  have hheads : OldPaidHeads (coreShift v B z) X (scalarLayoutBy base low e K j) := by
    by_cases hjM : j = M
    · subst j
      rw [hYM]
      exact h.bare_heads 3
    · rw [hYi j hjM hj0]
      exact h.simple_heads (e j) (hcore j hjM) _
  exact (hheads i g hg).trans (hgains i)

end

end Pro22TwoClans
