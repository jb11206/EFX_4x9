import Pro22TwoClans.ScalarGlobalTurnover

/-!
Closure of the original globally intersecting three occupied-source
scalar sector.  The actual occupancy is 2+1+1+0 physical lows; all
remaining hard and weak quotes are discharged by explicit turnovers.
                                                            
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird


private theorem globalScalarRowCases (i : Agent) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

private theorem globalScalarSimple (i : Agent) (hi0 : i ≠ 0) (hi3 : i ≠ 3) :
    i = 1 ∨ i = 2 := by
  rcases globalScalarRowCases i with h0 | h1 | h2 | h3
  · exact False.elim (hi0 h0)
  · exact Or.inl h1
  · exact Or.inr h2
  · exact False.elim (hi3 h3)

private theorem globalScalarSwap300 : Equiv.swap (3 : Agent) 0 0 = 3 := by decide
private theorem globalScalarSwap301 : Equiv.swap (3 : Agent) 0 1 = 1 := by decide
private theorem globalScalarSwap302 : Equiv.swap (3 : Agent) 0 2 = 2 := by decide
private theorem globalScalarSwap303 : Equiv.swap (3 : Agent) 0 3 = 0 := by decide
private theorem globalScalarSwap010 : Equiv.swap (0 : Agent) 1 0 = 1 := by decide
private theorem globalScalarSwap011 : Equiv.swap (0 : Agent) 1 1 = 0 := by decide
private theorem globalScalarSwap012 : Equiv.swap (0 : Agent) 1 2 = 2 := by decide
private theorem globalScalarSwap013 : Equiv.swap (0 : Agent) 1 3 = 3 := by decide
private theorem globalScalarSwap020 : Equiv.swap (0 : Agent) 2 0 = 2 := by decide
private theorem globalScalarSwap021 : Equiv.swap (0 : Agent) 2 1 = 1 := by decide
private theorem globalScalarSwap022 : Equiv.swap (0 : Agent) 2 2 = 0 := by decide
private theorem globalScalarSwap023 : Equiv.swap (0 : Agent) 2 3 = 3 := by decide
private theorem globalScalarSwap310 : Equiv.swap (3 : Agent) 1 0 = 0 := by decide
private theorem globalScalarSwap311 : Equiv.swap (3 : Agent) 1 1 = 3 := by decide
private theorem globalScalarSwap312 : Equiv.swap (3 : Agent) 1 2 = 2 := by decide
private theorem globalScalarSwap313 : Equiv.swap (3 : Agent) 1 3 = 1 := by decide
private theorem globalScalarSwap320 : Equiv.swap (3 : Agent) 2 0 = 0 := by decide
private theorem globalScalarSwap321 : Equiv.swap (3 : Agent) 2 1 = 1 := by decide
private theorem globalScalarSwap322 : Equiv.swap (3 : Agent) 2 2 = 3 := by decide
private theorem globalScalarSwap323 : Equiv.swap (3 : Agent) 2 3 = 2 := by decide
private theorem globalScalarSwap100 : Equiv.swap (1 : Agent) 0 0 = 1 := by decide
private theorem globalScalarSwap101 : Equiv.swap (1 : Agent) 0 1 = 0 := by decide
private theorem globalScalarSwap102 : Equiv.swap (1 : Agent) 0 2 = 2 := by decide
private theorem globalScalarSwap103 : Equiv.swap (1 : Agent) 0 3 = 3 := by decide
private theorem globalScalarSwap200 : Equiv.swap (2 : Agent) 0 0 = 2 := by decide
private theorem globalScalarSwap201 : Equiv.swap (2 : Agent) 0 1 = 1 := by decide
private theorem globalScalarSwap202 : Equiv.swap (2 : Agent) 0 2 = 0 := by decide
private theorem globalScalarSwap203 : Equiv.swap (2 : Agent) 0 3 = 3 := by decide

attribute [local simp] globalScalarSwap300 globalScalarSwap301 globalScalarSwap302 globalScalarSwap303 globalScalarSwap010 globalScalarSwap011 globalScalarSwap012 globalScalarSwap013 globalScalarSwap020 globalScalarSwap021 globalScalarSwap022 globalScalarSwap023 globalScalarSwap310 globalScalarSwap311 globalScalarSwap312 globalScalarSwap313 globalScalarSwap320 globalScalarSwap321 globalScalarSwap322 globalScalarSwap323 globalScalarSwap100 globalScalarSwap101 globalScalarSwap102 globalScalarSwap103 globalScalarSwap200 globalScalarSwap201 globalScalarSwap202 globalScalarSwap203

section

variable {v : Valuation} {native : Agent → Good} {x y : Good}
  {B : Finset Good} {z : Agent → ℝ} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}

variable (h : GlobalThreeContext v native x y B z base low lower X)

include h

theorem GlobalThreeContext.failed_simple_incoming
    (hbad : ∀ j : Agent, j ≠ 3 →
      ¬ OldPaidHeads (coreShift v B z) X (insert (low 4) (X j)))
    (j : Agent) (hj : j = 1 ∨ j = 2) :
    ∃ i, value (coreShift v B z) i (X i) <
      value (coreShift v B z) i ({base j,low 4} : Finset Good) := by
  obtain ⟨i,hi,_⟩ := h.simple_failed_quote j hj (hbad j (by rcases hj with rfl | rfl <;> decide))
  exact ⟨i,hi⟩

/-- If the other actual native is the double's core, a failed simple
append would exhibit two physically disjoint paid pure pairs. -/
theorem GlobalThreeContext.no_double_native_with_failed_appends
    {M : Agent} (n : GlobalThreeNatives v native x y base X M 0)
    (hbad : ∀ j : Agent, j ≠ 3 →
      ¬ OldPaidHeads (coreShift v B z) X (insert (low 4) (X j))) : False := by
  classical
  by_cases hM0 : M = 0
  · subst M
    have hP := n.paid_old_simple h 1 (Or.inl rfl) (by decide) (by decide)
    have hQ := n.paid_old_simple h 2 (Or.inr rfl) (by decide) (by decide)
    apply n.no_disjoint_paid_pairs h _ _ hP hQ
    simpa using h.cross_pairs_disjoint 1 2 2 3 (by decide) (by decide)
  have hMsimple : M = 1 ∨ M = 2 := globalScalarSimple M hM0 n.mate_ne
  let U : Agent := if M = 1 then 2 else 1
  have hUsimple : U = 1 ∨ U = 2 := by rcases hMsimple with rfl | rfl <;> simp [U]
  have hUM : U ≠ M := by rcases hMsimple with rfl | rfl <;> simp [U]
  have hU0 : U ≠ 0 := by rcases hMsimple with rfl | rfl <;> simp [U]
  have hW := n.paid_old_simple h U hUsimple hUM hU0
  obtain ⟨i,hi⟩ := h.failed_simple_incoming hbad M hMsimple
  have hiM : i ≠ M := by
    intro he
    subst i
    exact (not_lt_of_ge (h.hard_quote_self M n.mate_ne)) hi
  have hP := n.paid_pair_from_quote h i M hiM n.mate_ne hM0 4 hi.le
  apply n.no_disjoint_paid_pairs h _ _ hP hW
  exact h.cross_pairs_disjoint M U 4 _ hUM.symm
    (by rcases hUsimple with hh | hh <;> rw [hh] <;> decide)

/-- In the hard case, a path with an interior double is repaired using
an actual funded A+free pair.  The alternative core for the double is
the bare predecessor's simple core, and both exposed pad heads are
strictly native-capped by that disjoint funded witness. -/
theorem GlobalThreeContext.no_hard_global_quotes
    {M k : Agent} (n : GlobalThreeNatives v native x y base X M k) (hk0 : k ≠ 0)
    (hbad : ∀ j : Agent, j ≠ 3 →
      ¬ OldPaidHeads (coreShift v B z) X (insert (low 4) (X j)))
    (hhard : ∃ i, value (coreShift v B z) i (X i) <
      value (coreShift v B z) i ({base 0,low 4} : Finset Good)) : False := by
  classical
  let D := ScalarSimpleQuote (coreShift v B z) X 3 base (low 4)
  have hincoming (j : Agent) (hj : j ≠ 3) : ∃ i, D i j := by
    by_cases hj0 : j = 0
    · subst j
      obtain ⟨i,hi⟩ := hhard
      exact ⟨i,by change (0 : Agent) ≠ 3 ∧ _; exact ⟨by decide,hi⟩⟩
    · have hjs : j = 1 ∨ j = 2 := globalScalarSimple j hj0 hj
      obtain ⟨i,hi⟩ := h.failed_simple_incoming hbad j hjs
      exact ⟨i,hj,hi⟩
  obtain ⟨e,heM,he3,hq⟩ := scalar_quote_path_permutation D M n.mate_ne h.hard_quote_acyclic hincoming
  have hquotes (i : Agent) (hiM : i ≠ M) (hei : e i ≠ i) :
      value (coreShift v B z) i (X i) <
        value (coreShift v B z) i ({base (e i),low 4} : Finset Good) := (hq i hiM hei).2
  by_cases he0 : e 0 = 0
  · exact h.no_hard_path_without_double_interior M n.mate_ne n.gain e heM he3 hquotes (Or.inl he0)
  by_cases hM0 : M = 0
  · exact h.no_hard_path_without_double_interior M n.mate_ne n.gain e heM he3 hquotes (Or.inr hM0)
  have hMsimple : M = 1 ∨ M = 2 := globalScalarSimple M hM0 n.mate_ne
  have hksimple : k = 1 ∨ k = 2 := globalScalarSimple k hk0 n.other_ne
  let Q := e.symm 0
  have heQ : e Q = 0 := e.apply_symm_apply 0
  have hQ0 : Q ≠ 0 := fun hh => he0 (hh ▸ heQ)
  have hQM : Q ≠ M := by
    intro hh
    have he' : e M = 0 := hh ▸ heQ
    exact (by decide : (3 : Agent) ≠ 0) (heM.symm.trans he')
  have hquoteQ : value (coreShift v B z) Q (X Q) <
      value (coreShift v B z) Q ({base 0,low 4} : Finset Good) := by
    simpa only [heQ] using hquotes Q hQM (by rw [heQ]; exact hQ0.symm)
  have hW := n.paid_pair_from_quote h Q 0 hQM (by decide) hk0.symm 4 hquoteQ.le
  have hkM : k ≠ M := by
    intro he
    let U : Agent := if M = 1 then 2 else 1
    have hUs : U = 1 ∨ U = 2 := by rcases hMsimple with rfl | rfl <;> simp [U]
    have hUM : U ≠ M := by rcases hMsimple with rfl | rfl <;> simp [U]
    have hUk : U ≠ k := by simpa only [he] using hUM
    have hU0 : U ≠ 0 := by rcases hUs with hh | hh <;> rw [hh] <;> decide
    have hP := n.paid_old_simple h U hUs hUM hUk
    apply n.no_disjoint_paid_pairs h _ _ hW hP
    exact h.cross_pairs_disjoint 0 U 4 _ hU0.symm
      (by rcases hUs with hh | hh <;> rw [hh] <;> decide)
  have noJ : value (coreShift v B z) 3 ({base M,low 4} : Finset Good) ≤
      value (coreShift v B z) 3 (X 3) := h.no_bare_single_mate_quote M hMsimple n.gain
  have nok : value (coreShift v B z) k ({base M,low 4} : Finset Good) ≤
      value (coreShift v B z) k (X k) := by
    by_contra! hdebt
    have hpaid : ({base M,low (globalSimplePad k)} : Finset Good) ∈
        paidSupport v native (pureGoods x y) := by
      apply n.paid_pair_from_quote h k M hkM n.mate_ne hkM.symm (globalSimplePad k)
      rw [h.pair_value] at hdebt ⊢
      linarith [h.simple_pad_shift k hksimple]
    apply n.no_disjoint_paid_pairs h _ _ hpaid hW
    exact h.cross_pairs_disjoint M 0 (globalSimplePad k) 4 hM0
      (by rcases hksimple with rfl | rfl <;> decide)
  have hquote0M : value (coreShift v B z) 0 (X 0) <
      value (coreShift v B z) 0 ({base M,low 4} : Finset Good) := by
    obtain ⟨i,hi⟩ := h.failed_simple_incoming hbad M hMsimple
    have hiM : i ≠ M := by intro he; subst i; exact (not_lt_of_ge (h.hard_quote_self M n.mate_ne)) hi
    have hi3 : i ≠ 3 := by intro he; subst i; exact (not_lt_of_ge noJ) hi
    have hik : i ≠ k := by intro he; subst i; exact (not_lt_of_ge nok) hi
    have hi0 : i = 0 := by
      rcases hMsimple with hM1 | hM2 <;> rcases hksimple with hk1 | hk2 <;>
        rcases globalScalarRowCases i with h0 | h1 | h2 | h3 <;>
        simp_all
    simpa only [hi0] using hi
  have hcap (i : Agent) (a : Fin 5) (ha : a = 0 ∨ a = 1) :
      coreShift v B z i (base M) + coreShift v B z i (low a) ≤ coreShift v B z i (native i) := by
    exact (n.paid_pair_caps h _ hW M n.mate_ne hkM.symm a
      (h.cross_pairs_disjoint M 0 a 4 hM0 (by rcases ha with rfl | rfl <;> decide)) i).le
  by_cases hJ0 : value (coreShift v B z) 3 (X 3) <
      value (coreShift v B z) 3 ({base 0,low 4} : Finset Good)
  · let f : Equiv.Perm Agent := pathPerm 3 [0,M]
    have hfM : f M = 3 := by rcases hMsimple with rfl | rfl <;> simp [f,pathPerm]
    have hf0 : f 0 = M := by rcases hMsimple with rfl | rfl <;> simp [f,pathPerm]
    have hf3 : f 3 ≠ 3 := by rcases hMsimple with rfl | rfl <;> simp [f,pathPerm]
    apply h.no_hard_double_turnover n hMsimple f hfM hf3 hf0 ?_ hcap
    intro i hiM hi
    rcases hMsimple with rfl | rfl <;> fin_cases i <;> simp_all [f,pathPerm]
  · have hq3 := hquotes 3 n.mate_ne.symm he3
    have he30 : e 3 ≠ 0 := by intro he; exact hJ0 (by simpa only [he] using hq3)
    have he3M : e 3 ≠ M := by intro he; exact (not_lt_of_ge noJ) (by simpa only [he] using hq3)
    have he3k : e 3 = k := by
      rcases hMsimple with hm | hm <;> rcases hksimple with hk | hk <;>
        rcases globalScalarRowCases (e 3) with h0 | h1 | h2 | h3 <;>
        simp_all
    have hJk : value (coreShift v B z) 3 (X 3) <
        value (coreShift v B z) 3 ({base k,low 4} : Finset Good) := by simpa only [he3k] using hq3
    have hQ3 : Q ≠ 3 := by intro he; exact hJ0 (by simpa only [he] using hquoteQ)
    have hQk : Q = k := by
      have hQsimple := globalScalarSimple Q hQ0 hQ3
      rcases hMsimple with hm | hm <;> rcases hksimple with hk | hk <;>
        rcases hQsimple with hq | hq <;> simp_all
    have hkquote : value (coreShift v B z) k (X k) <
        value (coreShift v B z) k ({base 0,low 4} : Finset Good) := by simpa only [hQk] using hquoteQ
    let f : Equiv.Perm Agent := pathPerm 3 [k,0,M]
    have hfM : f M = 3 := by
      rcases hMsimple with rfl | rfl <;> rcases hksimple with rfl | rfl <;> simp_all [f,pathPerm]
    have hf0 : f 0 = M := by
      rcases hMsimple with rfl | rfl <;> rcases hksimple with rfl | rfl <;> simp_all [f,pathPerm]
    have hf3 : f 3 ≠ 3 := by
      rcases hMsimple with rfl | rfl <;> rcases hksimple with rfl | rfl <;> simp_all [f,pathPerm]
    apply h.no_hard_double_turnover n hMsimple f hfM hf3 hf0 ?_ hcap
    intro i hiM hi
    rcases hMsimple with rfl | rfl <;> rcases hksimple with rfl | rfl <;>
      fin_cases i <;> simp_all [f,pathPerm]

/-- A real funded pure pair pays the one new weak-turnover invoice.
The witness is selected from the actual path quote or an actual old
simple packet, according to the native core and final bare recipient. -/
theorem GlobalThreeContext.weak_predecessor_native_cap
    {M k : Agent} (n : GlobalThreeNatives v native x y base X M k) (hk0 : k ≠ 0)
    (e : Equiv.Perm Agent) (heM : e M = 3) (he3 : e 3 ≠ 3)
    (Q : Agent) (hQ : Q = 1 ∨ Q = 2) (heQ : e Q = 0)
    (hquotes : ∀ i, i ≠ M → e i ≠ i → GlobalWeakQuote (coreShift v B z) X base low i (e i)) :
    ∀ i, coreShift v B z i (base 0) + coreShift v B z i (low (globalSimplePad Q)) ≤
      coreShift v B z i (native i) := by
  classical
  have hQ0 : Q ≠ 0 := by rcases hQ with rfl | rfl <;> decide
  have hQ3 : Q ≠ 3 := by rcases hQ with rfl | rfl <;> decide
  have hQM : Q ≠ M := by
    intro hh
    have he' : e M = 0 := hh ▸ heQ
    exact (by decide : (3 : Agent) ≠ 0) (heM.symm.trans he')
  have hksimple : k = 1 ∨ k = 2 := globalScalarSimple k hk0 n.other_ne
  have hpad4 : globalSimplePad Q ≠ (4 : Fin 5) := by rcases hQ with rfl | rfl <;> decide
  have witness : ∃ W, W ∈ paidSupport v native (pureGoods x y) ∧
      Disjoint ({base 0,low (globalSimplePad Q)} : Finset Good) W := by
    by_cases hM0 : M = 0
    · by_cases hQk : Q = k
      · let U : Agent := if Q = 1 then 2 else 1
        have hUs : U = 1 ∨ U = 2 := by rcases hQ with rfl | rfl <;> simp [U]
        have hU0 : U ≠ 0 := by rcases hUs with hh | hh <;> rw [hh] <;> decide
        have hUQ : U ≠ Q := by rcases hQ with rfl | rfl <;> simp [U]
        have hUM : U ≠ M := by simpa only [hM0] using hU0
        have hUk : U ≠ k := by simpa only [← hQk] using hUQ
        have hW := n.paid_old_simple h U hUs hUM hUk
        refine ⟨_,hW,?_⟩
        apply h.cross_pairs_disjoint 0 U (globalSimplePad Q) _ hU0.symm
        rcases hQ with rfl | rfl <;> simp [U,globalSimplePad]
      · let P := e.symm Q
        have heP : e P = Q := e.apply_symm_apply Q
        have hPM : P ≠ M := by
          intro hh
          have he' : e M = Q := hh ▸ heP
          exact hQ3 (he'.symm.trans heM)
        have hPQ : P ≠ Q := by
          intro hh
          have he' : e Q = Q := hh ▸ heP
          exact hQ0 (he'.symm.trans heQ)
        have hq := (hquotes P hPM (by rw [heP]; exact hPQ.symm)).2
        simp only [heP,hQ0,if_false] at hq
        have hW := n.paid_pair_from_quote h P Q hPM hQ3 hQk 4 hq.le
        exact ⟨_,hW,h.cross_pairs_disjoint 0 Q (globalSimplePad Q) 4 hQ0.symm hpad4⟩
    · have hMsimple : M = 1 ∨ M = 2 := globalScalarSimple M hM0 n.mate_ne
      have noJ := h.no_bare_single_mate_quote M hMsimple n.gain
      have he30 : e 3 ≠ 0 := fun he => hQ3 (e.injective (heQ.trans he.symm))
      have hq3 := (hquotes 3 n.mate_ne.symm he3).2
      simp only [he30,if_false] at hq3
      have he3M : e 3 ≠ M := by intro he; exact (not_lt_of_ge noJ) (by simpa only [he] using hq3)
      have he3Q : e 3 = Q := by
        rcases hMsimple with hm | hm <;> rcases hQ with hq | hq <;>
          rcases globalScalarRowCases (e 3) with h0 | h1 | h2 | h3 <;> simp_all
      have he00 : e 0 ≠ 0 := fun he => hQ0 (e.injective (heQ.trans he.symm))
      have he03 : e 0 ≠ 3 := fun he => hM0 (e.injective (heM.trans he.symm))
      have he0Q : e 0 ≠ Q := fun he => (by decide : (0 : Agent) ≠ 3) (e.injective (he.trans he3Q.symm))
      have he0M : e 0 = M := by
        rcases hMsimple with hm | hm <;> rcases hQ with hq | hq <;>
          rcases globalScalarRowCases (e 0) with h0 | h1 | h2 | h3 <;> simp_all
      have hkcases : k = Q ∨ k = M := by
        rcases hMsimple with hm | hm <;> rcases hQ with hq | hq <;>
          rcases hksimple with hk | hk <;> simp_all
      rcases hkcases with hkQ | hkM
      · have hq0 := (hquotes 0 (Ne.symm hM0) he00).2
        simp only [he0M,hM0,if_false] at hq0
        have hMk : M ≠ k := by simpa only [hkQ] using hQM.symm
        have hW := n.paid_pair_from_quote h 0 M (Ne.symm hM0) n.mate_ne hMk 4 hq0.le
        exact ⟨_,hW,h.cross_pairs_disjoint 0 M (globalSimplePad Q) 4 (Ne.symm hM0) hpad4⟩
      · have hQk : Q ≠ k := by simpa only [hkM] using hQM
        have hq : value (coreShift v B z) 3 (X 3) <
            value (coreShift v B z) 3 ({base Q,low 4} : Finset Good) := by simpa only [he3Q] using hq3
        have hW := n.paid_pair_from_quote h 3 Q n.mate_ne.symm hQ3 hQk 4 hq.le
        exact ⟨_,hW,h.cross_pairs_disjoint 0 Q (globalSimplePad Q) 4 hQ0.symm hpad4⟩
  obtain ⟨W,hW,hd⟩ := witness
  intro i
  exact (n.paid_pair_caps h W hW 0 (by decide) hk0.symm (globalSimplePad Q) hd i).le

theorem GlobalThreeContext.no_weak_global_quotes
    {M k : Agent} (n : GlobalThreeNatives v native x y base X M k) (hk0 : k ≠ 0)
    (hbad : ∀ j : Agent, j ≠ 3 →
      ¬ OldPaidHeads (coreShift v B z) X (insert (low 4) (X j)))
    (hweak : ∀ i, value (coreShift v B z) i ({base 0,low 4} : Finset Good) ≤
      value (coreShift v B z) i (X i)) : False := by
  classical
  let D := GlobalWeakQuote (coreShift v B z) X base low
  have hincoming (j : Agent) (hj : j ≠ 3) : ∃ i, D i j := by
    by_cases hj0 : j = 0
    · subst j
      obtain ⟨i,a,ha,hi⟩ := h.double_failed_weak_quote hweak (hbad 0 (by decide))
      refine ⟨i,by decide,?_⟩
      simp only [eq_self,ite_true]
      exact ⟨a,ha,hi⟩
    · have hjs : j = 1 ∨ j = 2 := globalScalarSimple j hj0 hj
      obtain ⟨i,hi⟩ := h.failed_simple_incoming hbad j hjs
      refine ⟨i,hj,?_⟩
      simpa only [hj0,if_false] using hi
  obtain ⟨e,heM,he3,hquotes⟩ := scalar_quote_path_permutation D M n.mate_ne
    (h.weak_quote_acyclic hweak) hincoming
  by_cases he0 : e 0 = 0
  · apply h.no_hard_path_without_double_interior M n.mate_ne n.gain e heM he3 ?_ (Or.inl he0)
    intro i hiM hei
    have hne : e i ≠ 0 := by
      intro hh
      have hi0 : i = 0 := e.injective (hh.trans he0.symm)
      exact hei (by simpa only [hi0] using he0)
    have hq := (hquotes i hiM hei).2
    simpa only [hne,if_false] using hq
  let Q := e.symm 0
  have heQ : e Q = 0 := e.apply_symm_apply 0
  have hQ0 : Q ≠ 0 := fun hh => he0 (hh ▸ heQ)
  by_cases hQ3 : Q = 3
  · have he30 : e 3 = 0 := by simpa only [hQ3] using heQ
    exact h.no_weak_direct_double M n.mate_ne n.gain hweak e heM he30 hquotes
  · have hQs : Q = 1 ∨ Q = 2 := globalScalarSimple Q hQ0 hQ3
    exact h.no_weak_simple_predecessor n hweak e heM he3 Q hQs heQ hquotes
      (h.weak_predecessor_native_cap n hk0 e heM he3 Q hQs heQ hquotes)

/-- Full normalized three-source closure in the original globally
intersecting paid-support sector. No unfinished completion parameter is
used: every hard/weak quote path is paid and physically executed above. -/
theorem GlobalThreeContext.complete :
    ∃ Y, Complete Y ∧ LiteralEFX (coreShift v B z) Y ∧ oneCore B Y := by
  classical
  by_cases happend : ∃ j : Agent, j ≠ 3 ∧
      OldPaidHeads (coreShift v B z) X (insert (low 4) (X j))
  · obtain ⟨j,_,hj⟩ := happend
    exact h.append_complete j hj
  have hbad (j : Agent) (hj : j ≠ 3) :
      ¬ OldPaidHeads (coreShift v B z) X (insert (low 4) (X j)) := by
    intro hh
    exact happend ⟨j,hj,hh⟩
  obtain ⟨M,k,n⟩ := h.native_geometry
  have hk0 : k ≠ 0 := by
    intro he
    subst k
    exact h.no_double_native_with_failed_appends n hbad
  by_cases hhard : ∃ i, value (coreShift v B z) i (X i) <
      value (coreShift v B z) i ({base 0,low 4} : Finset Good)
  · exact False.elim (h.no_hard_global_quotes n hk0 hbad hhard)
  · have hweak (i : Agent) : value (coreShift v B z) i ({base 0,low 4} : Finset Good) ≤
        value (coreShift v B z) i (X i) := le_of_not_gt (fun hi => hhard ⟨i,hi⟩)
    exact False.elim (h.no_weak_global_quotes n hk0 hbad hweak)

end

end Pro22TwoClans
