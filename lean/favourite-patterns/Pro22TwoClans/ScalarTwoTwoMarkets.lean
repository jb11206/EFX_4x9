import Pro22TwoClans.ScalarTwoTwoPackets

/-!
# Actual paired-spend markets for two active doubles

Every displaced winner receives the physical padded bare-core packet.
The asymmetric switch keeps the left owner fixed when its prospective
bare receipt would fail the C offmark head.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

namespace ScalarTwoTwo

theorem head_mono {w : Valuation} {i : Agent} {P : Finset Good} {a b : ℝ}
    (h : HeadBound w i P a) (hab : a ≤ b) : HeadBound w i P b :=
  fun g hg => (h g hg).trans hab

theorem head_self (w : Valuation) (hn : Nonnegative w) (i : Agent) (P : Finset Good) :
    HeadBound w i P (value w i P) :=
  fun g hg => value_erase_le w hn i P g hg

theorem complete_permute {X : Agent → Finset Good}
    (h : Complete X) (e : Equiv.Perm Agent) : Complete (fun i => X (e i)) := by
  intro g
  obtain ⟨i,hi,hu⟩ := h g
  refine ⟨e.symm i,by simpa using hi,?_⟩
  intro j hj
  have hh : e j = i := hu (e j) hj
  have he := congrArg e.symm hh
  simpa using he

theorem four_heads (w : Valuation) (hn : Nonnegative w)
    (P R Q : Finset Good) (F : Good)
    (hP : ∀ i, HeadBound w i P (value w i (![P,{F},R,Q] i)))
    (hR : ∀ i, HeadBound w i R (value w i (![P,{F},R,Q] i)))
    (hQ : ∀ i, HeadBound w i Q (value w i (![P,{F},R,Q] i))) :
    LiteralEFX w ![P,{F},R,Q] := by
  intro i j g hg
  fin_cases j
  · exact hP i g hg
  · have he : g = F := by simpa using hg
    subst g
    simpa [value] using value_nonnegative w hn i (![P,{F},R,Q] i)
  · exact hR i g hg
  · exact hQ i g hg

/-- Row 2 takes its greater whole active packet if the padded currency
packet fails a head.  The corresponding winner takes that actual padded
packet and retains all small-head budgets from its currency price. -/
theorem paired_spend_complete
    (w : Valuation) (hn : Nonnegative w) (B : Finset Good)
    (P Q R : Finset Good) (F : Good) (rho : Agent → ℝ)
    (hc : Complete (![P,{F},R,Q] : Agent → Finset Good))
    (ho : oneCore B (![P,{F},R,Q] : Agent → Finset Good))
    (hR : ∀ i, HeadBound w i R (rho i))
    (hRfloor : ∀ i, rho i ≤ value w i R)
    (h0P : HeadBound w 0 P (rho 0)) (h0Q : HeadBound w 0 Q (rho 0))
    (h3P : HeadBound w 3 P (rho 3)) (h3Q : HeadBound w 3 Q (rho 3))
    (h1P : HeadBound w 1 P (w 1 F)) (h1Q : HeadBound w 1 Q (w 1 F))
    (h10 : rho 1 ≤ w 1 F)
    (h00 : rho 0 ≤ value w 0 P) (h30 : rho 3 ≤ value w 3 Q) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  classical
  by_cases h2 : HeadBound w 2 P (value w 2 R) ∧ HeadBound w 2 Q (value w 2 R)
  · refine ⟨![P,{F},R,Q],hc,?_,ho⟩
    apply four_heads w hn P R Q F
    · intro i; fin_cases i
      · exact head_self w hn 0 P
      · simpa [value] using h1P
      · exact h2.1
      · exact head_mono h3P h30
    · intro i; fin_cases i
      · exact head_mono (hR 0) h00
      · simpa [value] using head_mono (hR 1) h10
      · exact head_self w hn 2 R
      · exact head_mono (hR 3) h30
    · intro i; fin_cases i
      · exact head_mono h0Q h00
      · simpa [value] using h1Q
      · exact h2.2
      · exact head_self w hn 3 Q
  have hwhole : value w 2 R < max (value w 2 P) (value w 2 Q) := by
    by_contra! hb
    apply h2
    exact ⟨head_mono (head_self w hn 2 P) ((le_max_left _ _).trans hb),
      head_mono (head_self w hn 2 Q) ((le_max_right _ _).trans hb)⟩
  by_cases hpq : value w 2 Q ≤ value w 2 P
  · have hPR : value w 2 R < value w 2 P := by simpa [max_eq_left hpq] using hwhole
    let e : Equiv.Perm Agent := Equiv.swap 0 2
    have heq : (fun i => (![P,{F},R,Q] : Agent → Finset Good) (e i)) =
        (![R,{F},P,Q] : Agent → Finset Good) := by funext i; fin_cases i <;> simp (disch := decide) [e,Equiv.swap_apply_def]
    have hcomp : Complete (![R,{F},P,Q] : Agent → Finset Good) := by
      rw [← heq]
      exact complete_permute hc e
    have hcore : oneCore B (![R,{F},P,Q] : Agent → Finset Good) := by
      intro i
      fin_cases i <;> first | exact ho 2 | exact ho 1 | exact ho 0 | exact ho 3
    refine ⟨![R,{F},P,Q],hcomp,?_,hcore⟩
    apply four_heads w hn R P Q F
    · intro i; fin_cases i
      · exact head_self w hn 0 R
      · simpa [value] using head_mono (hR 1) h10
      · exact head_mono (hR 2) ((hRfloor 2).trans hPR.le)
      · exact head_mono (hR 3) h30
    · intro i; fin_cases i
      · exact head_mono h0P (hRfloor 0)
      · simpa [value] using h1P
      · exact head_self w hn 2 P
      · exact head_mono h3P h30
    · intro i; fin_cases i
      · exact head_mono h0Q (hRfloor 0)
      · simpa [value] using h1Q
      · exact head_mono (head_self w hn 2 Q) hpq
      · exact head_self w hn 3 Q
  · have hPQ : value w 2 P ≤ value w 2 Q := (lt_of_not_ge hpq).le
    have hQR : value w 2 R < value w 2 Q := by simpa [max_eq_right hPQ] using hwhole
    let e : Equiv.Perm Agent := Equiv.swap 2 3
    have heq : (fun i => (![P,{F},R,Q] : Agent → Finset Good) (e i)) =
        (![P,{F},Q,R] : Agent → Finset Good) := by funext i; fin_cases i <;> simp (disch := decide) [e,Equiv.swap_apply_def]
    have hcomp : Complete (![P,{F},Q,R] : Agent → Finset Good) := by
      rw [← heq]
      exact complete_permute hc e
    have hcore : oneCore B (![P,{F},Q,R] : Agent → Finset Good) := by
      intro i
      fin_cases i <;> first | exact ho 0 | exact ho 1 | exact ho 3 | exact ho 2
    refine ⟨![P,{F},Q,R],hcomp,?_,hcore⟩
    apply four_heads w hn P Q R F
    · intro i; fin_cases i
      · exact head_self w hn 0 P
      · simpa [value] using h1P
      · exact head_mono (head_self w hn 2 P) hPQ
      · exact head_mono h3P (hRfloor 3)
    · intro i; fin_cases i
      · exact head_mono h0Q h00
      · simpa [value] using h1Q
      · exact head_self w hn 2 Q
      · exact head_mono h3Q (hRfloor 3)
    · intro i; fin_cases i
      · exact head_mono (hR 0) h00
      · simpa [value] using head_mono (hR 1) h10
      · exact head_mono (hR 2) ((hRfloor 2).trans hQR.le)
      · exact head_self w hn 3 R

/-- Keep row 0 on P.  An unpaid head at row 2 is paid by Q, so only
the right winner moves to the padded currency packet. -/
theorem paired_spend_keep_left
    (w : Valuation) (hn : Nonnegative w) (B : Finset Good)
    (P Q R : Finset Good) (F : Good) (rho : Agent → ℝ)
    (hc : Complete (![P,{F},R,Q] : Agent → Finset Good))
    (ho : oneCore B (![P,{F},R,Q] : Agent → Finset Good))
    (hR : ∀ i, HeadBound w i R (rho i))
    (hRfloor : ∀ i, rho i ≤ value w i R)
    (h0Q : HeadBound w 0 Q (value w 0 P))
    (h3P : HeadBound w 3 P (rho 3)) (h3Q : HeadBound w 3 Q (rho 3))
    (h1P : HeadBound w 1 P (w 1 F)) (h1Q : HeadBound w 1 Q (w 1 F))
    (h10 : rho 1 ≤ w 1 F)
    (h00 : rho 0 ≤ value w 0 P) (h30 : rho 3 ≤ value w 3 Q)
    (h2P : HeadBound w 2 P (value w 2 Q)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  classical
  by_cases h2 : HeadBound w 2 P (value w 2 R) ∧ HeadBound w 2 Q (value w 2 R)
  · refine ⟨![P,{F},R,Q],hc,?_,ho⟩
    apply four_heads w hn P R Q F
    · intro i; fin_cases i
      · exact head_self w hn 0 P
      · simpa [value] using h1P
      · exact h2.1
      · exact head_mono h3P h30
    · intro i; fin_cases i
      · exact head_mono (hR 0) h00
      · simpa [value] using head_mono (hR 1) h10
      · exact head_self w hn 2 R
      · exact head_mono (hR 3) h30
    · intro i; fin_cases i
      · exact h0Q
      · simpa [value] using h1Q
      · exact h2.2
      · exact head_self w hn 3 Q
  have hQR : value w 2 R < value w 2 Q := by
    by_contra! hb
    exact h2 ⟨head_mono h2P hb,head_mono (head_self w hn 2 Q) hb⟩
  let e : Equiv.Perm Agent := Equiv.swap 2 3
  have heq : (fun i => (![P,{F},R,Q] : Agent → Finset Good) (e i)) =
      (![P,{F},Q,R] : Agent → Finset Good) := by funext i; fin_cases i <;> simp (disch := decide) [e,Equiv.swap_apply_def]
  have hcomp : Complete (![P,{F},Q,R] : Agent → Finset Good) := by
    rw [← heq]
    exact complete_permute hc e
  have hcore : oneCore B (![P,{F},Q,R] : Agent → Finset Good) := by
    intro i
    fin_cases i <;> first | exact ho 0 | exact ho 1 | exact ho 3 | exact ho 2
  refine ⟨![P,{F},Q,R],hcomp,?_,hcore⟩
  apply four_heads w hn P Q R F
  · intro i; fin_cases i
    · exact head_self w hn 0 P
    · simpa [value] using h1P
    · exact h2P
    · exact head_mono h3P (hRfloor 3)
  · intro i; fin_cases i
    · exact h0Q
    · simpa [value] using h1Q
    · exact head_self w hn 2 Q
    · exact head_mono h3Q (hRfloor 3)
  · intro i; fin_cases i
    · exact head_mono (hR 0) h00
    · simpa [value] using head_mono (hR 1) h10
    · exact head_mono (hR 2) ((hRfloor 2).trans hQR.le)
    · exact head_self w hn 3 R

end ScalarTwoTwo

end Pro22TwoClans
