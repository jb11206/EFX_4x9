import Pro22TwoClans.ScalarThreeOneSolePaidJIncompatibleTurnoverAstra

/-! The remaining F veto uses the actual G+rho receipt of its observer,
and leaves F physically bare at the other right row. -/

set_option maxHeartbeats 1600000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

theorem SolePaidJIncompatibleContext.complete_F_veto
    {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : SolePaidJIncompatibleContext w B base low lower X)
    (u : Agent) (hu : u = 1 ∨ u = 2)
    (rho : Fin 5) (hr : rho = 2 ∨ rho = 4)
    (hV : w u (base 2) < price w base low u 3 {rho}) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let sigma : Fin 5 := if rho = 2 then 4 else 2
  let D : Finset (Fin 5) := {1,sigma}
  let U : Finset (Fin 5) := {3,0}
  let e : Agent → Agent := if u = 1 then ![1,3,2,0] else ![1,2,3,0]
  let K : Agent → Finset (Fin 5) := if u = 1 then
    ![D,{rho},∅,U] else ![D,∅,{rho},U]
  have he : Function.Bijective e := by rcases hu with rfl | rfl <;> decide
  have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by
    rcases hu with rfl | rfl <;> rcases hr with rfl | rfl <;> decide
  have hc : (∑ i : Agent, (K i).card) = 5 := by
    rcases hu with rfl | rfl <;> rcases hr with rfl | rfl <;> decide
  have hσ : sigma = 2 ∨ sigma = 4 := by rcases hr with rfl|rfl <;> decide
  have hσ1 : (1 : Fin 5) ≠ sigma := by rcases hσ with heσ|heσ <;> simp [heσ]
  have hDc : D.card = 2 := by simp [D,Finset.card_insert_of_notMem,hσ1]
  have he0 : e 0 = 1 := by rcases hu with rfl|rfl <;> rfl
  have hK0 : K 0 = D := by rcases hu with rfl|rfl <;> rfl
  have he3 : e 3 = 0 := by rcases hu with rfl|rfl <;> rfl
  have hK3 : K 3 = U := by rcases hu with rfl|rfl <;> rfl
  have heu : e u = 3 := by rcases hu with rfl|rfl <;> rfl
  have hKu : K u = {rho} := by rcases hu with rfl|rfl <;> rfl
  have other (j : Agent) (hj0 : j ≠ 0) (hj3 : j ≠ 3) (hju : j ≠ u) :
      e j = 2 ∧ K j = ∅ := by
    rcases hu with rfl|rfl <;> fin_cases j <;> simp_all [e,K]
  have oldJ : value w 3 (X 3) = w 3 (base 3) := by simp [h.old.old_price,threeOneTails,price]
  have jgain : value w 3 (X 3) ≤ price w base low 3 0 U := by
    rw [oldJ]; exact h.j.offender_J.le
  have Sraw : w 0 (base 3) ≤ price w base low 0 1 D :=
    h.fails.le.trans (h.old.price_mono 0 1 (by simp [D]))
  have gainS := h.j.sole.nh.disjoint.S_gain.le.trans Sraw
  have gainF (i : Agent) (hi : i = 1 ∨ i = 2) : value w i (X i) ≤ w i (base 2) := by
    rcases hi with rfl|rfl
    · exact h.j.sole.nh.disjoint.T_gain.le
    · simp [h.old.old_price,threeOneTails,price]
  have rawG_old (i : Agent) (hi : i = 1 ∨ i = 2) : w i (base 3) ≤ value w i (X i) := by
    have p := h.j.sole.nh.disjoint.old_budget i 3 (by rcases hi with rfl|rfl <;> decide)
    simpa [h.old.old_price,threeOneTails,price] using p
  have gainRight (i : Agent) (hi : i = 1 ∨ i = 2) :
      value w i (X i) ≤ price w base low i (e i) (K i) := by
    by_cases hiu : i = u
    · subst i
      rw [heu,hKu]
      exact (gainF u hu).trans hV.le
    have hn := other i (by rcases hi with rfl|rfl <;> decide)
      (by rcases hi with rfl|rfl <;> decide) hiu
    simpa [hn.1,hn.2,price] using gainF i hi
  have headC (i : Agent) (a : Fin 5) (ha : a ∈ U) :
      price w base low i 0 (U.erase a) ≤ value w i (X i) := by
    rcases (show a = 3 ∨ a = 0 by simpa [U] using ha) with rfl|rfl
    · exact h.old.source_subpacket i 0 (Or.inl rfl) {0} (by decide)
    · exact h.j.sole.plain_C i
  have Dsingle (i : Agent) (hi : i ≠ 0) (a : Fin 5) (ha : a = 1 ∨ a = 2 ∨ a = 4) :
      price w base low i 1 {a} ≤ value w i (X i) := by
    by_cases h4 : a = 4
    · subst a; exact h.j.sole.sole_D i hi
    have h12 : a = 1 ∨ a = 2 := ha.elim Or.inl (fun hh => hh.elim Or.inr (fun hh => False.elim (h4 hh)))
    by_cases hi3 : i = 3
    · subst i
      rw [oldJ]
      exact h.j.D_remainder_J a h12
    exact h.j.D_remainder_right a h12 i (by fin_cases i <;> simp_all)
  have headD (i : Agent) (hi : i ≠ 0) (a : Fin 5) (ha : a ∈ D) :
      price w base low i 1 (D.erase a) ≤ value w i (X i) := by
    have hcard : (D.erase a).card = 1 := by rw [Finset.card_erase_of_mem ha,hDc]
    obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hcard
    have hbm : b ∈ D := Finset.mem_of_mem_erase (by rw [hb]; simp)
    have hbn : b = 1 ∨ b = sigma := by simpa [D] using hbm
    rw [hb]
    apply Dsingle i hi b
    rcases hbn with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr hσ
  apply h.j.finish_layout e he K hd hc
  intro i j hij a ha
  by_cases hj0 : j = 0
  · subst j
    rw [he0,hK0]
    rw [hK0] at ha
    by_cases hi3 : i = 3
    · subst i
      rw [he3,hK3]
      exact (headD 3 (by decide) a ha).trans jgain
    exact (headD i hij a ha).trans (gainRight i (by fin_cases i <;> simp_all))
  by_cases hj3 : j = 3
  · subst j
    rw [he3,hK3]
    rw [hK3] at ha
    by_cases hi0 : i = 0
    · subst i
      rw [he0,hK0]
      exact (headC 0 a ha).trans gainS
    exact (headC i a ha).trans (gainRight i (by fin_cases i <;> simp_all))
  by_cases hju : j = u
  · subst j
    rw [heu,hKu]
    rw [hKu] at ha
    have ha' := Finset.mem_singleton.mp ha
    subst a
    rw [Finset.erase_singleton]
    have hpay : w i (base 3) ≤ price w base low i (e i) (K i) := by
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp_all) with h0|h1|h2|h3
      · subst i; rw [he0,hK0]; exact Sraw
      · subst i; exact (rawG_old 1 (Or.inl rfl)).trans (gainRight 1 (Or.inl rfl))
      · subst i; exact (rawG_old 2 (Or.inr rfl)).trans (gainRight 2 (Or.inr rfl))
      · subst i; rw [he3,hK3,← oldJ]; exact jgain
    simpa [price] using hpay
  rw [(other j hj0 hj3 hju).2] at ha
  exact False.elim (by simpa using ha)

end Pro22TwoClans
