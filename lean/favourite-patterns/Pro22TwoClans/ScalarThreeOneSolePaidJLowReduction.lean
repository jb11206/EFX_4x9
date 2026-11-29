import Pro22TwoClans.ScalarThreeOneSolePaidJLowBasicAstra
/-! Exact reduced context for the compatible-low final consumer.
Only the actually needed J quote is imported by its endpoint. -/
set_option maxHeartbeats 1800000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo
section
variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : SolePaidJLowPrices w B base low lower X)
include h
theorem SolePaidJLowPrices.split_constraints
    (hno : ¬ ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y) :
    price w base low 0 3 {2} < price w base low 0 1 {4} ∧
      ∀ r, r = 1 ∨ r = 2 →
        price w base low r 0 {3,0} < price w base low r 1 {4,1} ∧
        price w base low r 3 {2} < price w base low r 1 {4,1} := by
  have pair (r : Agent) (hr : r = 1 ∨ r = 2) :
      price w base low r 0 {3,0} < price w base low r 1 {4,1} ∧
      price w base low r 3 {2} < price w base low r 1 {4,1} := by
    have hk : ¬ (price w base low r 1 {4} ≤ price w base low r 3 {2} ∧
        price w base low r 1 {1} ≤ price w base low r 3 {2} ∧
        price w base low r 0 {3} ≤ price w base low r 3 {2} ∧
        price w base low r 0 {0} ≤ price w base low r 3 {2}) := by
      rintro ⟨he,hd,hp,ha⟩
      exact hno (h.split_K_complete r hr he hd hp ha)
    have n0 := h.ctx.old.nonnegative r (low 0)
    have n1 := h.ctx.old.nonnegative r (low 1)
    have n2 := h.ctx.old.nonnegative r (low 2)
    have n3 := h.ctx.old.nonnegative r (low 3)
    have n4 := h.ctx.old.nonnegative r (low 4)
    have hu : price w base low r 0 {3,0} < price w base low r 1 {4,1} := by
      by_contra! hu
      have hg : w r (base 3) ≤ price w base low r 0 {3,0} := by
        by_contra! hg
        apply hk
        simp [price] at hu hg ⊢
        exact ⟨by linarith,by linarith,by linarith,by linarith⟩
      exact hno (h.split_U_complete r hr hu hg)
    have hb : price w base low r 3 {2} < price w base low r 1 {4,1} := by
      by_contra! hb
      apply hk
      simp [price] at hu hb ⊢
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
    exact ⟨hu,hb⟩
  refine ⟨?_,pair⟩
  by_contra! hs
  have hp := pair 2 (Or.inr rfl)
  have hn := h.ctx.old.nonnegative 2 (low 2)
  have hg : w 2 (base 3) ≤ price w base low 2 1 {4,1} := by
    have hh := hp.2
    simp [price] at hh ⊢
    linarith
  exact hno (h.split_B_complete 2 (Or.inr rfl) hp.1.le hg hs)

theorem SolePaidJLowPrices.F_single_caps
    (hno : ¬ ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y) :
    (∀ r, r = 1 ∨ r = 2 → price w base low r 3 {1} ≤ w r (base 2)) ∧
    (∀ r, r = 1 ∨ r = 2 → price w base low r 3 {2} ≤ w r (base 2)) := by
  constructor
  · intro r hr
    by_contra! hh
    exact hno (h.spend_F_one_complete r hr hh)
  · intro r hr
    by_contra! hh
    apply hno
    apply h.swap_remainders.spend_F_one_complete r hr
    simpa [price,Equiv.swap_apply_def] using hh

theorem SolePaidJLowPrices.J_wants_G_single
    (hno : ¬ ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y) :
    ∃ a ∈ ({1,2} : Finset (Fin 5)),
      price w base low 3 0 {3,0} < price w base low 3 3 {a} := by
  classical
  by_contra! hn
  have hj1 := hn 1 (by decide)
  have hj2 := hn 2 (by decide)
  have hs2 := (h.split_constraints hno).1
  have hs1 : price w base low 0 3 {1} < price w base low 0 1 {4} := by
    simpa [price,Equiv.swap_apply_def] using (h.swap_remainders.split_constraints hno).1
  obtain ⟨hf1,hf2⟩ := h.F_single_caps hno
  have bad : ¬ (w 2 (base 1) ≤ price w base low 2 3 {1,2} ∧
      price w base low 2 0 {3} ≤ price w base low 2 3 {1,2} ∧
      price w base low 2 0 {0} ≤ price w base low 2 3 {1,2}) := by
    rintro ⟨hd,hp,ha⟩
    exact hno (h.G_double_complete 2 (Or.inr rfl) hs1.le hs2.le hj1 hj2 hf1 hf2 hd hp ha)
  have n0 := h.ctx.old.nonnegative 2 (low 0)
  have n3 := h.ctx.old.nonnegative 2 (low 3)
  have n4 := h.ctx.old.nonnegative 2 (low 4)
  by_cases hu : price w base low 2 0 {3,0} ≤ price w base low 2 1 {4}
  · have hx : price w base low 2 3 {1,2} ≤ price w base low 2 1 {4} := by
      by_contra! hx
      apply bad
      simp [price] at hu hx ⊢
      exact ⟨by linarith,by linarith,by linarith⟩
    exact hno (h.G_double_E_complete 2 (Or.inr rfl) hs1.le hs2.le hj1 hj2 hf1 hf2 hu hx)
  · have he := (lt_of_not_ge hu).le
    have hx : price w base low 2 3 {1,2} ≤ price w base low 2 0 {3,0} := by
      by_contra! hx
      apply bad
      simp [price] at he hx ⊢
      exact ⟨by linarith,by linarith,by linarith⟩
    exact hno (h.G_double_U_complete 2 (Or.inr rfl) hs1.le hs2.le hj1 hj2 hf1 hf2 he hx)

end
end Pro22TwoClans
