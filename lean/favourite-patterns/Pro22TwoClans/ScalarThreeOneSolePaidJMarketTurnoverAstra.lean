import Pro22TwoClans.ScalarThreeOneSolePaidJSetup

/-! A literal three-packet market with one fixed bare row. The chooser
keeps packet 2 if paid; otherwise its maximum of packets 0 and 3
releases the actual packet 2 to the appropriate safe alternate buyer. -/

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

def SolePaidReceiptSafe (w : Valuation) (base : Agent → Good) (low : Fin 5 → Good)
    (e : Agent → Agent) (K : Agent → Finset (Fin 5)) (i r : Agent) : Prop :=
  ∀ j k, k ∈ K j → price w base low i (e j) ((K j).erase k) ≤
    price w base low i (e r) (K r)

theorem SolePaidJContext.finish_permuted_astra
    {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : SolePaidJContext w B base low lower X)
    (e : Agent → Agent) (he : Function.Bijective e) (K : Agent → Finset (Fin 5))
    (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hs : (∑ i : Agent, (K i).card) = 5)
    (σ : Equiv.Perm Agent)
    (hp : ∀ i, SolePaidReceiptSafe w base low e K i (σ i)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  refine h.finish_layout (e ∘ σ) (he.comp σ.bijective) (K ∘ σ) ?_ ?_ ?_
  · intro i j hij
    exact hd (σ i) (σ j) (fun heq => hij (σ.injective heq))
  · change (∑ i : Agent, (K (σ i)).card) = 5
    exact (Equiv.sum_comp σ (fun i => (K i).card)).trans hs
  · intro i j _ k hk
    exact hp i (σ j) k hk

theorem SolePaidJContext.three_packet_turnover_astra
    {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    {lower : Agent → ℝ} {X : Agent → Finset Good}
    (h : SolePaidJContext w B base low lower X)
    (e : Agent → Agent) (he : Function.Bijective e) (K : Agent → Finset (Fin 5))
    (hd : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hs : (∑ i : Agent, (K i).card) = 5)
    (hK1 : K 1 = ∅)
    (h00 : SolePaidReceiptSafe w base low e K 0 0)
    (h02 : SolePaidReceiptSafe w base low e K 0 2)
    (h11 : SolePaidReceiptSafe w base low e K 1 1)
    (h33 : SolePaidReceiptSafe w base low e K 3 3)
    (h32 : SolePaidReceiptSafe w base low e K 3 2) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  let P (r : Agent) := price w base low 2 (e r) (K r)
  have guard (r : Agent) (h0 : P 0 ≤ P r) (h2 : P 2 ≤ P r) (h3 : P 3 ≤ P r) :
      SolePaidReceiptSafe w base low e K 2 r := by
    intro j k hk
    fin_cases j
    · exact (h.old.price_mono 2 (e 0) (Finset.erase_subset _ _)).trans h0
    · change k ∈ K 1 at hk
      rw [hK1] at hk
      exact False.elim (by simpa using hk)
    · exact (h.old.price_mono 2 (e 2) (Finset.erase_subset _ _)).trans h2
    · exact (h.old.price_mono 2 (e 3) (Finset.erase_subset _ _)).trans h3
  by_cases hc : SolePaidReceiptSafe w base low e K 2 2
  · exact h.finish_permuted_astra e he K hd hs (Equiv.refl Agent) (by
      intro i; fin_cases i
      · exact h00
      · exact h11
      · exact hc
      · exact h33)
  have hmax : P 2 < max (P 0) (P 3) := by
    by_contra! hh
    exact hc (guard 2 ((le_max_left _ _).trans hh) le_rfl ((le_max_right _ _).trans hh))
  by_cases h03 : P 0 ≤ P 3
  · have h23 : P 2 ≤ P 3 := by rw [max_eq_right h03] at hmax; exact hmax.le
    refine h.finish_permuted_astra e he K hd hs (Equiv.swap 2 3) ?_
    intro i
    fin_cases i <;> simp [Equiv.swap_apply_def] <;> first
      | exact h00
      | exact h11
      | exact guard 3 h03 h23 le_rfl
      | exact h32
  · have h30 : P 3 ≤ P 0 := le_of_not_ge h03
    have h20 : P 2 ≤ P 0 := by rw [max_eq_left h30] at hmax; exact hmax.le
    refine h.finish_permuted_astra e he K hd hs (Equiv.swap 0 2) ?_
    intro i
    fin_cases i <;> simp [Equiv.swap_apply_def] <;> first
      | exact h02
      | exact h11
      | exact guard 0 le_rfl h20 h30
      | exact h33

end Pro22TwoClans
