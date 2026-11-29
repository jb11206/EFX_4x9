import Pro22TwoClans.ScalarThreeOneDisjoint

/-! Actual price data for the crossed S-small-guard failure.  This is
shared by the hard and no-hard chapters.  The data contain no completion
principle and do not assume a raw D invoice at I.  UNCHECKED. -/

set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

structure CrossSmallPrices (w : Valuation) (B : Finset Good)
    (base : Agent → Good) (low : Fin 5 → Good) (lower : Agent → ℝ)
    (X : Agent → Finset Good) : Prop where
  disjoint : DisjointThreeOneContext w B base low lower X
  J_veto : value w 3 (X 3) < price w base low 3 1 {4}
  plain_S : price w base low 0 0 {3} ≤ w 0 (base 3)
  small_nonS : ∀ i, i ≠ 0 → ∀ a ∈ ({0,1,2} : Finset (Fin 5)),
    price w base low i 0 {3,a} ≤ value w i (X i)
  maximum_S : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), w 0 (low a) ≤ w 0 (low 0)
  failure_S : w 0 (base 3) < price w base low 0 0 {3,0}

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : CrossSmallPrices w B base low lower X)

include h

theorem CrossSmallPrices.swap_remainders :
    CrossSmallPrices w B base (fun k => low (Equiv.swap 1 2 k)) lower X := by
  let e : Equiv.Perm (Fin 5) := Equiv.swap 1 2
  have he0 : e 0 = 0 := by decide
  have he1 : e 1 = 2 := by decide
  have he2 : e 2 = 1 := by decide
  have he3 : e 3 = 3 := by decide
  have he4 : e 4 = 4 := by decide
  change CrossSmallPrices w B base (fun k => low (e k)) lower X
  refine {
    disjoint := ⟨h.disjoint.old.permute_originals e he3 he4,h.disjoint.graph⟩
    J_veto := by simpa [price,he4] using h.J_veto
    plain_S := by simpa [price,he3] using h.plain_S
    small_nonS := ?_
    maximum_S := ?_
    failure_S := by simpa [price,he3,he0] using h.failure_S }
  · intro i hi a ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · simpa [price,he3,he0] using h.small_nonS i hi 0 (by decide)
    · simpa [price,he3,he1] using h.small_nonS i hi 2 (by decide)
    · simpa [price,he3,he2] using h.small_nonS i hi 1 (by decide)
  · intro a ha
    have hm : e a ∈ ({0,1,2} : Finset (Fin 5)) := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> decide
    simpa only [he0] using h.maximum_S (e a) hm

theorem CrossSmallPrices.plain_nonS (i : Agent) (hi : i ≠ 0) :
    price w base low i 0 {3} ≤ value w i (X i) :=
  (h.disjoint.old.price_mono i 0 (show ({3} : Finset (Fin 5)) ⊆ {3,0} by simp)).trans
    (h.small_nonS i hi 0 (by decide))

theorem CrossSmallPrices.t_above_remainder_sum :
    w 0 (low 1) + w 0 (low 2) < w 0 (low 3) := by
  have hh := h.disjoint.S_gain.trans h.failure_S
  simp [h.disjoint.old.old_price,threeOneTails,price] at hh
  linarith

theorem CrossSmallPrices.D_remainder_S (a : Fin 5) (ha : a = 1 ∨ a = 2) :
    price w base low 0 1 {a} ≤ value w 0 (X 0) := by
  have hs := h.disjoint.old.source_budget 0 1 (Or.inr rfl)
  have ht := h.t_above_remainder_sum
  have hn1 := h.disjoint.old.nonnegative 0 (low 1)
  have hn2 := h.disjoint.old.nonnegative 0 (low 2)
  rcases ha with rfl | rfl <;> simp [price,threeOneTails] at hs ⊢ <;> linarith

theorem CrossSmallPrices.D_remainder_right (a : Fin 5) (ha : a = 1 ∨ a = 2) :
    ∀ i, i = 1 ∨ i = 2 → price w base low i 1 {a} ≤ value w i (X i) := by
  have hgain := h.disjoint.S_gain.trans h.failure_S
  apply h.disjoint.force_D_with_S_gain {3,0} {a}
    (by rcases ha with rfl | rfl <;> decide) (by norm_num) hgain
  · intro r hr
    exact h.disjoint.old.two_heads r 0 3 0 (by decide) _
      (value_nonnegative w h.disjoint.old.nonnegative r _)
      (h.plain_nonS r hr)
      (h.disjoint.old.source_subpacket r 0 (Or.inl rfl) {0} (by simp [threeOneTails]))
  · intro g hg
    exact (h.disjoint.old.simple_heads 1 (Or.inr rfl) a 0 g hg).trans hgain.le
  · intro r _
    exact h.disjoint.old.simple_heads 1 (Or.inr rfl) a r

theorem CrossSmallPrices.row_prices (i : Agent) :
    (0 ≤ w i (base 0)) ∧ (0 ≤ w i (base 1)) ∧
    (0 ≤ w i (base 2)) ∧ (0 ≤ w i (base 3)) ∧
    (0 ≤ w i (low 0)) ∧ (0 ≤ w i (low 1)) ∧ (0 ≤ w i (low 2)) ∧
    (0 ≤ w i (low 3)) ∧ (0 ≤ w i (low 4)) ∧
    price w base low i 0 {0,1,2} ≤ price w base low i i (threeOneTails i) ∧
    price w base low i 1 {3} ≤ price w base low i i (threeOneTails i) ∧
    (i ≠ 1 → w i (base 2) ≤ price w base low i i (threeOneTails i)) ∧
    (i ≠ 0 → w i (base 3) ≤ price w base low i i (threeOneTails i)) ∧
    (i ≠ 0 → price w base low i 0 {3,0} ≤ price w base low i i (threeOneTails i)) ∧
    (i ≠ 0 → price w base low i 0 {3,1} ≤ price w base low i i (threeOneTails i)) ∧
    (i ≠ 0 → price w base low i 0 {3,2} ≤ price w base low i i (threeOneTails i)) ∧
    (i ≠ 3 → price w base low i 1 {1} ≤ price w base low i i (threeOneTails i)) ∧
    (i ≠ 3 → price w base low i 1 {2} ≤ price w base low i i (threeOneTails i)) ∧
    (i = 1 ∨ i = 2 → price w base low i 1 {4} ≤ price w base low i i (threeOneTails i)) ∧
    (i = 0 → price w base low i 0 {3} ≤ w i (base 3)) ∧
    (i = 0 → w i (base 3) < price w base low i 0 {3,0}) ∧
    (i = 0 → price w base low i 0 {0,1,2} < w i (base 3)) ∧
    (i = 1 → price w base low i 1 {3} < w i (base 2)) ∧
    (i = 3 → w i (base 3) < price w base low i 1 {4}) ∧
    (i = 0 → w i (low 1) ≤ w i (low 0)) ∧
    (i = 0 → w i (low 2) ≤ w i (low 0)) := by
  refine ⟨h.disjoint.old.nonnegative i _,h.disjoint.old.nonnegative i _,
    h.disjoint.old.nonnegative i _,h.disjoint.old.nonnegative i _,
    h.disjoint.old.nonnegative i _,h.disjoint.old.nonnegative i _,
    h.disjoint.old.nonnegative i _,h.disjoint.old.nonnegative i _,h.disjoint.old.nonnegative i _,
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [h.disjoint.old.old_price,threeOneTails] using h.disjoint.old.source_budget i 0 (Or.inl rfl)
  · simpa [h.disjoint.old.old_price,threeOneTails] using h.disjoint.old.source_budget i 1 (Or.inr rfl)
  · intro hi
    simpa [h.disjoint.old.old_price,threeOneTails,price] using h.disjoint.old_budget i 2 (by simp [hi])
  · intro hi
    simpa [h.disjoint.old.old_price,threeOneTails,price] using h.disjoint.old_budget i 3 (by simp [hi])
  · intro hi; simpa [h.disjoint.old.old_price] using h.small_nonS i hi 0 (by decide)
  · intro hi; simpa [h.disjoint.old.old_price] using h.small_nonS i hi 1 (by decide)
  · intro hi; simpa [h.disjoint.old.old_price] using h.small_nonS i hi 2 (by decide)
  · intro hi
    by_cases hi0 : i = 0
    · subst i; simpa [h.disjoint.old.old_price] using h.D_remainder_S 1 (Or.inl rfl)
    · have hir : i = 1 ∨ i = 2 := by fin_cases i <;> simp_all
      simpa [h.disjoint.old.old_price] using h.D_remainder_right 1 (Or.inl rfl) i hir
  · intro hi
    by_cases hi0 : i = 0
    · subst i; simpa [h.disjoint.old.old_price] using h.D_remainder_S 2 (Or.inr rfl)
    · have hir : i = 1 ∨ i = 2 := by fin_cases i <;> simp_all
      simpa [h.disjoint.old.old_price] using h.D_remainder_right 2 (Or.inr rfl) i hir
  · intro hi
    simpa [h.disjoint.old.old_price] using h.disjoint.old.D_free_paid_on_T i (h.disjoint.T_reaches i hi)
  · rintro rfl; exact h.plain_S
  · rintro rfl; exact h.failure_S
  · rintro rfl; simpa [h.disjoint.old.old_price,threeOneTails] using h.disjoint.S_gain
  · rintro rfl; simpa [h.disjoint.old.old_price,threeOneTails] using h.disjoint.T_gain
  · rintro rfl; simpa [h.disjoint.old.old_price,threeOneTails,price] using h.J_veto
  · rintro rfl; exact h.maximum_S 1 (by decide)
  · rintro rfl; exact h.maximum_S 2 (by decide)

end

macro "cross_small_prices " h:term " at " i:term : tactic =>
  `(tactic| rcases ($h).row_prices $i with
    ⟨csn0,csn1,csn2,csn3,csl0,csl1,csl2,csl3,csl4,
      csC,csD,csF,csG,csP0,csP1,csP2,csD1,csD2,csE,
      csP,csU,csSG,csTF,csJE,csm1,csm2⟩)

end Pro22TwoClans
