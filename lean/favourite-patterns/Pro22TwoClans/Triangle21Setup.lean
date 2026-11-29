import Pro22TwoClans.SupportReindex

/-! Exact weak-paid incidence for the pinned same-clan 2+1 triangle.
All unsupported physical pairs are strictly below the actual native
favorite. UNCHECKED. -/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

structure SameClanTriangle21 (v : Valuation) (x y r p q : Good) : Prop where
  nonnegative : Nonnegative v
  distinct : x ≠ y
  favorite : ∀ i, Favorite v i (twoClanAnchors x y i)
  rp_ne : r ≠ p
  rq_ne : r ≠ q
  pq_ne : p ≠ q
  r_pure : r ∈ pureGoods x y
  p_pure : p ∈ pureGoods x y
  q_pure : q ∈ pureGoods x y
  paid_zero : ∀ P : Finset Good,
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 P ↔ P = {r,p} ∨ P = {r,q}
  paid_one : ∀ P : Finset Good,
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 P ↔ P = {p,q}
  paid_foreign : ∀ i : Agent, i = 2 ∨ i = 3 →
    ¬ ∃ P, NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i P

namespace SameClanTriangle21

variable {v : Valuation} {x y r p q : Good}

theorem rp_paid (h : SameClanTriangle21 v x y r p q) :
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 {r,p} :=
  (h.paid_zero _).mpr (Or.inl rfl)

theorem rq_paid (h : SameClanTriangle21 v x y r p q) :
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 {r,q} :=
  (h.paid_zero _).mpr (Or.inr rfl)

theorem pq_paid (h : SameClanTriangle21 v x y r p q) :
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 {p,q} :=
  (h.paid_one _).mpr rfl

theorem family (h : SameClanTriangle21 v x y r p q)
    {P : Finset Good} (hP : P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y)) :
    P = {r,p} ∨ P = {r,q} ∨ P = {p,q} := by
  obtain ⟨i,hi⟩ := mem_paidSupport.mp hP
  fin_cases i
  · rcases (h.paid_zero P).mp hi with he | he
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
  · exact Or.inr (Or.inr ((h.paid_one P).mp hi))
  · exact False.elim (h.paid_foreign 2 (by simp) ⟨P,hi⟩)
  · exact False.elim (h.paid_foreign 3 (by simp) ⟨P,hi⟩)

theorem intersect (h : SameClanTriangle21 v x y r p q) :
    ∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
      ∀ Q ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
        ∃ g, g ∈ P ∧ g ∈ Q := by
  intro P hP Q hQ
  rcases h.family hP with rfl | rfl | rfl <;>
    rcases h.family hQ with rfl | rfl | rfl
  · exact ⟨r,by simp,by simp⟩
  · exact ⟨r,by simp,by simp⟩
  · exact ⟨p,by simp,by simp⟩
  · exact ⟨r,by simp,by simp⟩
  · exact ⟨r,by simp,by simp⟩
  · exact ⟨q,by simp,by simp⟩
  · exact ⟨p,by simp,by simp⟩
  · exact ⟨q,by simp,by simp⟩
  · exact ⟨p,by simp,by simp⟩

theorem hull (h : SameClanTriangle21 v x y r p q) :
    ∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
      P ⊆ ({r,p,q} : Finset Good) := by
  intro P hP
  rcases h.family hP with rfl | rfl | rfl <;> simp

theorem hull_card (h : SameClanTriangle21 v x y r p q) :
    ({r,p,q} : Finset Good).card = 3 := by simp [h.rp_ne,h.rq_ne,h.pq_ne]

theorem hull_pure (h : SameClanTriangle21 v x y r p q) :
    ({r,p,q} : Finset Good) ⊆ pureGoods x y := by
  intro g hg
  simp only [Finset.mem_insert,Finset.mem_singleton] at hg
  rcases hg with rfl | rfl | rfl
  · exact h.r_pure
  · exact h.p_pure
  · exact h.q_pure

def tails (x y r p q : Good) : Finset Good := pureGoods x y \ {r,p,q}

theorem tails_card (h : SameClanTriangle21 v x y r p q) :
    (tails x y r p q).card = 4 := by
  rw [tails,Finset.card_sdiff_of_subset h.hull_pure,pureGoods_card h.distinct,h.hull_card]

theorem foreign_pair_caps (h : SameClanTriangle21 v x y r p q)
    (i : Agent) (hi : i = 2 ∨ i = 3) :
    ∀ P : Finset Good, P ⊆ pureGoods x y → P.card ≤ 2 → value v i P ≤ v i y := by
  have hnat : twoClanAnchors x y i = y := by rcases hi with rfl | rfl <;> rfl
  simpa only [hnat] using unpaid_row_pure_pair_cap h.nonnegative h.distinct i (h.paid_foreign i hi)

theorem pq_below_zero (h : SameClanTriangle21 v x y r p q) :
    value v 0 ({p,q} : Finset Good) < v 0 x := by
  by_contra! hpq
  have hh := (h.paid_zero _).mp ⟨h.pq_paid.1,h.pq_paid.2.1,hpq⟩
  rcases hh with he | he <;>
    have hm := congrArg (fun P : Finset Good => r ∈ P) he <;>
    simp [h.rp_ne,h.rq_ne] at hm

theorem rq_below_one (h : SameClanTriangle21 v x y r p q) :
    value v 1 ({r,q} : Finset Good) < v 1 x := by
  by_contra! hrq
  have he := (h.paid_one _).mp ⟨h.rq_paid.1,h.rq_paid.2.1,hrq⟩
  have hm := congrArg (fun P : Finset Good => r ∈ P) he
  simp [h.rp_ne,h.rq_ne] at hm

theorem rp_below_one (h : SameClanTriangle21 v x y r p q) :
    value v 1 ({r,p} : Finset Good) < v 1 x := by
  by_contra! hrp
  have he := (h.paid_one _).mp ⟨h.rp_paid.1,h.rp_paid.2.1,hrp⟩
  have hm := congrArg (fun P : Finset Good => r ∈ P) he
  simp [h.rp_ne,h.rq_ne] at hm

theorem r_dominates_p_zero (h : SameClanTriangle21 v x y r p q) : v 0 p < v 0 r := by
  have hpay := h.rq_paid.2.2
  have hlow := h.pq_below_zero
  simp only [value,Finset.sum_pair h.rq_ne,Finset.sum_pair h.pq_ne] at hpay hlow
  change v 0 x ≤ _ at hpay
  linarith

theorem r_dominates_q_zero (h : SameClanTriangle21 v x y r p q) : v 0 q < v 0 r := by
  have hpay := h.rp_paid.2.2
  have hlow := h.pq_below_zero
  simp only [value,Finset.sum_pair h.rp_ne,Finset.sum_pair h.pq_ne] at hpay hlow
  change v 0 x ≤ _ at hpay
  linarith

theorem p_dominates_r_one (h : SameClanTriangle21 v x y r p q) : v 1 r < v 1 p := by
  have hpay := h.pq_paid.2.2
  have hlow := h.rq_below_one
  simp only [value,Finset.sum_pair h.rq_ne,Finset.sum_pair h.pq_ne] at hpay hlow
  change v 1 x ≤ _ at hpay
  linarith

theorem q_dominates_r_one (h : SameClanTriangle21 v x y r p q) : v 1 r < v 1 q := by
  have hpay := h.pq_paid.2.2
  have hlow := h.rp_below_one
  simp only [value,Finset.sum_pair h.rp_ne,Finset.sum_pair h.pq_ne] at hpay hlow
  change v 1 x ≤ _ at hpay
  linarith

theorem r_dominates_tail_zero (h : SameClanTriangle21 v x y r p q)
    {t : Good} (ht : t ∈ tails x y r p q) : v 0 t < v 0 r :=
  paid_hull_endpoint_dominates_outsider h.hull h.rp_paid (by simp)
    (Finset.mem_sdiff.mp ht).1 (Finset.mem_sdiff.mp ht).2

theorem p_dominates_tail_one (h : SameClanTriangle21 v x y r p q)
    {t : Good} (ht : t ∈ tails x y r p q) : v 1 t < v 1 p :=
  paid_hull_endpoint_dominates_outsider h.hull h.pq_paid (by simp)
    (Finset.mem_sdiff.mp ht).1 (Finset.mem_sdiff.mp ht).2

theorem q_dominates_tail_one (h : SameClanTriangle21 v x y r p q)
    {t : Good} (ht : t ∈ tails x y r p q) : v 1 t < v 1 q :=
  paid_hull_endpoint_dominates_outsider h.hull h.pq_paid (by simp)
    (Finset.mem_sdiff.mp ht).1 (Finset.mem_sdiff.mp ht).2

theorem clean_pair_caps (h : SameClanTriangle21 v x y r p q)
    {P : Finset Good} (hP : P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y)) :
    PureCap v (twoClanAnchors x y) (pureGoods x y \ P) 2 :=
  complement_pair_caps_of_intersecting h.nonnegative h.distinct h.intersect hP

theorem native_three_cap_foreign (h : SameClanTriangle21 v x y r p q)
    (hno : ¬ HasCompleteEFX v) {E : Finset Good}
    (hE : E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y))
    (i : Agent) (hi : i = 2 ∨ i = 3) (T : Finset Good)
    (hT : T ⊆ pureGoods x y \ E) (hc : T.card ≤ 3) : value v i T ≤ v i y := by
  have hnat : twoClanAnchors x y i = y := by rcases hi with rfl | rfl <;> rfl
  by_cases hsmall : T.card ≤ 2
  · simpa only [hnat] using h.clean_pair_caps hE i T hT hsmall
  obtain ⟨j,hj⟩ := mem_paidSupport.mp hE
  have hjX : j = 0 ∨ j = 1 := by
    fin_cases j
    · simp
    · simp
    · exact False.elim (h.paid_foreign 2 (by simp) ⟨E,hj⟩)
    · exact False.elim (h.paid_foreign 3 (by simp) ⟨E,hj⟩)
  have hjnat : twoClanAnchors x y j = x := by rcases hjX with rfl | rfl <;> rfl
  by_contra! hbad
  exact hno (opposite_paid_clean_triple_complete h.nonnegative h.distinct h.favorite
    (i := i) h.intersect (by simpa only [hnat] using hbad.le) hj
    (by simpa only [hnat,hjnat] using h.distinct.symm) hT (by omega))

/-- Exact weak graph under exchange of the two nonhub triangle labels. -/
theorem swapLeaves (h : SameClanTriangle21 v x y r p q) :
    SameClanTriangle21 v x y r q p := by
  refine ⟨h.nonnegative,h.distinct,h.favorite,h.rq_ne,h.rp_ne,h.pq_ne.symm,
    h.r_pure,h.q_pure,h.p_pure,?_,?_,h.paid_foreign⟩
  · intro P
    simpa only [or_comm] using h.paid_zero P
  · intro P
    simpa only [Finset.pair_comm] using h.paid_one P

end SameClanTriangle21
end Pro22TwoClans

