import EFXFourThird.IntersectingPaidGraph
import EFXFourThird.MarketEntrance

/-!
The paid-support entrance for the pinned third-method two-clan route.

This file contains structural reductions and the already checked opposite-clan
paid-pair exit. It does not assert that the remaining scalar cases are solved.
New source: unchecked until replayed with Lean 4.36.0 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

/-- The seven physical goods other than the two selected favorite labels. -/
def pureGoods (x y : Good) : Finset Good := Finset.univ \ {x, y}

theorem mem_pureGoods {x y g : Good} :
    g ∈ pureGoods x y ↔ g ≠ x ∧ g ≠ y := by
  simp [pureGoods]

theorem pureGoods_card {x y : Good} (hxy : x ≠ y) :
    (pureGoods x y).card = 7 := by
  classical
  rw [pureGoods, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp [Finset.card_insert_of_notMem, hxy]

/-- Union of actual paid pure pairs, with the funding row retained in
membership. Membership records physical packets, rather than their values. -/
noncomputable def paidSupport (v : Valuation) (p : Agent → Good)
    (L : Finset Good) : Finset (Finset Good) := by
  classical
  exact Finset.univ.filter (fun A => ∃ i, NativePaidPair v p L i A)

theorem mem_paidSupport {v : Valuation} {p : Agent → Good}
    {L A : Finset Good} :
    A ∈ paidSupport v p L ↔ ∃ i, NativePaidPair v p L i A := by
  classical
  simp [paidSupport]

theorem paidSupport_pair {v : Valuation} {p : Agent → Good}
    {L A : Finset Good} (hA : A ∈ paidSupport v p L) : A.card = 2 := by
  obtain ⟨i, hi⟩ := mem_paidSupport.mp hA
  exact hi.2.1

/-- Distinct actual rows fund disjoint physical pairs. -/
def CrossStaffed (v : Valuation) (p : Agent → Good) (L : Finset Good) : Prop :=
  ∃ i j : Agent, i ≠ j ∧ ∃ A B : Finset Good,
    NativePaidPair v p L i A ∧ NativePaidPair v p L j B ∧ Disjoint A B

theorem no_cross_staffed {v : Valuation} {p : Agent → Good} {L : Finset Good}
    (h : ¬ CrossStaffed v p L) :
    ∀ i j : Agent, i ≠ j → ∀ A B : Finset Good,
      NativePaidPair v p L i A → NativePaidPair v p L j B → ¬ Disjoint A B := by
  intro i j hij A B hA hB hd
  exact h ⟨i, j, hij, A, B, hA, hB, hd⟩

/-- Absence of both kinds of matching forces literal intersection, even
when the two funding witnesses coincide. -/
theorem paidSupport_intersecting
    {v : Valuation} {p : Agent → Good} {L : Finset Good}
    (hcross : ¬ CrossStaffed v p L)
    (hown : ∀ i, ¬ OwnInternalMatching v p L i) :
    ∀ A ∈ paidSupport v p L, ∀ B ∈ paidSupport v p L,
      ∃ t, t ∈ A ∧ t ∈ B := by
  intro A hA B hB
  obtain ⟨i, hi⟩ := mem_paidSupport.mp hA
  obtain ⟨j, hj⟩ := mem_paidSupport.mp hB
  apply Finset.not_disjoint_iff.mp
  intro hd
  by_cases hij : i = j
  · subst j
    exact hown i ⟨A, B, hi, hj, hd⟩
  · exact hcross ⟨i, j, hij, A, B, hi, hj, hd⟩

/-- An empty paid graph gives a strict cap on every physical pair. The
strict inequality is the negation of weak payment, not a positivity rule. -/
theorem empty_paidSupport_pair_caps
    {v : Valuation} {p : Agent → Good} {L : Finset Good}
    (h : paidSupport v p L = ∅) :
    ∀ i (A : Finset Good), A ⊆ L → A.card = 2 →
      value v i A < v i (p i) := by
  intro i A hA hcard
  by_contra! hpay
  have hm : A ∈ paidSupport v p L := mem_paidSupport.mpr ⟨i, hA, hcard, hpay⟩
  rw [h] at hm
  simpa using hm

/-- No combinatorial branch is silently discarded: either two actual
rows staff disjoint pairs, exactly one row has an internal matching, or
the support is empty, a star, or the three edges of a physical triangle. -/
theorem paid_support_decomposition
    (v : Valuation) (p : Agent → Good) (L : Finset Good) :
    CrossStaffed v p L ∨
    (∃! i, OwnInternalMatching v p L i) ∨
    paidSupport v p L = ∅ ∨
    (∃ a : Good, ∀ A ∈ paidSupport v p L, a ∈ A) ∨
    (∃ a b c : Good, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      paidSupport v p L =
        ({({a, b} : Finset Good), {b, c}, {a, c}} : Finset (Finset Good))) := by
  classical
  by_cases hc : CrossStaffed v p L
  · exact Or.inl hc
  right
  by_cases hi : ∃ i, OwnInternalMatching v p L i
  · left
    obtain ⟨i, hi⟩ := hi
    refine ⟨i, hi, ?_⟩
    intro j hj
    by_contra hji
    exact sole_internal_matching_row v p L (no_cross_staffed hc) (fun hh => hji hh.symm) hi hj
  right
  by_cases he : paidSupport v p L = ∅
  · exact Or.inl he
  right
  have hn : (paidSupport v p L).Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  have hown : ∀ i, ¬ OwnInternalMatching v p L i := by
    intro i h
    exact hi ⟨i, h⟩
  exact intersecting_paid_pairs_star_or_triangle (paidSupport v p L) hn
    (fun _ hA => paidSupport_pair hA) (paidSupport_intersecting hc hown)

/-- The actual seven-good support and checked four-funded-pair completion
close the opposite-clan branch. Every head in the conclusion is the
checkpoint's literal physical deletion head. -/
theorem opposite_paid_pairs
    {v : Valuation} (hn : Nonnegative v) (x y : Good) (hxy : x ≠ y)
    (hp : ∀ k, Favorite v k (twoClanAnchors x y k))
    {i j : Agent} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3)
    {A B : Finset Good}
    (hA : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i A)
    (hB : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j B)
    (hd : Disjoint A B) : HasCompleteEFX v := by
  have hpi : twoClanAnchors x y i = x := by
    rcases hi with rfl | rfl <;> rfl
  have hpj : twoClanAnchors x y j = y := by
    rcases hj with rfl | rfl <;> rfl
  have hx : x ∉ A ∪ B := by
    intro hm
    rcases Finset.mem_union.mp hm with hm | hm
    · exact (mem_pureGoods.mp (hA.1 hm)).1 rfl
    · exact (mem_pureGoods.mp (hB.1 hm)).1 rfl
  have hy : y ∉ A ∪ B := by
    intro hm
    rcases Finset.mem_union.mp hm with hm | hm
    · exact (mem_pureGoods.mp (hA.1 hm)).2 rfl
    · exact (mem_pureGoods.mp (hB.1 hm)).2 rfl
  exact two_clans_opposite_paid_pairs hn x y hxy hp hi hj A B
    hA.2.1 hB.2.1 hd hx hy
    (by simpa only [hpi] using hA.2.2)
    (by simpa only [hpj] using hB.2.2)

/-- A Pareto-maximal staffed pair assignment. Both individual receipts
are compared at their actual funding rows. -/
def ParetoStaffedBanks (v : Valuation) (p : Agent → Good)
    (L : Finset Good) (i j : Agent) (A B : Finset Good) : Prop :=
  NativePaidPair v p L i A ∧ NativePaidPair v p L j B ∧ Disjoint A B ∧
    ∀ C D : Finset Good,
      NativePaidPair v p L i C → NativePaidPair v p L j D → Disjoint C D →
      value v i A ≤ value v i C → value v j B ≤ value v j D →
      value v i C = value v i A ∧ value v j D = value v j B

/-- Finite maximization of the sum of actual row receipts gives the
Pareto selector used by the staffed native-margin cases in the hand proof. -/
theorem exists_pareto_staffed_banks
    (v : Valuation) (p : Agent → Good) (L : Finset Good) (i j : Agent)
    (starting : ∃ A B : Finset Good,
      NativePaidPair v p L i A ∧ NativePaidPair v p L j B ∧ Disjoint A B) :
    ∃ A B : Finset Good, ParetoStaffedBanks v p L i j A B := by
  classical
  let D := Finset Good × Finset Good
  let : Fintype D := Fintype.ofFinite D
  let eligible (P : D) :=
    NativePaidPair v p L i P.1 ∧ NativePaidPair v p L j P.2 ∧ Disjoint P.1 P.2
  let E := (Finset.univ : Finset D).filter eligible
  have hE (P : D) : P ∈ E ↔ eligible P := by simp [E]
  have hn : E.Nonempty := by
    obtain ⟨A, B, hA, hB, hd⟩ := starting
    exact ⟨(A, B), (hE _).mpr ⟨hA, hB, hd⟩⟩
  obtain ⟨P, hP, hmax⟩ := Finset.exists_max_image E
    (fun P => value v i P.1 + value v j P.2) hn
  obtain ⟨hA, hB, hd⟩ := (hE P).mp hP
  refine ⟨P.1, P.2, hA, hB, hd, ?_⟩
  intro C D hC hD hCD hCi hDj
  have hsum := hmax (C, D) ((hE _).mpr ⟨hC, hD, hCD⟩)
  constructor <;> linarith

/-- The two actual funders cannot both strictly prefer an exchange of
their raw pair receipts. This supplies the mate-preference branch guard. -/
theorem pareto_not_both_prefer_exchange
    {v : Valuation} {p : Agent → Good} {L : Finset Good}
    {i j : Agent} {A B : Finset Good}
    (h : ParetoStaffedBanks v p L i j A B) :
    ¬ (value v i A < value v i B ∧ value v j B < value v j A) := by
  intro hh
  obtain ⟨hA, hB, hd, hmax⟩ := h
  have hBi : NativePaidPair v p L i B :=
    ⟨hB.1, hB.2.1, hA.2.2.trans hh.1.le⟩
  have hAj : NativePaidPair v p L j A :=
    ⟨hA.1, hA.2.1, hB.2.2.trans hh.2.le⟩
  have he := (hmax B A hBi hAj hd.symm hh.1.le hh.2.le).1
  exact (ne_of_lt hh.1) he.symm

end Pro22TwoClans

