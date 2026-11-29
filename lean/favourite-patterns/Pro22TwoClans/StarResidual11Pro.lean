import Pro22TwoClans.StarResidualInterfaceAstra
import Pro22TwoClans.SharedStarLargeCutter

/-!
# Star C: the exact 1+1 distinct-overlap residual

SOURCE-ONLY: this file has not been elaborated with Lean in this workspace.
The audit commands at the end are requests, not recorded audit output.

Repository base: ed751d8c30a86b36077e87cc61cfd58cd191fbd1.
Lean 4.36.0; Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

Hand route at that base:
* two-clans-same-clan-distinct-overlap-complete.md;
* Step 1 of two-clans-same-clan-distinct-overlap-no-funded-private.md.
The second route stops at DominantMarks, already excluded by the exact
StarResidualCase hypotheses. No larger star or triangle is discharged here.

The two actual native edges are {r,p} and {r,q}, with p != q. Every packet
and every head is physical; HeadBound and LiteralEFX retain all deletions,
including deletion of an observer-zero good. Only agents are reindexed.
The physical Fin 9 labels and the inherited favorite tie order are retained.

Export: Pro22TwoClans.star_residual_11_complete.
It has every StarResidualCase premise, in its original order, followed by
the two cardinality-one native leaf markets at their common physical hub.
All completion branches are discharged inside this file.

Direct source import: Pro22TwoClans.TwoClans (unchanged).
Principal same-route proof dependencies, besides finite-set/order algebra:
* star11_paid_iff_of_leaf_eq, star11_paid_strict;
* DistinctOverlap11.funded_private_zero_complete;
* DistinctOverlap11.no_funded_private_complete;
* exists_top_physical_subset, TopPhysicalSubset.rank / wide_heads;
* exists_funded_triple_stock and FundedTripleStock.foreign_funded,
  padding_complete, native_three_complete, high_funding_complete,
  thin_complete, swapPads;
* SharedReserveCore.spare_in_pool / pool_omission_pair: these two stock
  lemmas have NO SharedReserveCore context or shared-edge payment premise;
* opposite_paid_clean_triple_complete, promote_bank_to_mark,
  replace_clean_bank, same_clan_paid_four_pair_at,
  complete_two_funded_banks, paid_pair_clean_five_complete_or_dominant;
* cutterOrder_paid_iff / cutterOrder_native / cutterOrder_pure,
  opposite_clan_empty_of_not_both, unpermute_rows_complete_efx.
The dominant-scalar and residual-star completion parameters in the imported
router are not invoked by the export.
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

/-! Original-price, distinct-edge data for the 1+1 residual. -/

structure DistinctOverlap11 (v : Valuation) (x y r p q : Good) : Prop where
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
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 P ↔ P = {r,p}
  paid_one : ∀ P : Finset Good,
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 P ↔ P = {r,q}
  paid_foreign : ∀ i : Agent, i = 2 ∨ i = 3 →
    ¬ ∃ P, NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i P
  strict_zero : v 0 x < value v 0 ({r,p} : Finset Good)
  strict_one : v 1 x < value v 1 ({r,q} : Finset Good)

namespace DistinctOverlap11

variable {v : Valuation} {x y r p q : Good}

theorem rp_paid (h : DistinctOverlap11 v x y r p q) :
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 {r,p} :=
  (h.paid_zero _).mpr rfl

theorem rq_paid (h : DistinctOverlap11 v x y r p q) :
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 {r,q} :=
  (h.paid_one _).mpr rfl

/-- The two physical edges remain distinct, even if some prices coincide. -/
theorem edges_distinct (h : DistinctOverlap11 v x y r p q) :
    ({r,p} : Finset Good) ≠ {r,q} := by
  intro he
  have hp : p ∈ ({r,q} : Finset Good) := by rw [← he]; simp
  simpa [h.rp_ne.symm,h.pq_ne] using hp

theorem family (h : DistinctOverlap11 v x y r p q)
    {P : Finset Good}
    (hP : P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y)) :
    P = {r,p} ∨ P = {r,q} := by
  obtain ⟨i,hi⟩ := mem_paidSupport.mp hP
  fin_cases i
  · exact Or.inl ((h.paid_zero P).mp hi)
  · exact Or.inr ((h.paid_one P).mp hi)
  · exact False.elim (h.paid_foreign 2 (by simp) ⟨P,hi⟩)
  · exact False.elim (h.paid_foreign 3 (by simp) ⟨P,hi⟩)

theorem intersect (h : DistinctOverlap11 v x y r p q) :
    IntersectingSupport v x y := by
  intro P hP Q hQ
  refine ⟨r,?_,?_⟩
  · rcases h.family hP with rfl | rfl <;> simp
  · rcases h.family hQ with rfl | rfl <;> simp

theorem complement_pair_caps (h : DistinctOverlap11 v x y r p q)
    {E : Finset Good}
    (hE : E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y)) :
    PureCap v (twoClanAnchors x y) (pureGoods x y \ E) 2 :=
  complement_pair_caps_of_intersecting h.nonnegative h.distinct h.intersect hE

def tails (x y r p q : Good) : Finset Good := pureGoods x y \ {r,p,q}

theorem tails_card (h : DistinctOverlap11 v x y r p q) :
    (tails x y r p q).card = 4 := by
  have hm : ({r,p,q} : Finset Good) ⊆ pureGoods x y := by
    intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · exact h.r_pure
    · exact h.p_pure
    · exact h.q_pure
  rw [tails,Finset.card_sdiff_of_subset hm,pureGoods_card h.distinct]
  simp [h.rp_ne,h.rq_ne,h.pq_ne]

theorem tails_swap : tails x y r q p = tails x y r p q := by
  ext g
  simp [tails,or_left_comm,or_comm,or_assoc,and_left_comm,and_comm,and_assoc]

theorem swap (h : DistinctOverlap11 v x y r p q) :
    DistinctOverlap11 (swapNativeVal v) x y r q p := by
  let e : Equiv.Perm Agent := Equiv.swap 0 1
  have heN (i : Agent) : twoClanAnchors x y (e i) = twoClanAnchors x y i := by
    fin_cases i <;> simp [e,twoClanAnchors,Equiv.swap_apply_def]
  have hepaid (i : Agent) (P : Finset Good) :
      NativePaidPair (swapNativeVal v) (twoClanAnchors x y) (pureGoods x y) i P ↔
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) (e i) P := by
    change (P ⊆ pureGoods x y ∧ P.card = 2 ∧
      v (e i) (twoClanAnchors x y i) ≤ value v (e i) P) ↔
      (P ⊆ pureGoods x y ∧ P.card = 2 ∧
      v (e i) (twoClanAnchors x y (e i)) ≤ value v (e i) P)
    rw [heN i]
  refine ⟨fun i g => h.nonnegative (e i) g,h.distinct,?_,
    h.rq_ne,h.rp_ne,h.pq_ne.symm,h.r_pure,h.q_pure,h.p_pure,?_,?_,?_,?_,?_⟩
  · intro i g
    change v (e i) g ≤ v (e i) (twoClanAnchors x y i)
    rw [← heN i]
    exact h.favorite (e i) g
  · intro P
    have he0 : NativePaidPair (swapNativeVal v) (twoClanAnchors x y)
        (pureGoods x y) 0 P ↔
        NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 P := by
      simpa only [e,Equiv.swap_apply_left] using hepaid 0 P
    exact he0.trans (h.paid_one P)
  · intro P
    have he1 : NativePaidPair (swapNativeVal v) (twoClanAnchors x y)
        (pureGoods x y) 1 P ↔
        NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 P := by
      simpa only [e,Equiv.swap_apply_right] using hepaid 1 P
    exact he1.trans (h.paid_zero P)
  · intro i hi
    rcases hi with rfl | rfl
    · simpa [swapNativeVal,NativePaidPair,value,Equiv.swap_apply_def] using h.paid_foreign 2 (by simp)
    · simpa [swapNativeVal,NativePaidPair,value,Equiv.swap_apply_def] using h.paid_foreign 3 (by simp)
  · simpa [swapNativeVal,value,Equiv.swap_apply_def] using h.strict_one
  · simpa [swapNativeVal,value,Equiv.swap_apply_def] using h.strict_zero

theorem unique_zero_lt (h : DistinctOverlap11 v x y r p q)
    (P : Finset Good) (hP : P ⊆ pureGoods x y) (hc : P.card = 2)
    (hne : P ≠ ({r,p} : Finset Good)) : value v 0 P < v 0 x := by
  by_contra! hpay
  exact hne ((h.paid_zero P).mp ⟨hP,hc,hpay⟩)

theorem unique_one_lt (h : DistinctOverlap11 v x y r p q)
    (P : Finset Good) (hP : P ⊆ pureGoods x y) (hc : P.card = 2)
    (hne : P ≠ ({r,q} : Finset Good)) : value v 1 P < v 1 x := by
  by_contra! hpay
  exact hne ((h.paid_one P).mp ⟨hP,hc,hpay⟩)

theorem zero_clean (h : DistinctOverlap11 v x y r p q)
    (P : Finset Good) (hP : P ⊆ pureGoods x y) (hc : P.card ≤ 2)
    (hne : ¬ ({r,p} : Finset Good) ⊆ P) : value v 0 P ≤ v 0 x := by
  apply small_unpaid_pure_value h.nonnegative h.favorite 0 P hP hc
  intro hpay
  exact hne (by rw [(h.paid_zero P).mp hpay])

theorem one_clean (h : DistinctOverlap11 v x y r p q)
    (P : Finset Good) (hP : P ⊆ pureGoods x y) (hc : P.card ≤ 2)
    (hne : ¬ ({r,q} : Finset Good) ⊆ P) : value v 1 P ≤ v 1 x := by
  apply small_unpaid_pure_value h.nonnegative h.favorite 1 P hP hc
  intro hpay
  exact hne (by rw [(h.paid_one P).mp hpay])

theorem foreign_pair_caps (h : DistinctOverlap11 v x y r p q)
    (i : Agent) (hi : i = 2 ∨ i = 3) :
    ∀ P : Finset Good, P ⊆ pureGoods x y → P.card ≤ 2 → value v i P ≤ v i y := by
  have hnat : twoClanAnchors x y i = y := by rcases hi with rfl | rfl <;> rfl
  simpa only [hnat] using
    unpaid_row_pure_pair_cap h.nonnegative h.distinct i (h.paid_foreign i hi)

theorem clean_pair_caps (h : DistinctOverlap11 v x y r p q)
    (i : Agent) (P : Finset Good) (hP : P ⊆ pureGoods x y)
    (hc : P.card ≤ 2) (hr : r ∉ P) :
    value v i P ≤ v i (twoClanAnchors x y i) := by
  apply small_unpaid_pure_value h.nonnegative h.favorite i P hP hc
  intro hpay
  rcases h.family (mem_paidSupport.mpr ⟨i,hpay⟩) with he | he <;>
    exact hr (by rw [he]; simp)

/-- Every deletion is tested through the actual erased physical set. -/
theorem clean_heads (h : DistinctOverlap11 v x y r p q)
    {T : Finset Good} (hT : T ⊆ pureGoods x y) (hc : T.card ≤ 3)
    (hr : r ∉ T) (i : Agent) :
    HeadBound v i T (v i (twoClanAnchors x y i)) := by
  intro g hg
  apply h.clean_pair_caps i (T.erase g) ((Finset.erase_subset _ _).trans hT)
  · rw [Finset.card_erase_of_mem hg]
    omega
  · exact fun ht => hr (Finset.mem_of_mem_erase ht)

theorem native_three_cap_foreign (h : DistinctOverlap11 v x y r p q)
    (hno : ¬ HasCompleteEFX v) {E : Finset Good}
    (hE : E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y))
    (i : Agent) (hi : i = 2 ∨ i = 3) (T : Finset Good)
    (hT : T ⊆ pureGoods x y \ E) (hc : T.card ≤ 3) : value v i T ≤ v i y := by
  have hnat : twoClanAnchors x y i = y := by rcases hi with rfl | rfl <;> rfl
  by_cases hsmall : T.card ≤ 2
  · simpa only [hnat] using h.complement_pair_caps hE i T hT hsmall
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

/-- The private atom strictly outranks every physical outsider to its
own paid edge: otherwise replacing it creates a second paid edge. -/
theorem private_zero_dominates (h : DistinctOverlap11 v x y r p q)
    {g : Good} (hg : g ∈ pureGoods x y \ ({r,p} : Finset Good)) :
    v 0 g < v 0 p := by
  have hgL := (Finset.mem_sdiff.mp hg).1
  have hgE := (Finset.mem_sdiff.mp hg).2
  have hgr : g ≠ r := fun he => hgE (by simp [he])
  have hgp : g ≠ p := fun he => hgE (by simp [he])
  have hP : ({r,g} : Finset Good) ⊆ pureGoods x y := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact h.r_pure
    · exact (Finset.mem_singleton.mp ha).symm ▸ hgL
  have hne : ({r,g} : Finset Good) ≠ {r,p} := by
    intro he
    exact hgE (by rw [← he]; simp)
  have hlow := h.unique_zero_lt {r,g} hP (by simp [hgr.symm]) hne
  have hpaid := h.rp_paid.2.2
  simp only [value,Finset.sum_pair hgr.symm,Finset.sum_pair h.rp_ne] at hlow hpaid
  change v 0 x ≤ _ at hpaid
  linarith

theorem private_one_dominates (h : DistinctOverlap11 v x y r p q)
    {g : Good} (hg : g ∈ pureGoods x y \ ({r,q} : Finset Good)) :
    v 1 g < v 1 q := by
  simpa [swapNativeVal,Equiv.swap_apply_def] using h.swap.private_zero_dominates hg

theorem outside_atom_pair_bounds_one (h : DistinctOverlap11 v x y r p q)
    {g : Good} (hg : g ∈ pureGoods x y \ ({r,q} : Finset Good)) :
    v 1 r + v 1 g ≤ v 1 x ∧ v 1 q + v 1 g ≤ v 1 x := by
  have hgL := (Finset.mem_sdiff.mp hg).1
  have hgE := (Finset.mem_sdiff.mp hg).2
  have hrg : r ≠ g := fun he => hgE (by simp [← he])
  have hqg : q ≠ g := fun he => hgE (by simp [← he])
  have bound (a : Good) (haL : a ∈ pureGoods x y) (hag : a ≠ g) :
      v 1 a + v 1 g ≤ v 1 x := by
    have hsub : ({a,g} : Finset Good) ⊆ pureGoods x y := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact haL
      · exact (Finset.mem_singleton.mp hz).symm ▸ hgL
    have hneq : ({a,g} : Finset Good) ≠ ({r,q} : Finset Good) := by
      intro he
      exact hgE (by rw [← he]; simp)
    simpa only [value,Finset.sum_pair hag] using
      (h.unique_one_lt {a,g} hsub (by simp [hag]) hneq).le
  exact ⟨bound r h.r_pure hrg,bound q h.q_pure hqg⟩

/-- Named spare-surplus comparison. Deleting the spare leaves T; every
other physical deletion leaves the spare and two actual T atoms. -/
theorem unique_pair_small_spare_width
    (h : DistinctOverlap11 v x y r p q) {T : Finset Good} {w : Good}
    (hT : T ⊆ pureGoods x y \ ({r,q} : Finset Good)) (hTc : T.card = 3)
    (hwT : w ∉ T)
    (hspare_surplus : v 1 x + v 1 w < value v 1 ({r,q} : Finset Good))
    (b : ℝ) (hb : v 1 x ≤ b) (hTb : value v 1 T ≤ b) :
    HeadBound v 1 (insert w T) b := by
  intro g hg
  by_cases hgw : g = w
  · subst g
    simpa [hwT] using hTb
  have hgT : g ∈ T := (Finset.mem_insert.mp hg).resolve_left hgw
  have hc : (T.erase g).card = 2 := by rw [Finset.card_erase_of_mem hgT,hTc]
  obtain ⟨a,c,hac,hEq⟩ := Finset.card_eq_two.mp hc
  have haT : a ∈ T := Finset.mem_of_mem_erase (by rw [hEq]; simp)
  have hcT : c ∈ T := Finset.mem_of_mem_erase (by rw [hEq]; simp)
  have hra := (h.outside_atom_pair_bounds_one (hT haT)).1
  have hqc := (h.outside_atom_pair_bounds_one (hT hcT)).2
  have hhead : (insert w T).erase g = insert w (T.erase g) := by
    ext z
    simp only [Finset.mem_erase,Finset.mem_insert]
    aesop
  rw [hhead,value_insert v 1 w (T.erase g)
    (fun hh => hwT (Finset.mem_of_mem_erase hh)),hEq]
  simp only [value,Finset.sum_pair hac]
  have hstrict : v 1 x + v 1 w < v 1 r + v 1 q := by
    simpa only [value,Finset.sum_pair h.rq_ne] using hspare_surplus
  linarith

end DistinctOverlap11

namespace DistinctOverlap11

variable {v : Valuation} {x y r p q : Good}

/-- The actual complement of the first edge is the second private mark
and the same four physical tails. -/
theorem pool_rp (h : DistinctOverlap11 v x y r p q) :
    pureGoods x y \ ({r,p} : Finset Good) = insert q (tails x y r p q) := by
  ext g
  simp only [tails,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hg
    by_cases he : g = q
    · exact Or.inl he
    · right
      tauto
  · rintro (rfl | hg)
    · exact ⟨h.q_pure,by simp [h.rq_ne.symm,h.pq_ne.symm]⟩
    · tauto

theorem pool_rq (h : DistinctOverlap11 v x y r p q) :
    pureGoods x y \ ({r,q} : Finset Good) = insert p (tails x y r p q) := by
  ext g
  simp only [tails,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hg
    by_cases he : g = p
    · exact Or.inl he
    · right
      tauto
  · rintro (rfl | hg)
    · exact ⟨h.p_pure,by simp [h.rp_ne.symm,h.pq_ne]⟩
    · tauto

/-- In the no-funded-private entrance, every physical triple in either
single-private pool is below the first native. The named private-price
comparison justifies the literal one-good promotion. -/
theorem single_private_three_zero
    (h : DistinctOverlap11 v x y r p q)
    (hprivate : ∀ T : Finset Good, T ⊆ tails x y r p q → T.card = 2 →
      value v 0 (insert p T) < v 0 x)
    (m : Good) (hm : m = p ∨ m = q)
    (T : Finset Good) (hT : T ⊆ insert m (tails x y r p q)) (hTc : T.card = 3) :
    value v 0 T < v 0 x := by
  classical
  have hpO : p ∉ tails x y r p q := by simp [tails]
  have hprivate_price : v 0 m ≤ v 0 p := by
    rcases hm with rfl | rfl
    · exact le_rfl
    · exact (h.private_zero_dominates (Finset.mem_sdiff.mpr
        ⟨h.q_pure,by simp [h.rq_ne.symm,h.pq_ne.symm]⟩)).le
  have htail_price : ∀ a ∈ tails x y r p q, v 0 a ≤ v 0 p := by
    intro a ha
    apply (h.private_zero_dominates ?_).le
    simp only [tails,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton] at ha ⊢
    tauto
  obtain ⟨U,hU,hUc,hpU,hgain⟩ :=
    promote_bank_to_mark 0 hpO hT hTc (by decide) hprivate_price htail_price
  have htail : U.erase p ⊆ tails x y r p q := by
    intro a ha
    exact (Finset.mem_insert.mp (hU (Finset.mem_of_mem_erase ha))).resolve_left
      (Finset.mem_erase.mp ha).1
  have hc : (U.erase p).card = 2 := by
    rw [Finset.card_erase_of_mem hpU,hUc]
  have hsmall := hprivate (U.erase p) htail hc
  rw [Finset.insert_erase hpU] at hsmall
  exact hgain.trans_lt hsmall

theorem single_private_three_one
    (h : DistinctOverlap11 v x y r p q)
    (hprivate : ∀ T : Finset Good, T ⊆ tails x y r p q → T.card = 2 →
      value v 1 (insert q T) < v 1 x)
    (m : Good) (hm : m = p ∨ m = q)
    (T : Finset Good) (hT : T ⊆ insert m (tails x y r p q)) (hTc : T.card = 3) :
    value v 1 T < v 1 x := by
  have hprivate' : ∀ U : Finset Good, U ⊆ tails x y r q p → U.card = 2 →
      value (swapNativeVal v) 0 (insert q U) < swapNativeVal v 0 x := by
    intro U hU hUc
    have hU' : U ⊆ tails x y r p q := by simpa only [tails_swap] using hU
    simpa [swapNativeVal,value,Equiv.swap_apply_def] using hprivate U hU' hUc
  have hT' : T ⊆ insert m (tails x y r q p) := by
    simpa only [tails_swap] using hT
  have hprice := h.swap.single_private_three_zero hprivate' m hm.symm T hT' hTc
  simpa [swapNativeVal,value,Equiv.swap_apply_def] using hprice

/-- No funded own-private triple leaves both five-good complementary
pools capped at three, with every observer and every physical subset kept. -/
theorem no_private_three_caps
    (h : DistinctOverlap11 v x y r p q) (hno : ¬ HasCompleteEFX v)
    (hprivate0 : ∀ T : Finset Good, T ⊆ tails x y r p q → T.card = 2 →
      value v 0 (insert p T) < v 0 x)
    (hprivate1 : ∀ T : Finset Good, T ⊆ tails x y r p q → T.card = 2 →
      value v 1 (insert q T) < v 1 x) :
    ∀ E : Finset Good, E = {r,p} ∨ E = {r,q} →
      PureCap v (twoClanAnchors x y) (pureGoods x y \ E) 3 := by
  intro E hE i T hT hc
  have hsupport : E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y) := by
    rcases hE with rfl | rfl
    · exact mem_paidSupport.mpr ⟨0,h.rp_paid⟩
    · exact mem_paidSupport.mpr ⟨1,h.rq_paid⟩
  by_cases hsmall : T.card ≤ 2
  · exact h.complement_pair_caps hsupport i T hT hsmall
  have hTc : T.card = 3 := by omega
  fin_cases i
  · rcases hE with rfl | rfl
    · exact (h.single_private_three_zero hprivate0 q (Or.inr rfl) T
        (by simpa only [h.pool_rp] using hT) hTc).le
    · exact (h.single_private_three_zero hprivate0 p (Or.inl rfl) T
        (by simpa only [h.pool_rq] using hT) hTc).le
  · rcases hE with rfl | rfl
    · exact (h.single_private_three_one hprivate1 q (Or.inr rfl) T
        (by simpa only [h.pool_rp] using hT) hTc).le
    · exact (h.single_private_three_one hprivate1 p (Or.inl rfl) T
        (by simpa only [h.pool_rq] using hT) hTc).le
  · exact h.native_three_cap_foreign hno hsupport 2 (by simp) T hT hc
  · exact h.native_three_cap_foreign hno hsupport 3 (by simp) T hT hc

/-- A funded clean quartet at a foreign row and its opposite paid edge
are the original physical two-bank outlet. The single spare remains in
the assembled allocation, even at observer price zero. -/
theorem opposite_four_complete
    (h : DistinctOverlap11 v x y r p q)
    {i j : Agent} {T E : Finset Good}
    (hpay : v i (twoClanAnchors x y i) ≤ value v i T)
    (hE : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j E)
    (hij : twoClanAnchors x y i ≠ twoClanAnchors x y j)
    (hT : T ⊆ pureGoods x y \ E) (hTc : T.card = 4)
    (hcap : PureCap v (twoClanAnchors x y) (pureGoods x y \ E) 3) :
    HasCompleteEFX v := by
  have hTL : T ⊆ pureGoods x y := fun _ hg => (Finset.mem_sdiff.mp (hT hg)).1
  have hd : Disjoint T E := by
    apply Finset.disjoint_left.mpr
    intro g hg hgE
    exact (Finset.mem_sdiff.mp (hT hg)).2 hgE
  have hPure : T ∪ E ⊆ pureGoods x y := Finset.union_subset hTL hE.1
  obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := opposite_clan_roles hij
  apply complete_two_funded_banks h.nonnegative h.favorite hab hac had hbc hbd hcd T E
    (by rw [hTc,hE.2.1]; decide) hd hpay hE.2.2
    (native_not_in_pure (clanMate i) hPure)
    (native_not_in_pure (clanMate j) hPure)
    (by simpa only [clanMate_native] using hij)
  · intro k
    exact hcap.head k T hT (by omega)
  · intro k
    exact small_bundle_head_le_favorite v h.nonnegative k _ (h.favorite k) E
      (by rw [hE.2.1])

/-- A funded quartet in either actual clean pool completes once the
single-private triple caps are known. A self-funded complementary edge
is exchanged for the other distinct edge using the named strict raw
comparison; the pair is never silently identified with its mate. -/
theorem clean_four_complete
    (h : DistinctOverlap11 v x y r p q)
    (hthree : ∀ E : Finset Good, E = {r,p} ∨ E = {r,q} →
      PureCap v (twoClanAnchors x y) (pureGoods x y \ E) 3)
    (i : Agent) (T E : Finset Good) (hE : E = {r,p} ∨ E = {r,q})
    (hT : T ⊆ pureGoods x y \ E) (hTc : T.card = 4)
    (hpay : v i (twoClanAnchors x y i) ≤ value v i T) : HasCompleteEFX v := by
  classical
  have same (k : Agent) (U F : Finset Good)
      (hF : F = {r,p} ∨ F = {r,q})
      (hFp : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) (clanMate k) F)
      (hU : U ⊆ pureGoods x y \ F) (hUc : U.card = 4)
      (hUp : v k (twoClanAnchors x y k) ≤ value v k U) : HasCompleteEFX v := by
    have hUL : U ⊆ pureGoods x y := fun _ hg => (Finset.mem_sdiff.mp (hU hg)).1
    have hd : Disjoint U F := by
      apply Finset.disjoint_left.mpr
      intro g hg hgF
      exact (Finset.mem_sdiff.mp (hU hg)).2 hgF
    apply same_clan_paid_four_pair_at h.nonnegative h.distinct h.favorite k U F
      hUL hFp.1 hUc hFp.2.1 hd hUp hFp.2.2
    intro k'
    exact (hthree F hF).head k' U hU (by omega)
  have hraw_zero : value v 0 ({r,q} : Finset Good) < value v 0 ({r,p} : Finset Good) :=
    (h.unique_zero_lt {r,q} h.rq_paid.1 h.rq_paid.2.1 h.edges_distinct.symm).trans
      h.strict_zero
  have hraw_one : value v 1 ({r,p} : Finset Good) < value v 1 ({r,q} : Finset Good) :=
    (h.unique_one_lt {r,p} h.rp_paid.1 h.rp_paid.2.1 h.edges_distinct).trans
      h.strict_one
  fin_cases i
  · rcases hE with rfl | rfl
    · obtain ⟨U,hU,hUc,hgain⟩ := replace_clean_bank v 0 (pureGoods x y)
        {r,p} {r,q} T h.rp_paid.1 h.rq_paid.1 h.rp_paid.2.1 h.rq_paid.2.1
        h.edges_distinct ⟨r,by simp,by simp⟩ hraw_zero hT
      exact same 0 U {r,q} (Or.inr rfl) (by simpa [clanMate] using h.rq_paid)
        hU (hUc.trans hTc) (hpay.trans hgain)
    · exact same 0 T {r,q} (Or.inr rfl) (by simpa [clanMate] using h.rq_paid)
        hT hTc hpay
  · rcases hE with rfl | rfl
    · exact same 1 T {r,p} (Or.inl rfl) (by simpa [clanMate] using h.rp_paid)
        hT hTc hpay
    · obtain ⟨U,hU,hUc,hgain⟩ := replace_clean_bank v 1 (pureGoods x y)
        {r,q} {r,p} T h.rq_paid.1 h.rp_paid.1 h.rq_paid.2.1 h.rp_paid.2.1
        h.edges_distinct.symm ⟨r,by simp,by simp⟩ hraw_one hT
      exact same 1 U {r,p} (Or.inl rfl) (by simpa [clanMate] using h.rp_paid)
        hU (hUc.trans hTc) (hpay.trans hgain)
  · rcases hE with rfl | rfl
    · exact h.opposite_four_complete hpay h.rp_paid h.distinct.symm hT hTc
        (hthree {r,p} (Or.inl rfl))
    · exact h.opposite_four_complete hpay h.rq_paid h.distinct.symm hT hTc
        (hthree {r,q} (Or.inr rfl))
  · rcases hE with rfl | rfl
    · exact h.opposite_four_complete hpay h.rp_paid h.distinct.symm hT hTc
        (hthree {r,p} (Or.inl rfl))
    · exact h.opposite_four_complete hpay h.rq_paid h.distinct.symm hT hTc
        (hthree {r,q} (Or.inr rfl))

/-- The exact complement of the funded-private entrance is eliminated
by its original-price five-bag test. Only the two actual singleton-leaf
edges are used, and the already excluded dominant-mark exit is explicit. -/
theorem no_funded_private_complete
    (h : DistinctOverlap11 v x y r p q)
    (hnd : ∀ a b, ¬ DominantMarks v x y a b)
    (hprivate0 : ∀ T : Finset Good, T ⊆ tails x y r p q → T.card = 2 →
      value v 0 (insert p T) < v 0 x)
    (hprivate1 : ∀ T : Finset Good, T ⊆ tails x y r p q → T.card = 2 →
      value v 1 (insert q T) < v 1 x) : HasCompleteEFX v := by
  classical
  by_contra hno
  have hthree := h.no_private_three_caps hno hprivate0 hprivate1
  have hfour : CleanFourCap v x y ({r,p} : Finset Good) := by
    intro i T hT hc
    by_cases hsmall : T.card ≤ 3
    · exact hthree {r,p} (Or.inl rfl) i T hT hsmall
    · by_contra! hbad
      exact hno (h.clean_four_complete hthree i T {r,p} (Or.inl rfl)
        hT (by omega) hbad.le)
  rcases paid_pair_clean_five_complete_or_dominant h.nonnegative h.distinct h.favorite
      {r,p} ⟨0,h.rp_paid⟩ hfour with hdone | ⟨a,b,ha,hb,hab,hdom⟩
  · exact hno hdone
  · exact hnd a b ⟨ha,hb,hab,hdom⟩

end DistinctOverlap11

namespace DistinctOverlap11

variable {v : Valuation} {x y r p q : Good}

/-- The physical top triple in the complement of the other row's edge
contains this row's private leaf. Tied tail prices do not change this fact. -/
theorem private_mem_top (h : DistinctOverlap11 v x y r p q)
    {T : Finset Good}
    (hT : TopPhysicalSubset v 0 (pureGoods x y \ ({r,q} : Finset Good)) 3 T) :
    p ∈ T := by
  classical
  have hpM : p ∈ pureGoods x y \ ({r,q} : Finset Good) :=
    Finset.mem_sdiff.mpr ⟨h.p_pure,by simp [h.rp_ne.symm,h.pq_ne]⟩
  by_contra hpT
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < T.card by rw [hT.card]; decide)
  have haM := hT.subset ha
  have har : a ≠ r := fun he => (Finset.mem_sdiff.mp haM).2 (by simp [he])
  have hap : a ≠ p := fun he => hpT (he ▸ ha)
  have hprivate : v 0 a < v 0 p := h.private_zero_dominates
    (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp haM).1,by simp [har,hap]⟩)
  exact (not_lt_of_ge (hT.rank ha hpM hpT)) hprivate

/-- Padding the actual other edge never exposes the first row's bad edge:
its private leaf remains in the disjoint funded triple. -/
theorem padded_pair_zero_heads (h : DistinctOverlap11 v x y r p q)
    {T : Finset Good} {u w : Good}
    (s : FundedTripleStock v x y T {r,q} u w) (hpT : p ∈ T) :
    HeadBound v 0 (insert w ({r,q} : Finset Good)) (v 0 x) := by
  intro g hg
  apply h.zero_clean ((insert w ({r,q} : Finset Good)).erase g)
  · intro a ha
    exact s.stock.right_subset (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase ha))
  · rw [Finset.card_erase_of_mem hg,Finset.card_insert_of_notMem s.right_free,s.pair_card]
  · intro hbad
    have hphead := hbad (by simp : p ∈ ({r,p} : Finset Good))
    exact Finset.disjoint_left.mp s.stock.disjoint hpT
      (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase hphead))

theorem padded_pair_foreign_heads (h : DistinctOverlap11 v x y r p q)
    {T : Finset Good} {u w : Good}
    (s : FundedTripleStock v x y T {r,q} u w) :
    HeadBound v 3 (insert w ({r,q} : Finset Good)) (v 3 y) := by
  intro g hg
  apply h.foreign_pair_caps 3 (by simp) ((insert w ({r,q} : Finset Good)).erase g)
  · intro a ha
    exact s.stock.right_subset (Finset.mem_insert_of_mem (Finset.mem_of_mem_erase ha))
  · rw [Finset.card_erase_of_mem hg,Finset.card_insert_of_notMem s.right_free,s.pair_card]

/-- Exit 1. If the foreign native row can buy its true native with the
foreign anchor and an actual unused tail, the funded-triple layout closes. -/
theorem foreign_spare_strict (h : DistinctOverlap11 v x y r p q)
    (hno : ¬ HasCompleteEFX v) {T : Finset Good} {u w : Good}
    (s : FundedTripleStock v x y T {r,q} u w) :
    value v 3 ({u,x} : Finset Good) < v 3 y := by
  by_contra! hpay
  exact hno (s.foreign_funded hpay)

/-- Exit 2 gives a named strict surplus comparison for each unused tail.
The padded packet is always the physical edge {r,q}, distinct from {r,p}. -/
theorem mate_spare_surplus_strict (h : DistinctOverlap11 v x y r p q)
    (hno : ¬ HasCompleteEFX v) {T : Finset Good} {u w : Good}
    (s : FundedTripleStock v x y T {r,q} u w) (hpT : p ∈ T) :
    v 1 x + v 1 u < value v 1 ({r,q} : Finset Good) := by
  by_contra! hmargin
  by_cases horder : v 1 w ≤ v 1 u
  · apply hno (s.padding_complete hmargin horder ?_ (h.padded_pair_foreign_heads s))
    intro g hg
    exact (h.padded_pair_zero_heads s hpT g hg).trans s.triple_funded
  · have horder' : v 1 u ≤ v 1 w := (lt_of_not_ge horder).le
    apply hno (s.swapPads.padding_complete
      (hmargin.trans (add_le_add_right horder' _)) horder' ?_
      (h.padded_pair_foreign_heads s.swapPads))
    intro g hg
    exact (h.padded_pair_zero_heads s.swapPads hpT g hg).trans s.triple_funded

/-- Exit 3 gives the strict thin-width guard at the funded row. Both
foreign-anchor mixed heads are separately paid using the strict comparisons
left by Exits 1 and 2. -/
theorem private_margin_strict (h : DistinctOverlap11 v x y r p q)
    (hno : ¬ HasCompleteEFX v) {T : Finset Good} {u w : Good}
    (s : FundedTripleStock v x y T {r,q} u w) (hpT : p ∈ T) :
    value v 0 T < v 0 x + max (v 0 u) (v 0 w) := by
  by_contra! hmargin
  have hu1 := h.mate_spare_surplus_strict hno s hpT
  have hw1 := h.mate_spare_surplus_strict hno s.swapPads hpT
  have hu3 := h.foreign_spare_strict hno s
  have hw3 := h.foreign_spare_strict hno s.swapPads
  apply hno (s.native_three_complete ?_ ?_ ?_)
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact (add_le_add_right (le_max_left _ _) _).trans hmargin
    · have he : a = w := Finset.mem_singleton.mp ha
      subst a
      exact (add_le_add_right (le_max_right _ _) _).trans hmargin
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hu1.le
    · have he : a = w := Finset.mem_singleton.mp ha
      subst a
      exact hw1.le
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simpa [value,(mem_pureGoods.mp s.left_pure).1,add_comm] using hu3.le
    · have he : a = w := Finset.mem_singleton.mp ha
      subst a
      simpa [value,(mem_pureGoods.mp s.right_pure).1,add_comm] using hw3.le

/-- The apparent raw overage is discharged by the manuscript's single
nonrecursive mirror: replace physical p by the strictly dearer q at row 1.
The new triple and the reserve are {q}+tails and the distinct edge {r,p}. -/
theorem private_raw_strict (h : DistinctOverlap11 v x y r p q)
    (hno : ¬ HasCompleteEFX v) {T : Finset Good} {u w : Good}
    (s : FundedTripleStock v x y T {r,q} u w)
    (hT : T ⊆ pureGoods x y \ ({r,q} : Finset Good)) (hpT : p ∈ T) :
    value v 1 T < value v 1 ({r,q} : Finset Good) := by
  classical
  by_contra! hraw
  let T' := insert q (T.erase p)
  have hqT : q ∉ T := fun ht => (Finset.mem_sdiff.mp (hT ht)).2 (by simp)
  have hqErase : q ∉ T.erase p := fun hh => hqT (Finset.mem_of_mem_erase hh)
  have hT' : T' ⊆ pureGoods x y \ ({r,p} : Finset Good) := by
    intro g hg
    rcases Finset.mem_insert.mp hg with rfl | hg
    · exact Finset.mem_sdiff.mpr ⟨h.q_pure,by simp [h.rq_ne.symm,h.pq_ne.symm]⟩
    · have hgT := hT (Finset.mem_of_mem_erase hg)
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hgT).1,?_⟩
      have hgr : g ≠ r := fun he => (Finset.mem_sdiff.mp hgT).2 (by simp [he])
      simp [hgr,(Finset.mem_erase.mp hg).1]
  have hTc' : T'.card = 3 := by
    rw [Finset.card_insert_of_notMem hqErase,Finset.card_erase_of_mem hpT,s.triple_card]
  have hpM : p ∈ pureGoods x y \ ({r,q} : Finset Good) :=
    Finset.mem_sdiff.mpr ⟨h.p_pure,by simp [h.rp_ne.symm,h.pq_ne]⟩
  have hprivate : v 1 p < v 1 q := h.private_one_dominates hpM
  have hpromote : value v 1 T < value v 1 T' := by
    have hp := value_erase v 1 p T hpT
    have hq := value_insert v 1 q (T.erase p) hqErase
    change value v 1 T < value v 1 (insert q (T.erase p))
    linarith
  have hpay : v 1 x ≤ value v 1 T' :=
    h.strict_one.le.trans (hraw.trans hpromote.le)
  have hpay' : swapNativeVal v 0 x ≤ value (swapNativeVal v) 0 T' := by
    simpa [swapNativeVal,value,Equiv.swap_apply_def] using hpay
  obtain ⟨a,b,s'⟩ := exists_funded_triple_stock h.swap.nonnegative h.distinct
    h.swap.favorite hT' hTc' h.swap.rq_paid hpay'
    (h.swap.complement_pair_caps (mem_paidSupport.mpr ⟨1,h.swap.rq_paid⟩))
  have homit : (pureGoods x y \ ({r,p} : Finset Good)) \ T' =
      (pureGoods x y \ ({r,q} : Finset Good)) \ T := by
    ext g
    simp only [T',Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,Finset.mem_erase]
    aesop
  have hpads : ({a,b} : Finset Good) = {u,w} := by
    rw [← SharedReserveCore.pool_omission_pair s',← SharedReserveCore.pool_omission_pair s]
    exact homit
  have huLow := h.mate_spare_surplus_strict hno s hpT
  have hwLow := h.mate_spare_surplus_strict hno s.swapPads hpT
  have hraw' : value (swapNativeVal v) 0 ({r,p} : Finset Good) ≤
      value (swapNativeVal v) 0 T' := by
    have hcap := (h.unique_one_lt {r,p} h.rp_paid.1 h.rp_paid.2.1 h.edges_distinct).le
    simpa [swapNativeVal,value,Equiv.swap_apply_def] using hcap.trans hpay
  have hmargin' : ∀ c ∈ ({a,b} : Finset Good),
      swapNativeVal v 0 x + swapNativeVal v 0 c ≤ value (swapNativeVal v) 0 T' := by
    intro c hc
    rw [hpads] at hc
    have hcLow : v 1 x + v 1 c < value v 1 ({r,q} : Finset Good) := by
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact huLow
      · have he : c = w := Finset.mem_singleton.mp hc
        simpa only [he] using hwLow
    simpa [swapNativeVal,value,Equiv.swap_apply_def] using hcLow.le.trans (hraw.trans hpromote.le)
  apply hno
  apply unpermute_rows_complete_efx (Equiv.swap (0 : Agent) 1)
  apply s'.high_funding_complete hraw' hmargin'
  intro c hc
  rcases Finset.mem_insert.mp hc with rfl | hc
  · exact h.swap.padded_pair_foreign_heads s'.swapPads
  · have he : c = b := Finset.mem_singleton.mp hc
    subst c
    exact h.swap.padded_pair_foreign_heads s'

/-- Every actual head of the width stays in the complement of the paid
other edge; a foreign native refusal is the already proved funded-triple
exit with that exact physical head. -/
theorem private_width_foreign_heads (h : DistinctOverlap11 v x y r p q)
    (hno : ¬ HasCompleteEFX v) {T : Finset Good} {u w : Good}
    (s : FundedTripleStock v x y T {r,q} u w)
    (hT : T ⊆ pureGoods x y \ ({r,q} : Finset Good)) :
    HeadBound v 3 (insert w T) (v 3 y) := by
  have hw := (SharedReserveCore.spare_in_pool s).2
  intro g hg
  apply h.native_three_cap_foreign hno (mem_paidSupport.mpr ⟨1,h.rq_paid⟩)
    3 (by simp) ((insert w T).erase g)
  · intro a ha
    rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase ha) with rfl | ha
    · exact (Finset.mem_sdiff.mp hw).1
    · exact hT ha
  · rw [Finset.card_erase_of_mem hg,
      Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hw).2,s.triple_card]

/-- Finish the original-price width market in either physical tail order.
The actual paid receipt at row 1 buys the width; it is never replaced by
an unjustified native head bound. -/
theorem private_top_width_complete (h : DistinctOverlap11 v x y r p q)
    (hno : ¬ HasCompleteEFX v) {T : Finset Good} {u w : Good}
    (s : FundedTripleStock v x y T {r,q} u w)
    (hT : TopPhysicalSubset v 0 (pureGoods x y \ ({r,q} : Finset Good)) 3 T)
    (horder : v 0 w ≤ v 0 u) : HasCompleteEFX v := by
  have hpT := h.private_mem_top hT
  have hthin : value v 0 T ≤ v 0 x + v 0 u := by
    simpa only [max_eq_left horder] using (h.private_margin_strict hno s hpT).le
  have hspare_surplus := h.mate_spare_surplus_strict hno s.swapPads hpT
  have hraw := (h.private_raw_strict hno s hT.subset hpT).le
  have hw := (SharedReserveCore.spare_in_pool s).2
  apply s.thin_complete hthin
    (hT.wide_heads (Finset.mem_sdiff.mp hw).1 (Finset.mem_sdiff.mp hw).2)
  · exact h.unique_pair_small_spare_width hT.subset hT.card
      (Finset.mem_sdiff.mp hw).2 hspare_surplus _ s.pair_funded hraw
  · exact h.private_width_foreign_heads hno s hT.subset

/-- The funded-private entrance of the 1+1 distinct-overlap manuscript,
at the original prices. Maximizing inside the other edge's complement
keeps the funded private leaf and chooses its two greatest physical tails. -/
theorem funded_private_zero_complete (h : DistinctOverlap11 v x y r p q)
    {U : Finset Good} (hU : U ⊆ pureGoods x y \ ({r,q} : Finset Good))
    (hUc : U.card = 3) (hpay : v 0 x ≤ value v 0 U) : HasCompleteEFX v := by
  classical
  by_contra hno
  have hMc : (pureGoods x y \ ({r,q} : Finset Good)).card = 5 := by
    rw [Finset.card_sdiff_of_subset h.rq_paid.1,pureGoods_card h.distinct,h.rq_paid.2.1]
  obtain ⟨T,hT⟩ := exists_top_physical_subset v 0
    (pureGoods x y \ ({r,q} : Finset Good)) 3 (by rw [hMc]; decide)
  have hTpay : v 0 x ≤ value v 0 T := hpay.trans (hT.greatest U hU hUc)
  obtain ⟨u,w,s⟩ := exists_funded_triple_stock h.nonnegative h.distinct h.favorite
    hT.subset hT.card h.rq_paid hTpay
    (h.complement_pair_caps (mem_paidSupport.mpr ⟨1,h.rq_paid⟩))
  by_cases horder : v 0 w ≤ v 0 u
  · exact hno (h.private_top_width_complete hno s hT horder)
  · exact hno (h.private_top_width_complete hno s.swapPads hT (lt_of_not_ge horder).le)

end DistinctOverlap11

/-- Original-price completion for the exact two distinct singleton-leaf
edges. The funded-private inlet and its row mirror are proved above; its
complement ends at the precise dominant-mark exit already excluded here.
There is no completion parameter in this theorem. -/
theorem star11_distinct_overlap_complete
    {v : Valuation} {x y r p q : Good}
    (h : DistinctOverlap11 v x y r p q)
    (hnd : ∀ a b, ¬ DominantMarks v x y a b) : HasCompleteEFX v := by
  classical
  by_cases hzero : ∃ T : Finset Good,
      T ⊆ DistinctOverlap11.tails x y r p q ∧ T.card = 2 ∧
      v 0 x ≤ value v 0 (insert p T)
  · obtain ⟨T,hT,hTc,hpay⟩ := hzero
    have hpT : p ∉ T := by
      intro hp
      have hm := hT hp
      simp [DistinctOverlap11.tails] at hm
    apply h.funded_private_zero_complete (U := insert p T)
    · rw [h.pool_rq]
      exact Finset.insert_subset_insert p hT
    · rw [Finset.card_insert_of_notMem hpT,hTc]
    · exact hpay
  by_cases hone : ∃ T : Finset Good,
      T ⊆ DistinctOverlap11.tails x y r p q ∧ T.card = 2 ∧
      v 1 x ≤ value v 1 (insert q T)
  · obtain ⟨T,hT,hTc,hpay⟩ := hone
    have hqT : q ∉ T := by
      intro hq
      have hm := hT hq
      simp [DistinctOverlap11.tails] at hm
    apply unpermute_rows_complete_efx (Equiv.swap (0 : Agent) 1)
    apply h.swap.funded_private_zero_complete (U := insert q T)
    · rw [h.pool_rp]
      exact Finset.insert_subset_insert q hT
    · rw [Finset.card_insert_of_notMem hqT,hTc]
    · simpa [swapNativeVal,value,Equiv.swap_apply_def] using hpay
  apply h.no_funded_private_complete hnd
  · intro T hT hTc
    exact lt_of_not_ge (fun hpay => hzero ⟨T,hT,hTc,hpay⟩)
  · intro T hT hTc
    exact lt_of_not_ge (fun hpay => hone ⟨T,hT,hTc,hpay⟩)

/-!
Residual 1+1 normalization. The concrete distinct-overlap theorem above
is applied after reordering only rows. The two physical edges stay distinct.
-/



/-- In a common-hub support a singleton native leaf market specifies the
unique paid physical pair at that row. -/
theorem star11_paid_iff_of_leaf_eq
    {v : Valuation} {x y r p : Good} {i : Agent}
    (hstar : ∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), r ∈ P)
    (hleaf : starLeaves v x y r i = {p}) :
    ∀ P, NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i P ↔
      P = {r,p} := by
  classical
  have hpMem : p ∈ starLeaves v x y r i := by rw [hleaf]; simp
  have hpPaid := (mem_starLeaves.mp hpMem).2.2
  intro P
  constructor
  · intro hP
    have hrP := hstar P (mem_paidSupport.mpr ⟨i,hP⟩)
    obtain ⟨a,b,hab,hPab⟩ := Finset.card_eq_two.mp hP.2.1
    have hrab : r = a ∨ r = b := by
      simpa only [hPab,Finset.mem_insert,Finset.mem_singleton] using hrP
    rcases hrab with hra | hrb
    · subst a
      have hbL : b ∈ pureGoods x y := hP.1 (by rw [hPab]; simp)
      have hbMem : b ∈ starLeaves v x y r i := by
        apply mem_starLeaves.mpr
        refine ⟨hbL,hab.symm,?_⟩
        simpa only [hPab] using hP
      have hbp : b = p := by
        rw [hleaf] at hbMem
        exact Finset.mem_singleton.mp hbMem
      simpa only [hbp] using hPab
    · subst b
      have haL : a ∈ pureGoods x y := hP.1 (by rw [hPab]; simp)
      have haMem : a ∈ starLeaves v x y r i := by
        apply mem_starLeaves.mpr
        refine ⟨haL,hab,?_⟩
        rw [Finset.pair_comm r a]
        simpa only [hPab] using hP
      have hap : a = p := by
        rw [hleaf] at haMem
        exact Finset.mem_singleton.mp haMem
      calc
        P = {a,r} := hPab
        _ = {r,p} := by rw [hap,Finset.pair_comm p r]
  · intro hP
    rw [hP]
    exact hpPaid

/-- Untiedness is used at the actual pure physical pair; no surrogate
or synthetic price supplies the positive native surplus. -/
theorem star11_paid_strict
    {v : Valuation} {x y : Good} (ctx : StrictContext v x y)
    {i : Agent} {P : Finset Good}
    (hP : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i P) :
    v i (twoClanAnchors x y i) < value v i P := by
  have hnotPure : twoClanAnchors x y i ∉ pureGoods x y := by
    fin_cases i <;> simp [twoClanAnchors,mem_pureGoods]
  have hnotP : twoClanAnchors x y i ∉ P := fun hm => hnotPure (hP.1 hm)
  have hne := ctx.untied i P hnotP
  by_contra! hnot
  exact hne (le_antisymm hP.2.2 hnot)

/-- Exact `StarResidualCase` hypotheses, followed only by the two native
leaf counts at a common physical hub.  The excluded shared-hub exit proves
that the singleton leaves, and hence the actual paid pairs, are distinct.
Only row order is normalized: physical labels and the fixed favorite tie
order are unchanged. -/
theorem star_residual_11_complete
    (v : Valuation) (x y : Good) (ctx : StrictContext v x y)
    (hcross : ¬ CrossStaffed v (twoClanAnchors x y) (pureGoods x y))
    (hown : ∀ i, ¬ OwnInternalMatching v (twoClanAnchors x y) (pureGoods x y) i)
    (hne : (paidSupport v (twoClanAnchors x y) (pureGoods x y)).Nonempty)
    (hinter : IntersectingSupport v x y)
    (hcommon : ¬ CommonPaidEdge v x y)
    (hnd : ∀ a b, ¬ DominantMarks v x y a b)
    (hboth : ¬ BothClansPaid v x y)
    (hshared : ¬ SharedSmallHull v x y)
    (hsmall : ¬ SmallSharedStar v x y)
    (hhub : ¬ SharedHubPair v x y)
    (hrow : ¬ OnePaidRow v x y)
    (hstar : ∃ a : Good,
      ∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), a ∈ P)
    (hcounts : ∃ (r : Good) (i : Agent),
      (∀ P ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), r ∈ P) ∧
      (starLeaves v x y r i).card = 1 ∧
      (starLeaves v x y r (clanMate i)).card = 1) :
    HasCompleteEFX v := by
  classical
  obtain ⟨r,i,hrStar,hiCount,hmCount⟩ := hcounts
  obtain ⟨p,hpLeaf⟩ := Finset.card_eq_one.mp hiCount
  obtain ⟨q,hqLeaf⟩ := Finset.card_eq_one.mp hmCount
  have hpMem : p ∈ starLeaves v x y r i := by rw [hpLeaf]; simp
  have hqMem : q ∈ starLeaves v x y r (clanMate i) := by rw [hqLeaf]; simp
  obtain ⟨hpPure,hpr,hEi⟩ := mem_starLeaves.mp hpMem
  obtain ⟨hqPure,hqr,hEm⟩ := mem_starLeaves.mp hqMem
  have hrPure : r ∈ pureGoods x y := hEi.1 (by simp)
  have hpq : p ≠ q := by
    intro heq
    subst q
    exact hhub ⟨i,r,p,hrPure,hpPure,hpr.symm,hEi,hEm,hrStar⟩
  have hedges : ({r,p} : Finset Good) ≠ {r,q} := by
    intro heq
    have hpIn : p ∈ ({r,q} : Finset Good) := by rw [← heq]; simp
    rcases Finset.mem_insert.mp hpIn with hpr' | hpq'
    · exact hpr hpr'
    · exact hpq (Finset.mem_singleton.mp hpq')
  have hiPaid := star11_paid_iff_of_leaf_eq hrStar hpLeaf
  have hmPaid := star11_paid_iff_of_leaf_eq hrStar hqLeaf
  have hiStrict := star11_paid_strict ctx hEi
  have hmStrict := star11_paid_strict ctx hEm
  let ρ := cutterOrder i
  let w : Valuation := fun j g => v (ρ j) g
  let a := twoClanAnchors x y i
  let b := twoClanAnchors x y (oppositeRow i)
  have hnat (j : Agent) : twoClanAnchors x y (ρ j) = twoClanAnchors a b j :=
    congrFun (cutterOrder_native x y i) j
  have hwn : Nonnegative w := fun j g => ctx.nonnegative (ρ j) g
  have hwp : ∀ j, Favorite w j (twoClanAnchors a b j) := by
    intro j g
    change v (ρ j) g ≤ v (ρ j) (twoClanAnchors a b j)
    rw [← hnat j]
    exact ctx.favorite (ρ j) g
  have hA : ∀ P, NativePaidPair w (twoClanAnchors a b) (pureGoods a b) 0 P ↔
      P = {r,p} := by
    intro P
    apply (cutterOrder_paid_iff v x y i 0 P).trans
    simpa only [cutterOrder_zero] using hiPaid P
  have hB : ∀ P, NativePaidPair w (twoClanAnchors a b) (pureGoods a b) 1 P ↔
      P = {r,q} := by
    intro P
    apply (cutterOrder_paid_iff v x y i 1 P).trans
    simpa only [cutterOrder_one] using hmPaid P
  have hY : ∀ j : Agent, j = 2 ∨ j = 3 →
      ¬ ∃ P, NativePaidPair w (twoClanAnchors a b) (pureGoods a b) j P := by
    intro j hj hP
    obtain ⟨P,hP⟩ := hP
    have hjb : twoClanAnchors a b j = b := by rcases hj with rfl | rfl <;> rfl
    have hij : twoClanAnchors x y i ≠ twoClanAnchors x y (ρ j) := by
      rw [hnat j,hjb]
      exact oppositeRow_native ctx.distinct i
    exact opposite_clan_empty_of_not_both hboth hEi (ρ j) hij
      ⟨P,(cutterOrder_paid_iff v x y i j P).mp hP⟩
  have hs0 : w 0 a < value w 0 {r,p} := by
    simpa only [w,ρ,cutterOrder_zero,value,a] using hiStrict
  have hs1 : w 1 a < value w 1 {r,q} := by
    simpa only [w,ρ,cutterOrder_one,value,a,clanMate_native] using hmStrict
  have hconfig : DistinctOverlap11 w a b r p q := by
    refine ⟨hwn,oppositeRow_native ctx.distinct i,hwp,
      hpr.symm,hqr.symm,hpq,?_,?_,?_,hA,hB,hY,hs0,hs1⟩
    · simpa only [a,b,cutterOrder_pure] using hrPure
    · simpa only [a,b,cutterOrder_pure] using hpPure
    · simpa only [a,b,cutterOrder_pure] using hqPure
  have hwnd : ∀ u t, ¬ DominantMarks w a b u t := by
    intro u t hd
    apply hnd u t
    have hu : u ∈ pureGoods x y := by simpa only [a,b,cutterOrder_pure] using hd.left_pure
    have ht : t ∈ pureGoods x y := by simpa only [a,b,cutterOrder_pure] using hd.right_pure
    have hM : (Finset.univ : Finset Good) \ {a,b,u,t} =
        (Finset.univ : Finset Good) \ {x,y,u,t} := by
      calc
        _ = pureGoods a b \ {u,t} := by ext g; simp [pureGoods,and_assoc]
        _ = pureGoods x y \ {u,t} := by simp only [a,b,cutterOrder_pure]
        _ = _ := by ext g; simp [pureGoods,and_assoc]
    refine ⟨hu,ht,hd.distinct,?_⟩
    intro j
    have hj := hd.dominance (ρ.symm j)
    simpa only [w,value,hM,Equiv.apply_symm_apply] using hj
  exact unpermute_rows_complete_efx ρ (star11_distinct_overlap_complete hconfig hwnd)

end Pro22TwoClans

#print axioms Pro22TwoClans.star11_distinct_overlap_complete
#print axioms Pro22TwoClans.star_residual_11_complete
