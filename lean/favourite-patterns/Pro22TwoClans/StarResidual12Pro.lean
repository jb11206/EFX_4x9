import Pro22TwoClans.StarResidualInterfaceAstra
import Pro22TwoClans.SharedStarLargeCutter
import Pro22TwoClans.AdverseTripleReindex

/-!
# Star B: disjoint native paid-leaf markets of sizes one and two

SOURCE-ONLY: no Lean executable was available in the authoring environment.
Target: Lean 4.36.0; Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
Repository base: ed751d8c30a86b36077e87cc61cfd58cd191fbd1.
Only this file is added to the pinned repository.

Hand route:
* two-clans-complete-2plus2.md, one-empty-clan star / exact 2+1 leaf case;
* two-clans-same-clan-two-plus-one-distinct-hub-complete.md, restricted
  native cap3, cap4, and complementary five-bag paragraphs;
* two-clans-opposite-two-plus-one-triangle-distinct-hub.md, preliminary
  thin-width foreign-funding and surplus gates referenced by that chapter.

The proof stops at the hand route's first complementary-bag dichotomy:
its alternative is exactly DominantMarks, excluded by StarResidualCase.
No later common-r scalar construction is assumed or needed here.

Normalized physical support is A=0: {r,p},{r,q}; B=1: {r,s}; C=2,D=3:
no paid pure pair. The four marks r,p,q,s are distinct actual Fin 9 goods.
The final declaration retains every StarResidualCase hypothesis and adds
only a hub parameter and the native leaf-count alternative (1,2) or (2,1)
at rows (0,1). The other order uses an actual row swap. Thus the paid clan
is normalized to rows 0,1; no physical good or fixed tie order is changed.
Disjointness of the two native leaf sets is derived from the existing
no-shared-hub-pair hypothesis, and the given two-leaf market identifies
the hub in the original existential star premise.

Principal nonlocal proof dependencies (all from the pinned hand route):
* small_unpaid_pure_value; complement_pair_caps_of_intersecting;
  opposite_paid_clean_triple_complete; replace_clean_bank;
* exists_top_physical_subset; TopPhysicalSubset.rank / wide_heads;
  pure_triple_pair_spares; exists_funded_triple_stock;
* FundedTripleStock.foreign_funded / padding_complete /
  native_three_complete / thin_complete / high_funding_complete / swapPads;
* SharedReserveContext.pool_omission_pair / spare_in_pool;
  ScalarStock.transfer; swapNative_favorite; adverse_triple_market_at;
* complete_two_funded_banks; same_clan_paid_four_pair_at;
  paid_pair_clean_five_complete_or_dominant;
* cutterOrder_paid_iff / cutterOrder_support;
  unpermute_rows_complete_efx.
The rest is support membership, finite-set cardinality and value algebra,
finite maxima, and proof-producing arithmetic. Every head is a physical
Finset.erase; no deletion is dropped for having zero observer value.
The final export has no pending scalar or star completion argument.
-/


namespace Pro22TwoClans.StarResidual12Pro

open EFXThirdMethod.Foundation EFXFourThird

/-- Exact physical support after normalizing the two-leaf native row to 0
and the one-leaf native row to 1. No goods are relabeled. -/
structure Star12Context (v : Valuation) (x y r p q s : Good) : Prop where
  nonnegative : Nonnegative v
  distinct : x ≠ y
  favorite : ∀ i, Favorite v i (twoClanAnchors x y i)
  r_pure : r ∈ pureGoods x y
  p_pure : p ∈ pureGoods x y
  q_pure : q ∈ pureGoods x y
  s_pure : s ∈ pureGoods x y
  rp_ne : r ≠ p
  rq_ne : r ≠ q
  rs_ne : r ≠ s
  pq_ne : p ≠ q
  ps_ne : p ≠ s
  qs_ne : q ≠ s
  paid_zero : ∀ E : Finset Good,
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 E ↔
      E = {r,p} ∨ E = {r,q}
  paid_one : ∀ E : Finset Good,
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 E ↔ E = {r,s}
  foreign_unpaid : ∀ i : Agent, i = 2 ∨ i = 3 → ∀ E : Finset Good,
    ¬ NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i E

namespace Star12Context

variable {v : Valuation} {x y r p q s : Good}

theorem rp_paid (h : Star12Context v x y r p q s) :
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 {r,p} :=
  (h.paid_zero _).mpr (Or.inl rfl)

theorem rq_paid (h : Star12Context v x y r p q s) :
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 {r,q} :=
  (h.paid_zero _).mpr (Or.inr rfl)

theorem rs_paid (h : Star12Context v x y r p q s) :
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 {r,s} :=
  (h.paid_one _).mpr rfl

theorem native_funder (h : Star12Context v x y r p q s)
    {E : Finset Good}
    (hE : E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y)) :
    ∃ i : Agent, (i = 0 ∨ i = 1) ∧
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i E := by
  obtain ⟨i,hi⟩ := mem_paidSupport.mp hE
  fin_cases i
  · exact ⟨0,Or.inl rfl,hi⟩
  · exact ⟨1,Or.inr rfl,hi⟩
  · exact False.elim (h.foreign_unpaid 2 (Or.inl rfl) E hi)
  · exact False.elim (h.foreign_unpaid 3 (Or.inr rfl) E hi)

theorem family (h : Star12Context v x y r p q s)
    {E : Finset Good}
    (hE : E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y)) :
    E = {r,p} ∨ E = {r,q} ∨ E = {r,s} := by
  obtain ⟨i,hi,hpaid⟩ := h.native_funder hE
  rcases hi with rfl | rfl
  · rcases (h.paid_zero E).mp hpaid with he | he
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
  · exact Or.inr (Or.inr ((h.paid_one E).mp hpaid))

theorem star (h : Star12Context v x y r p q s) :
    ∀ E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), r ∈ E := by
  intro E hE
  rcases h.family hE with he | he | he <;> rw [he] <;> simp

theorem intersect (h : Star12Context v x y r p q s) :
    ∀ E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
    ∀ F ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
      ∃ g, g ∈ E ∧ g ∈ F := by
  intro E hE F hF
  exact ⟨r,h.star E hE,h.star F hF⟩

theorem clean_pair_caps (h : Star12Context v x y r p q s)
    {E : Finset Good}
    (hE : E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y)) :
    PureCap v (twoClanAnchors x y) (pureGoods x y \ E) 2 :=
  complement_pair_caps_of_intersecting h.nonnegative h.distinct h.intersect hE

theorem restricted_pair_caps (h : Star12Context v x y r p q s)
    (i : Agent) (P : Finset Good) (hPL : P ⊆ pureGoods x y)
    (hr : r ∉ P) (hc : P.card ≤ 2) :
    value v i P ≤ v i (twoClanAnchors x y i) := by
  apply small_unpaid_pure_value h.nonnegative h.favorite i P hPL hc
  intro hpaid
  exact hr (h.star P (mem_paidSupport.mpr ⟨i,hpaid⟩))

theorem foreign_pair_caps (h : Star12Context v x y r p q s)
    (i : Agent) (hi : i = 2 ∨ i = 3) (P : Finset Good)
    (hPL : P ⊆ pureGoods x y) (hc : P.card ≤ 2) :
    value v i P ≤ v i y := by
  have hnat : twoClanAnchors x y i = y := by rcases hi with rfl | rfl <;> rfl
  simpa only [hnat] using
    small_unpaid_pure_value h.nonnegative h.favorite i P hPL hc
      (h.foreign_unpaid i hi P)

/-- The direct opposite-clan outlet caps every outside-hub triple
missing one of the three physical leaves. Smaller sets use their literal
native pair caps, including observer-zero singleton prices. -/
theorem foreign_three_caps (h : Star12Context v x y r p q s)
    (hno : ¬ HasCompleteEFX v) (i : Agent) (hi : i = 2 ∨ i = 3)
    (T : Finset Good) (hTL : T ⊆ pureGoods x y) (hr : r ∉ T)
    (hmiss : p ∉ T ∨ q ∉ T ∨ s ∉ T) (hc : T.card ≤ 3) :
    value v i T ≤ v i y := by
  by_cases hs : T.card ≤ 2
  · exact h.foreign_pair_caps i hi T hTL hs
  by_contra! hbad
  have hnat : twoClanAnchors x y i = y := by rcases hi with rfl | rfl <;> rfl
  have hpay : v i (twoClanAnchors x y i) ≤ value v i T := by
    simpa only [hnat] using hbad.le
  have pool (a : Good) (ha : a ∉ T) : T ⊆ pureGoods x y \ ({r,a} : Finset Good) := by
    intro g hg
    refine Finset.mem_sdiff.mpr ⟨hTL hg,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (he | he)
    · exact hr (he ▸ hg)
    · exact ha (he ▸ hg)
  have exit (j : Agent) (hj : j = 0 ∨ j = 1) (E : Finset Good)
      (hE : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j E)
      (hT : T ⊆ pureGoods x y \ E) : False := by
    apply hno
    apply opposite_paid_clean_triple_complete h.nonnegative h.distinct h.favorite
      h.intersect hpay hE ?_ hT (by omega)
    have hnj : twoClanAnchors x y j = x := by rcases hj with rfl | rfl <;> rfl
    simpa only [hnat,hnj] using h.distinct.symm
  rcases hmiss with hp | hq | hs
  · exact exit 0 (Or.inl rfl) {r,p} h.rp_paid (pool p hp)
  · exact exit 0 (Or.inl rfl) {r,q} h.rq_paid (pool q hq)
  · exact exit 1 (Or.inr rfl) {r,s} h.rs_paid (pool s hs)

theorem rs_below_zero (h : Star12Context v x y r p q s) :
    value v 0 ({r,s} : Finset Good) < v 0 x := by
  by_contra! hpay
  have hp : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 {r,s} :=
    ⟨h.rs_paid.1,h.rs_paid.2.1,hpay⟩
  rcases (h.paid_zero {r,s}).mp hp with he | he
  · have hs : s ∈ ({r,p} : Finset Good) := by rw [← he]; simp
    simpa [h.rs_ne.symm,h.ps_ne.symm] using hs
  · have hs : s ∈ ({r,q} : Finset Good) := by rw [← he]; simp
    simpa [h.rs_ne.symm,h.qs_ne.symm] using hs

theorem rp_below_one (h : Star12Context v x y r p q s) :
    value v 1 ({r,p} : Finset Good) < v 1 x := by
  by_contra! hpay
  have hp : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 {r,p} :=
    ⟨h.rp_paid.1,h.rp_paid.2.1,hpay⟩
  have he := (h.paid_one {r,p}).mp hp
  have hp' : p ∈ ({r,s} : Finset Good) := by rw [← he]; simp
  simpa [h.rp_ne.symm,h.ps_ne] using hp'

theorem rq_below_one (h : Star12Context v x y r p q s) :
    value v 1 ({r,q} : Finset Good) < v 1 x := by
  by_contra! hpay
  have hp : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 {r,q} :=
    ⟨h.rq_paid.1,h.rq_paid.2.1,hpay⟩
  have he := (h.paid_one {r,q}).mp hp
  have hq' : q ∈ ({r,s} : Finset Good) := by rw [← he]; simp
  simpa [h.rq_ne.symm,h.qs_ne] using hq'

end Star12Context

/-- Two distinct paid leaves identify the physical hub supplied by the
exact residual hypothesis. This avoids adding a stronger hub assumption
to the exported theorem. -/
theorem star_of_two_native_leaves
    {v : Valuation} {x y r : Good}
    (hstar : ∃ a : Good,
      ∀ E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), a ∈ E)
    (hzero : (starLeaves v x y r 0).card = 2) :
    ∀ E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), r ∈ E := by
  classical
  obtain ⟨p,q,hpq,hEq⟩ := Finset.card_eq_two.mp hzero
  have hp : p ∈ starLeaves v x y r 0 := by rw [hEq]; simp
  have hq : q ∈ starLeaves v x y r 0 := by rw [hEq]; simp
  obtain ⟨a,ha⟩ := hstar
  have hap := ha {r,p} (mem_paidSupport.mpr ⟨0,(mem_starLeaves.mp hp).2.2⟩)
  have haq := ha {r,q} (mem_paidSupport.mpr ⟨0,(mem_starLeaves.mp hq).2.2⟩)
  have har : a = r := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hap haq
    rcases hap with har | hap
    · exact har
    rcases haq with har | haq
    · exact har
    · exact False.elim (hpq (hap.symm.trans haq))
  simpa only [har] using ha

theorem native_leaves_disjoint
    {v : Valuation} {x y r : Good}
    (hstar : ∀ E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), r ∈ E)
    (hshared : ¬ SharedHubPair v x y) :
    Disjoint (starLeaves v x y r 0) (starLeaves v x y r 1) := by
  apply Finset.disjoint_left.mpr
  intro a ha hb
  obtain ⟨haL,har,hA⟩ := mem_starLeaves.mp ha
  obtain ⟨_,_,hB⟩ := mem_starLeaves.mp hb
  have hrL : r ∈ pureGoods x y := hA.1 (by simp)
  exact hshared ⟨0,r,a,hrL,haL,har.symm,hA,hB,hstar⟩

theorem paid_pair_at_star_hub
    {v : Valuation} {x y r : Good}
    (hstar : ∀ E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), r ∈ E)
    {i : Agent} {E : Finset Good}
    (hE : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i E) :
    ∃ a, a ∈ starLeaves v x y r i ∧ E = {r,a} := by
  classical
  have hrE := hstar E (mem_paidSupport.mpr ⟨i,hE⟩)
  have hc : (E.erase r).card = 1 := by
    rw [Finset.card_erase_of_mem hrE,hE.2.1]
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hc
  have haErase : a ∈ E.erase r := by rw [ha]; simp
  have haE := Finset.mem_of_mem_erase haErase
  have hEq : E = {r,a} := by
    calc
      E = insert r (E.erase r) := (Finset.insert_erase hrE).symm
      _ = {r,a} := by rw [ha]
  refine ⟨a,mem_starLeaves.mpr ⟨hE.1 haE,(Finset.mem_erase.mp haErase).1,?_⟩,hEq⟩
  simpa only [← hEq] using hE

/-- Extract the literal r,p,q,s support. Its hypotheses are consequences
of the exact residual arguments and the two specified native leaf counts. -/
theorem context_of_native_leaf_counts
    {v : Valuation} {x y r : Good} (ctx : StrictContext v x y)
    (hboth : ¬ BothClansPaid v x y)
    (hshared : ¬ SharedHubPair v x y)
    (hstar : ∃ a : Good,
      ∀ E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), a ∈ E)
    (hzero : (starLeaves v x y r 0).card = 2)
    (hone : (starLeaves v x y r 1).card = 1) :
    ∃ p q s : Good, Star12Context v x y r p q s := by
  classical
  have hub := star_of_two_native_leaves hstar hzero
  have hdisj := native_leaves_disjoint hub hshared
  obtain ⟨p,q,hpq,hzeroEq⟩ := Finset.card_eq_two.mp hzero
  obtain ⟨s,honeEq⟩ := Finset.card_eq_one.mp hone
  have hp : p ∈ starLeaves v x y r 0 := by rw [hzeroEq]; simp
  have hq : q ∈ starLeaves v x y r 0 := by rw [hzeroEq]; simp
  have hs : s ∈ starLeaves v x y r 1 := by rw [honeEq]; simp
  obtain ⟨hpL,hpr,hpPaid⟩ := mem_starLeaves.mp hp
  obtain ⟨hqL,hqr,hqPaid⟩ := mem_starLeaves.mp hq
  obtain ⟨hsL,hsr,hsPaid⟩ := mem_starLeaves.mp hs
  have hrL : r ∈ pureGoods x y := hpPaid.1 (by simp)
  have hps : p ≠ s := by
    intro he
    exact Finset.disjoint_left.mp hdisj hp (he.symm ▸ hs)
  have hqs : q ≠ s := by
    intro he
    exact Finset.disjoint_left.mp hdisj hq (he.symm ▸ hs)
  refine ⟨p,q,s,ctx.nonnegative,ctx.distinct,ctx.favorite,hrL,hpL,hqL,hsL,
    hpr.symm,hqr.symm,hsr.symm,hpq,hps,hqs,?_,?_,?_⟩
  · intro E
    constructor
    · intro hE
      obtain ⟨a,ha,hEa⟩ := paid_pair_at_star_hub hub hE
      rw [hzeroEq] at ha
      rcases Finset.mem_insert.mp ha with he | he
      · exact Or.inl (by simpa only [he] using hEa)
      · exact Or.inr (by simpa only [Finset.mem_singleton.mp he] using hEa)
    · rintro (he | he)
      · simpa only [he] using hpPaid
      · simpa only [he] using hqPaid
  · intro E
    constructor
    · intro hE
      obtain ⟨a,ha,hEa⟩ := paid_pair_at_star_hub hub hE
      rw [honeEq] at ha
      simpa only [Finset.mem_singleton.mp ha] using hEa
    · intro he
      simpa only [he] using hsPaid
  · intro i hi E hE
    exact hboth ⟨⟨0,Or.inl rfl,{r,p},hpPaid⟩,⟨i,hi,E,hE⟩⟩

end Pro22TwoClans.StarResidual12Pro

namespace Pro22TwoClans.StarResidual12Pro

open EFXThirdMethod.Foundation EFXFourThird

private theorem native_anchor_swap_astra (x y : Good) (i : Agent) :
    twoClanAnchors x y ((Equiv.swap (0 : Agent) 1) i) = twoClanAnchors x y i := by
  fin_cases i <;> simp [twoClanAnchors,Equiv.swap_apply_def]

private theorem swap_native_favorite_astra {v : Valuation} {x y : Good}
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i)) :
    ∀ i, Favorite (swapNativeVal v) i (twoClanAnchors x y i) := by
  intro i g
  change v ((Equiv.swap (0 : Agent) 1) i) g ≤ v ((Equiv.swap (0 : Agent) 1) i) (twoClanAnchors x y i)
  rw [← native_anchor_swap_astra x y i]
  exact hp _ g

theorem swap_native_paid_iff (v : Valuation) (x y : Good)
    (i : Agent) (E : Finset Good) :
    NativePaidPair (swapNativeVal v) (twoClanAnchors x y) (pureGoods x y) i E ↔
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y)
        ((Equiv.swap (0 : Agent) 1) i) E := by
  let e := Equiv.swap (0 : Agent) 1
  change (E ⊆ pureGoods x y ∧ E.card = 2 ∧
    v (e i) (twoClanAnchors x y i) ≤ value v (e i) E) ↔ _
  rw [← native_anchor_swap_astra x y i]
  rfl

theorem swap_native_support (v : Valuation) (x y : Good) :
    paidSupport (swapNativeVal v) (twoClanAnchors x y) (pureGoods x y) =
      paidSupport v (twoClanAnchors x y) (pureGoods x y) := by
  let e := Equiv.swap (0 : Agent) 1
  ext E
  simp only [mem_paidSupport,swap_native_paid_iff]
  constructor
  · rintro ⟨i,hi⟩
    exact ⟨e i,hi⟩
  · rintro ⟨i,hi⟩
    refine ⟨e.symm i,?_⟩
    change NativePaidPair v (twoClanAnchors x y) (pureGoods x y) (e (e.symm i)) E
    simpa only [Equiv.apply_symm_apply] using hi

theorem swap_native_leaves (v : Valuation) (x y r : Good) (i : Agent) :
    starLeaves (swapNativeVal v) x y r i =
      starLeaves v x y r ((Equiv.swap (0 : Agent) 1) i) := by
  ext a
  rw [mem_starLeaves,mem_starLeaves,swap_native_paid_iff]

theorem swap_strict_context {v : Valuation} {x y : Good}
    (ctx : StrictContext v x y) : StrictContext (swapNativeVal v) x y := by
  let e : Equiv.Perm Agent := Equiv.swap 0 1
  have hnat (i : Agent) : twoClanAnchors x y (e i) = twoClanAnchors x y i := by
    fin_cases i <;> simp [e,twoClanAnchors,Equiv.swap_apply_def]
  refine ⟨ctx.distinct,fun i g => ctx.nonnegative (e i) g,?_,?_⟩
  · intro i g hg
    change v (e i) g < v (e i) (twoClanAnchors x y i)
    rw [← hnat i]
    exact ctx.strict (e i) g (by simpa only [hnat i] using hg)
  · intro i T hT
    change v (e i) (twoClanAnchors x y i) ≠ value v (e i) T
    rw [← hnat i]
    exact ctx.untied (e i) T (by simpa only [hnat i] using hT)

/-- Normalize the other native row order by swapping rows 0 and 1.
The physical labels, every deletion, and the tie order are unchanged. -/
theorem swapped_context_of_native_leaf_counts
    {v : Valuation} {x y r : Good} (ctx : StrictContext v x y)
    (hboth : ¬ BothClansPaid v x y)
    (hshared : ¬ SharedHubPair v x y)
    (hstar : ∃ a : Good,
      ∀ E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), a ∈ E)
    (hzero : (starLeaves v x y r 0).card = 1)
    (hone : (starLeaves v x y r 1).card = 2) :
    ∃ p q s : Good, Star12Context (swapNativeVal v) x y r p q s := by
  let e : Equiv.Perm Agent := Equiv.swap 0 1
  have paid (i : Agent) (E : Finset Good) :
      NativePaidPair (swapNativeVal v) (twoClanAnchors x y) (pureGoods x y) i E ↔
        NativePaidPair v (twoClanAnchors x y) (pureGoods x y) (e i) E :=
    swap_native_paid_iff v x y i E
  have hboth' : ¬ BothClansPaid (swapNativeVal v) x y := by
    rintro ⟨⟨i,hi,E,hE⟩,⟨j,hj,F,hF⟩⟩
    have hi' : e i = 0 ∨ e i = 1 := by
      rcases hi with rfl | rfl <;> simp [e,Equiv.swap_apply_def]
    have hj' : e j = 2 ∨ e j = 3 := by
      rcases hj with rfl | rfl <;> simp [e,Equiv.swap_apply_def]
    exact hboth ⟨⟨e i,hi',E,(paid i E).mp hE⟩,
      ⟨e j,hj',F,(paid j F).mp hF⟩⟩
  have hshared' : ¬ SharedHubPair (swapNativeVal v) x y := by
    rintro ⟨i,a,b,ha,hb,hab,hA,hB,hStar⟩
    have hmate : e (clanMate i) = clanMate (e i) := by
      fin_cases i <;> simp [e,clanMate,Equiv.swap_apply_def]
    have hB' : NativePaidPair v (twoClanAnchors x y) (pureGoods x y)
        (clanMate (e i)) {a,b} := by
      simpa only [hmate] using (paid (clanMate i) {a,b}).mp hB
    have hStar' : ∀ E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), a ∈ E := by
      intro E hE
      apply hStar E
      rw [swap_native_support]
      exact hE
    exact hshared ⟨e i,a,b,ha,hb,hab,(paid i {a,b}).mp hA,hB',hStar'⟩
  have hstar' : ∃ a : Good,
      ∀ E ∈ paidSupport (swapNativeVal v) (twoClanAnchors x y) (pureGoods x y), a ∈ E := by
    simpa only [swap_native_support] using hstar
  apply context_of_native_leaf_counts (swap_strict_context ctx) hboth' hshared' hstar'
  · simpa [swap_native_leaves] using hone
  · simpa [swap_native_leaves] using hzero

theorem no_dominant_swap {v : Valuation} {x y : Good}
    (hnd : ∀ a b, ¬ DominantMarks v x y a b) :
    ∀ a b, ¬ DominantMarks (swapNativeVal v) x y a b := by
  let e : Equiv.Perm Agent := Equiv.swap 0 1
  intro a b hd
  apply hnd a b
  refine ⟨hd.left_pure,hd.right_pure,hd.distinct,?_⟩
  intro i
  have hh := hd.dominance (e.symm i)
  change value v (e (e.symm i)) ((Finset.univ : Finset Good) \ {x,y,a,b}) <
    max (v (e (e.symm i)) a) (v (e (e.symm i)) b) at hh
  simpa only [Equiv.apply_symm_apply] using hh

end Pro22TwoClans.StarResidual12Pro

namespace Pro22TwoClans.StarResidual12Pro

open EFXThirdMethod.Foundation EFXFourThird

namespace Star12Context

variable {v : Valuation} {x y r p q s : Good}

/-- A native private leaf strictly outranks every pure label outside its
two-leaf market. This is a paid/unpaid threshold comparison, without any
new price perturbation or change of physical tie order. -/
theorem zero_private_gt (h : Star12Context v x y r p q s)
    (a : Good) (ha : a = p ∨ a = q) (g : Good)
    (hg : g ∈ pureGoods x y \ ({r,p,q} : Finset Good)) :
    v 0 g < v 0 a := by
  have hgL := (Finset.mem_sdiff.mp hg).1
  have hgK := (Finset.mem_sdiff.mp hg).2
  have hgr : g ≠ r := fun he => hgK (by simp [he])
  have hgp : g ≠ p := fun he => hgK (by simp [he])
  have hgq : g ≠ q := fun he => hgK (by simp [he])
  have hrgL : ({r,g} : Finset Good) ⊆ pureGoods x y := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact h.r_pure
    · exact (Finset.mem_singleton.mp hb).symm ▸ hgL
  have hlow : value v 0 ({r,g} : Finset Good) < v 0 x := by
    by_contra! hpay
    have hp : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 {r,g} :=
      ⟨hrgL,by simp [hgr.symm],hpay⟩
    rcases (h.paid_zero {r,g}).mp hp with he | he
    · have hm : g ∈ ({r,p} : Finset Good) := by rw [← he]; simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm
      exact hm.elim hgr hgp
    · have hm : g ∈ ({r,q} : Finset Good) := by rw [← he]; simp
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm
      exact hm.elim hgr hgq
  simp only [value,Finset.sum_pair hgr.symm] at hlow
  rcases ha with rfl | rfl
  · have hp := h.rp_paid.2.2
    simp only [value,Finset.sum_pair h.rp_ne] at hp
    change v 0 x ≤ _ at hp
    linarith
  · have hp := h.rq_paid.2.2
    simp only [value,Finset.sum_pair h.rq_ne] at hp
    change v 0 x ≤ _ at hp
    linarith

theorem one_unique_pair_lt (h : Star12Context v x y r p q s)
    (P : Finset Good) (hP : P ⊆ pureGoods x y) (hc : P.card = 2)
    (hne : P ≠ ({r,s} : Finset Good)) : value v 1 P < v 1 x := by
  by_contra! hpay
  exact hne ((h.paid_one P).mp ⟨hP,hc,hpay⟩)

/-- Both atoms of the unique native paid pair outrank every outsider. -/
theorem one_mark_gt (h : Star12Context v x y r p q s)
    (a : Good) (ha : a = r ∨ a = s) (g : Good)
    (hg : g ∈ pureGoods x y \ ({r,s} : Finset Good)) :
    v 1 g < v 1 a := by
  have hgL := (Finset.mem_sdiff.mp hg).1
  have hgE := (Finset.mem_sdiff.mp hg).2
  have hgr : g ≠ r := fun he => hgE (by simp [he])
  have hgs : g ≠ s := fun he => hgE (by simp [he])
  have small (b : Good) (hb : b ∈ pureGoods x y) (hbg : b ≠ g) :
      v 1 b + v 1 g < v 1 x := by
    have hsub : ({b,g} : Finset Good) ⊆ pureGoods x y := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hb
      · exact (Finset.mem_singleton.mp hz).symm ▸ hgL
    have hneq : ({b,g} : Finset Good) ≠ ({r,s} : Finset Good) := by
      intro he
      exact hgE (by rw [← he]; simp)
    simpa only [value,Finset.sum_pair hbg] using
      h.one_unique_pair_lt {b,g} hsub (by simp [hbg]) hneq
  have hpaid := h.rs_paid.2.2
  simp only [value,Finset.sum_pair h.rs_ne] at hpaid
  change v 1 x ≤ _ at hpaid
  rcases ha with rfl | rfl
  · linarith [small s h.s_pure hgs.symm]
  · linarith [small r h.r_pure hgr.symm]

/-- A failed physical spare-surplus gate caps every wide head retaining
that spare. The sole uncapped candidate is deletion of the spare itself. -/
theorem one_unique_small_spare_width (h : Star12Context v x y r p q s)
    {T : Finset Good} {w : Good}
    (hT : T ⊆ pureGoods x y \ ({r,s} : Finset Good)) (hTc : T.card = 3)
    (hwT : w ∉ T) (hw : v 1 x + v 1 w < value v 1 ({r,s} : Finset Good))
    (b : ℝ) (hb : v 1 x ≤ b) (hTb : value v 1 T ≤ b) :
    HeadBound v 1 (insert w T) b := by
  have pair (a : Good) (ha : a ∈ T) (e : Good)
      (he : e ∈ pureGoods x y) (hea : e ≠ a) :
      v 1 e + v 1 a ≤ v 1 x := by
    have haM := hT ha
    have haL := (Finset.mem_sdiff.mp haM).1
    have haE := (Finset.mem_sdiff.mp haM).2
    have hsub : ({e,a} : Finset Good) ⊆ pureGoods x y := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact he
      · exact (Finset.mem_singleton.mp hz).symm ▸ haL
    have hneq : ({e,a} : Finset Good) ≠ ({r,s} : Finset Good) := by
      intro heq
      exact haE (by rw [← heq]; simp)
    simpa only [value,Finset.sum_pair hea] using
      (h.one_unique_pair_lt {e,a} hsub (by simp [hea]) hneq).le
  intro g hg
  by_cases hgw : g = w
  · subst g
    simpa [hwT] using hTb
  have hgT : g ∈ T := (Finset.mem_insert.mp hg).resolve_left hgw
  have hc : (T.erase g).card = 2 := by rw [Finset.card_erase_of_mem hgT,hTc]
  obtain ⟨a,c,hac,hEq⟩ := Finset.card_eq_two.mp hc
  have haT : a ∈ T := Finset.mem_of_mem_erase (by rw [hEq]; simp)
  have hcT : c ∈ T := Finset.mem_of_mem_erase (by rw [hEq]; simp)
  have hra : r ≠ a := fun he => (Finset.mem_sdiff.mp (hT haT)).2 (by simp [← he])
  have hsc : s ≠ c := fun he => (Finset.mem_sdiff.mp (hT hcT)).2 (by simp [← he])
  have hpa := pair a haT r h.r_pure hra
  have hqc := pair c hcT s h.s_pure hsc
  have hhead : (insert w T).erase g = insert w (T.erase g) := by
    ext z
    simp only [Finset.mem_erase,Finset.mem_insert]
    aesop
  rw [hhead,value_insert v 1 w (T.erase g)
    (fun hh => hwT (Finset.mem_of_mem_erase hh)),hEq]
  simp only [value,Finset.sum_pair hac]
  have hw' : v 1 x + v 1 w < v 1 r + v 1 s := by
    simpa only [value,Finset.sum_pair h.rs_ne] using hw
  linarith

theorem top_pq_mem (h : Star12Context v x y r p q s) {T : Finset Good}
    (hT : TopPhysicalSubset v 0 (pureGoods x y \ ({r,s} : Finset Good)) 3 T) :
    p ∈ T ∧ q ∈ T := by
  have private_mem (a b : Good) (ha : a = p ∨ a = q)
      (hab : a ≠ b) (hb : b = p ∨ b = q) : a ∈ T := by
    by_contra haT
    have hex : ∃ c, c ∈ T ∧ c ≠ b := by
      by_contra! hall
      have hsub : T ⊆ ({b} : Finset Good) := by
        intro c hc
        exact Finset.mem_singleton.mpr (hall c hc)
      have hh := Finset.card_le_card hsub
      rw [hT.card,Finset.card_singleton] at hh
      omega
    obtain ⟨c,hc,hcb⟩ := hex
    have hcM := hT.subset hc
    have hcL := (Finset.mem_sdiff.mp hcM).1
    have hcr : c ≠ r := fun he => (Finset.mem_sdiff.mp hcM).2 (by simp [he])
    have hca : c ≠ a := fun he => haT (he ▸ hc)
    have hcK : c ∉ ({r,p,q} : Finset Good) := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp_all
    have haM : a ∈ pureGoods x y \ ({r,s} : Finset Good) := by
      rcases ha with rfl | rfl
      · exact Finset.mem_sdiff.mpr ⟨h.p_pure,by simp [h.rp_ne.symm,h.ps_ne]⟩
      · exact Finset.mem_sdiff.mpr ⟨h.q_pure,by simp [h.rq_ne.symm,h.qs_ne]⟩
    exact (not_lt_of_ge (hT.rank hc haM haT))
      (h.zero_private_gt a ha c (Finset.mem_sdiff.mpr ⟨hcL,hcK⟩))
  exact ⟨private_mem p q (Or.inl rfl) h.pq_ne (Or.inr rfl),
    private_mem q p (Or.inr rfl) h.pq_ne.symm (Or.inl rfl)⟩

/-- The high-price mirror replaces the actual private p by the unique
row's strictly dearer private s, leaving both original physical spares.
The new complementary paid pair is exactly {r,p}. -/
theorem zero_mirror_high (h : Star12Context v x y r p q s)
    {T : Finset Good} {u w : Good} (stock : FundedTripleStock v x y T {r,s} u w)
    (hT : T ⊆ pureGoods x y \ ({r,s} : Finset Good)) (hpT : p ∈ T)
    (hlarge : value v 1 ({r,s} : Finset Good) < value v 1 T)
    (hu : v 1 x + v 1 u < value v 1 ({r,s} : Finset Good))
    (hw : v 1 x + v 1 w < value v 1 ({r,s} : Finset Good)) :
    HasCompleteEFX v := by
  let T' := insert s (T.erase p)
  have hrT : r ∉ T := fun ht => (Finset.mem_sdiff.mp (hT ht)).2 (by simp)
  have hsT : s ∉ T := fun ht => (Finset.mem_sdiff.mp (hT ht)).2 (by simp)
  have hsErase : s ∉ T.erase p := fun ht => hsT (Finset.mem_of_mem_erase ht)
  have hT'c : T'.card = 3 := by
    rw [Finset.card_insert_of_notMem hsErase,Finset.card_erase_of_mem hpT,stock.triple_card]
  have hT'price : value v 1 T < value v 1 T' := by
    have hOld := value_erase v 1 p T hpT
    have hNew := value_insert v 1 s (T.erase p) hsErase
    have hsp := h.one_mark_gt s (Or.inr rfl) p
      (Finset.mem_sdiff.mpr ⟨h.p_pure,by simp [h.rp_ne.symm,h.ps_ne]⟩)
    change value v 1 T < value v 1 (insert s (T.erase p))
    linarith
  have hT' : T' ⊆ pureGoods x y \ ({r,p} : Finset Good) := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact Finset.mem_sdiff.mpr ⟨h.s_pure,by simp [h.rs_ne.symm,h.ps_ne.symm]⟩
    · have haT := Finset.mem_of_mem_erase ha
      refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hT haT)).1,?_⟩
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro (he | he)
      · exact hrT (he ▸ haT)
      · exact (Finset.mem_erase.mp ha).1 he
  have huT : u ∉ T := fun ht => Finset.disjoint_left.mp stock.stock.disjoint ht
    (Finset.mem_insert_self _ _)
  have hwT : w ∉ T := fun ht => Finset.disjoint_left.mp stock.stock.disjoint ht
    (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have hsu : s ≠ u := fun he => stock.left_free (by simp [← he])
  have hsw : s ≠ w := fun he => stock.right_free (by simp [← he])
  have hpu : p ≠ u := fun he => huT (he ▸ hpT)
  have hpw : p ≠ w := fun he => hwT (he ▸ hpT)
  have hrs : r ≠ s := h.rs_ne
  have hps : p ≠ s := h.ps_ne
  have huF : u ∉ ({r,p} : Finset Good) := by
    have hur : u ≠ r := fun he => stock.left_free (by simp [he])
    simp [hur,hpu.symm]
  have hwF : w ∉ ({r,p} : Finset Good) := by
    have hwr : w ≠ r := fun he => stock.right_free (by simp [he])
    simp [hwr,hpw.symm]
  have hstock : ScalarStock (pureGoods x y) T' (insert u (insert w ({r,p} : Finset Good))) := by
    have hS : s ∈ insert u (insert w ({r,s} : Finset Good)) := by simp
    have hP : p ∈ insert s T := Finset.mem_insert_of_mem hpT
    have hh := ((stock.stock.transfer hS).symm.transfer hP).symm
    have ht : (insert s T).erase p = T' := by
      ext a
      simp only [T',Finset.mem_erase,Finset.mem_insert]
      aesop
    have he : insert p ((insert u (insert w ({r,s} : Finset Good))).erase s) =
        insert u (insert w ({r,p} : Finset Good)) := by
      ext a
      simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
      aesop
    simpa only [ht,he] using hh
  have hcap := h.clean_pair_caps (mem_paidSupport.mpr ⟨0,h.rp_paid⟩)
  have hpay' : v 1 x ≤ value v 1 T' := h.rs_paid.2.2.trans (hlarge.trans hT'price).le
  have stock' : FundedTripleStock (swapNativeVal v) x y T' {r,p} u w := by
    refine ⟨fun i g => h.nonnegative ((Equiv.swap (0 : Agent) 1) i) g,
      h.distinct,swap_native_favorite_astra h.favorite,hT'c,h.rp_paid.2.1,
      stock.pads_ne,huF,hwF,hstock,?_,?_,?_,?_⟩
    · simpa [swapNativeVal,value,Equiv.swap_apply_def] using hpay'
    · simpa [swapNativeVal,value,Equiv.swap_apply_def] using h.rp_paid.2.2
    · intro i
      fin_cases i
      · simpa [HeadBound,swapNativeVal,value,twoClanAnchors,Equiv.swap_apply_def] using hcap.head 1 T' hT' (by omega)
      · simpa [HeadBound,swapNativeVal,value,twoClanAnchors,Equiv.swap_apply_def] using hcap.head 0 T' hT' (by omega)
      · simpa [HeadBound,swapNativeVal,value,twoClanAnchors,Equiv.swap_apply_def] using hcap.head 2 T' hT' (by omega)
      · simpa [HeadBound,swapNativeVal,value,twoClanAnchors,Equiv.swap_apply_def] using hcap.head 3 T' hT' (by omega)
    · intro i
      fin_cases i
      · simpa [HeadBound,swapNativeVal,value,twoClanAnchors,Equiv.swap_apply_def] using stock.spare_pair 1
      · simpa [HeadBound,swapNativeVal,value,twoClanAnchors,Equiv.swap_apply_def] using stock.spare_pair 0
      · simpa [HeadBound,swapNativeVal,value,twoClanAnchors,Equiv.swap_apply_def] using stock.spare_pair 2
      · simpa [HeadBound,swapNativeVal,value,twoClanAnchors,Equiv.swap_apply_def] using stock.spare_pair 3
  have hrpLow : value v 1 ({r,p} : Finset Good) < v 1 x := by
    apply h.one_unique_pair_lt {r,p} h.rp_paid.1 h.rp_paid.2.1
    intro he
    have hm : p ∈ ({r,s} : Finset Good) := by rw [← he]; simp
    simpa [h.rp_ne.symm,h.ps_ne] using hm
  apply unpermute_rows_complete_efx (Equiv.swap (0 : Agent) 1)
  apply stock'.high_funding_complete
  · simpa [swapNativeVal,value,Equiv.swap_apply_def] using hrpLow.le.trans hpay'
  · intro a ha
    have haLow : v 1 x + v 1 a < value v 1 ({r,s} : Finset Good) := by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact hu
      · exact (Finset.mem_singleton.mp ha).symm ▸ hw
    have hh := haLow.le.trans (hlarge.trans hT'price).le
    simpa [swapNativeVal,value,Equiv.swap_apply_def] using hh
  · intro a ha g hg
    have haL : a ∈ pureGoods x y := by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact stock.left_pure
      · exact (Finset.mem_singleton.mp ha).symm ▸ stock.right_pure
    have haF : a ∉ ({r,p} : Finset Good) := by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact huF
      · exact (Finset.mem_singleton.mp ha).symm ▸ hwF
    have hh := h.foreign_pair_caps 3 (by simp) ((insert a ({r,p} : Finset Good)).erase g)
      (fun z hz => by
        rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hz) with rfl | hz
        · exact haL
        · exact h.rp_paid.1 hz)
      (by rw [Finset.card_erase_of_mem hg,Finset.card_insert_of_notMem haF,h.rp_paid.2.1])
    simpa [swapNativeVal,value,Equiv.swap_apply_def] using hh

/-- The two-leaf row's exact funded top-three route: foreign native
gates, actual paid-pair surplus gates, mixed native surplus, and the thin
four-set. A wide raw overage at the unique row invokes the literal mirror. -/
theorem funded_zero_top_complete (h : Star12Context v x y r p q s)
    (hno : ¬ HasCompleteEFX v) {T : Finset Good}
    (hT : TopPhysicalSubset v 0 (pureGoods x y \ ({r,s} : Finset Good)) 3 T)
    (hpay : v 0 x ≤ value v 0 T) : HasCompleteEFX v := by
  classical
  have hEs := mem_paidSupport.mpr (show ∃ i,
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i {r,s} from ⟨1,h.rs_paid⟩)
  obtain ⟨u,w,stock⟩ := exists_funded_triple_stock h.nonnegative h.distinct h.favorite
    hT.subset hT.card h.rs_paid hpay (h.clean_pair_caps hEs)
  have hpq := h.top_pq_mem hT
  have spare (a : Good) (ha : a ∈ ({u,w} : Finset Good)) :
      a ∈ pureGoods x y \ ({r,p,q,s} : Finset Good) := by
    have haM : a ∈ (pureGoods x y \ ({r,s} : Finset Good)) \ T := by
      rw [SharedReserveContext.pool_omission_pair stock]
      exact ha
    have haPool := (Finset.mem_sdiff.mp haM).1
    have haT := (Finset.mem_sdiff.mp haM).2
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp haPool).1,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton]
    rintro (he | he | he | he)
    · exact (Finset.mem_sdiff.mp haPool).2 (by simp [he])
    · exact haT (he.symm ▸ hpq.1)
    · exact haT (he.symm ▸ hpq.2)
    · exact (Finset.mem_sdiff.mp haPool).2 (by simp [he])
  have padded_zero (a : Good) (ha : a ∈ ({u,w} : Finset Good)) :
      HeadBound v 0 (insert a ({r,s} : Finset Good)) (value v 0 T) := by
    have haO := spare a ha
    have haL := (Finset.mem_sdiff.mp haO).1
    have haK := (Finset.mem_sdiff.mp haO).2
    have haE : a ∉ ({r,s} : Finset Good) := by
      intro hh
      simp only [Finset.mem_insert,Finset.mem_singleton] at hh
      rcases hh with he | he <;> exact haK (by simp [he])
    intro g hg
    apply (small_unpaid_pure_value h.nonnegative h.favorite 0
      ((insert a ({r,s} : Finset Good)).erase g) ?_ ?_ ?_).trans hpay
    · intro z hz
      rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hz) with rfl | hz
      · exact haL
      · exact h.rs_paid.1 hz
    · rw [Finset.card_erase_of_mem hg,Finset.card_insert_of_notMem haE,h.rs_paid.2.1]
    · intro hpaid
      have hpMissing : p ∉ insert a ({r,s} : Finset Good) := by
        have hpa : p ≠ a := fun he => haK (by simp [← he])
        simp [hpa,h.rp_ne.symm,h.ps_ne]
      have hqMissing : q ∉ insert a ({r,s} : Finset Good) := by
        have hqa : q ≠ a := fun he => haK (by simp [← he])
        simp [hqa,h.rq_ne.symm,h.qs_ne]
      rcases (h.paid_zero _).mp hpaid with he | he
      · exact hpMissing (Finset.mem_of_mem_erase (by rw [he]; simp))
      · exact hqMissing (Finset.mem_of_mem_erase (by rw [he]; simp))
  have padded_three (a : Good) (ha : a ∈ ({u,w} : Finset Good)) :
      HeadBound v 3 (insert a ({r,s} : Finset Good)) (v 3 y) := by
    have haM : a ∈ (pureGoods x y \ ({r,s} : Finset Good)) \ T := by
      rw [SharedReserveContext.pool_omission_pair stock]
      exact ha
    have haE := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp haM).1).2
    intro g hg
    apply h.foreign_pair_caps 3 (by simp) ((insert a ({r,s} : Finset Good)).erase g)
    · intro z hz
      rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hz) with rfl | hz
      · exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp haM).1).1
      · exact h.rs_paid.1 hz
    · rw [Finset.card_erase_of_mem hg,Finset.card_insert_of_notMem haE,h.rs_paid.2.1]
  have wide_three (a : Good) (ha : a ∈ ({u,w} : Finset Good)) :
      HeadBound v 3 (insert a T) (v 3 y) := by
    have haM : a ∈ (pureGoods x y \ ({r,s} : Finset Good)) \ T := by
      rw [SharedReserveContext.pool_omission_pair stock]
      exact ha
    have hsub : (insert a T) ⊆ pureGoods x y \ ({r,s} : Finset Good) :=
      Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp haM).1,hT.subset⟩
    intro g hg
    apply h.foreign_three_caps hno 3 (by simp) ((insert a T).erase g)
    · intro b hb
      exact (Finset.mem_sdiff.mp (hsub (Finset.mem_of_mem_erase hb))).1
    · intro hr
      exact (Finset.mem_sdiff.mp (hsub (Finset.mem_of_mem_erase hr))).2 (by simp)
    · right
      right
      intro hs
      exact (Finset.mem_sdiff.mp (hsub (Finset.mem_of_mem_erase hs))).2 (by simp)
    · rw [Finset.card_erase_of_mem hg,
        Finset.card_insert_of_notMem (Finset.mem_sdiff.mp haM).2,stock.triple_card]
  by_cases hu3 : v 3 y ≤ value v 3 ({u,x} : Finset Good)
  · exact stock.foreign_funded hu3
  by_cases hw3 : v 3 y ≤ value v 3 ({w,x} : Finset Good)
  · exact stock.swapPads.foreign_funded hw3
  by_cases hu1 : value v 1 ({r,s} : Finset Good) ≤ v 1 x + v 1 u
  · by_cases ho : v 1 w ≤ v 1 u
    · exact stock.padding_complete hu1 ho (padded_zero w (by simp)) (padded_three w (by simp))
    · exact stock.swapPads.padding_complete
        (hu1.trans (add_le_add_right (lt_of_not_ge ho).le _)) (lt_of_not_ge ho).le
        (padded_zero u (by simp)) (padded_three u (by simp))
  by_cases hw1 : value v 1 ({r,s} : Finset Good) ≤ v 1 x + v 1 w
  · by_cases ho : v 1 u ≤ v 1 w
    · exact stock.swapPads.padding_complete hw1 ho (padded_zero u (by simp)) (padded_three u (by simp))
    · exact stock.padding_complete
        (hw1.trans (add_le_add_right (lt_of_not_ge ho).le _)) (lt_of_not_ge ho).le
        (padded_zero w (by simp)) (padded_three w (by simp))
  have huLow := lt_of_not_ge hu1
  have hwLow := lt_of_not_ge hw1
  by_cases hT1 : value v 1 T ≤ value v 1 ({r,s} : Finset Good)
  · have width_one (a : Good) (ha : a ∈ ({u,w} : Finset Good)) :
        HeadBound v 1 (insert a T) (value v 1 ({r,s} : Finset Good)) := by
      have haM : a ∈ (pureGoods x y \ ({r,s} : Finset Good)) \ T := by
        rw [SharedReserveContext.pool_omission_pair stock]
        exact ha
      have haLow : v 1 x + v 1 a < value v 1 ({r,s} : Finset Good) := by
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact huLow
        · exact (Finset.mem_singleton.mp ha).symm ▸ hwLow
      exact h.one_unique_small_spare_width hT.subset hT.card
        (Finset.mem_sdiff.mp haM).2 haLow _ h.rs_paid.2.2 hT1
    by_cases hu0 : v 0 x + v 0 u ≤ value v 0 T
    · by_cases hw0 : v 0 x + v 0 w ≤ value v 0 T
      · apply stock.native_three_complete
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact hu0
          · exact (Finset.mem_singleton.mp ha).symm ▸ hw0
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · exact huLow.le
          · exact (Finset.mem_singleton.mp ha).symm ▸ hwLow.le
        · intro a ha
          rcases Finset.mem_insert.mp ha with rfl | ha
          · simpa [value,(mem_pureGoods.mp stock.left_pure).1,add_comm] using (lt_of_not_ge hu3).le
          · have he : a = w := Finset.mem_singleton.mp ha
            subst a
            simpa [value,(mem_pureGoods.mp stock.right_pure).1,add_comm] using (lt_of_not_ge hw3).le
      · exact stock.swapPads.thin_complete (lt_of_not_ge hw0).le
          (hT.wide_heads (Finset.mem_sdiff.mp (SharedReserveContext.spare_in_pool stock).1).1
            (Finset.mem_sdiff.mp (SharedReserveContext.spare_in_pool stock).1).2)
          (width_one u (by simp)) (wide_three u (by simp))
    · exact stock.thin_complete (lt_of_not_ge hu0).le
        (hT.wide_heads (Finset.mem_sdiff.mp (SharedReserveContext.spare_in_pool stock).2).1
          (Finset.mem_sdiff.mp (SharedReserveContext.spare_in_pool stock).2).2)
        (width_one w (by simp)) (wide_three w (by simp))
  · exact h.zero_mirror_high stock hT.subset hpq.1 (lt_of_not_ge hT1) huLow hwLow

/-- Native caps for all outside-hub triples missing a private leaf.
When s is present, the actual missing p or q replaces it; the chosen top
triple in the {r,s}-complement then supplies the two-leaf market. -/
theorem zero_three_caps (h : Star12Context v x y r p q s)
    (hno : ¬ HasCompleteEFX v) (T : Finset Good)
    (hTL : T ⊆ pureGoods x y) (hrT : r ∉ T)
    (hmiss : p ∉ T ∨ q ∉ T ∨ s ∉ T) (hc : T.card ≤ 3) :
    value v 0 T ≤ v 0 x := by
  classical
  by_cases hs : T.card ≤ 2
  · exact h.restricted_pair_caps 0 T hTL hrT hs
  by_contra! hpay
  have hTc : T.card = 3 := by omega
  have hpromote : ∃ U : Finset Good,
      U ⊆ pureGoods x y \ ({r,s} : Finset Good) ∧ U.card = 3 ∧
      value v 0 T ≤ value v 0 U := by
    by_cases hsT : s ∈ T
    · have hleaf : ∃ a, (a = p ∨ a = q) ∧ a ∉ T := by
        rcases hmiss with hp | hq | hs
        · exact ⟨p,Or.inl rfl,hp⟩
        · exact ⟨q,Or.inr rfl,hq⟩
        · exact False.elim (hs hsT)
      obtain ⟨a,ha,haT⟩ := hleaf
      have haL : a ∈ pureGoods x y := by
        rcases ha with rfl | rfl
        · exact h.p_pure
        · exact h.q_pure
      have har : a ≠ r := by
        rcases ha with rfl | rfl
        · exact h.rp_ne.symm
        · exact h.rq_ne.symm
      have has : a ≠ s := by
        rcases ha with rfl | rfl
        · exact h.ps_ne
        · exact h.qs_ne
      have haE : a ∉ T.erase s := fun hh => haT (Finset.mem_of_mem_erase hh)
      let U := insert a (T.erase s)
      have hU : U ⊆ pureGoods x y \ ({r,s} : Finset Good) := by
        intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact Finset.mem_sdiff.mpr ⟨haL,by simp [har,has]⟩
        · have hbT := Finset.mem_of_mem_erase hb
          refine Finset.mem_sdiff.mpr ⟨hTL hbT,?_⟩
          simp only [Finset.mem_insert,Finset.mem_singleton]
          rintro (he | he)
          · exact hrT (he ▸ hbT)
          · exact (Finset.mem_erase.mp hb).1 he
      refine ⟨U,hU,?_,?_⟩
      · rw [Finset.card_insert_of_notMem haE,Finset.card_erase_of_mem hsT,hTc]
      · have hOld := value_erase v 0 s T hsT
        have hNew := value_insert v 0 a (T.erase s) haE
        have hprice := h.zero_private_gt a ha s
          (Finset.mem_sdiff.mpr ⟨h.s_pure,by simp [h.rs_ne.symm,h.ps_ne.symm,h.qs_ne.symm]⟩)
        change value v 0 T ≤ value v 0 (insert a (T.erase s))
        linarith
    · refine ⟨T,?_,hTc,le_rfl⟩
      intro a ha
      refine Finset.mem_sdiff.mpr ⟨hTL ha,?_⟩
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro (he | he)
      · exact hrT (he ▸ ha)
      · exact hsT (he ▸ ha)
  obtain ⟨U,hU,hUc,hTU⟩ := hpromote
  have hMc : (pureGoods x y \ ({r,s} : Finset Good)).card = 5 := by
    rw [Finset.card_sdiff_of_subset h.rs_paid.1,pureGoods_card h.distinct,h.rs_paid.2.1]
  obtain ⟨S,hS⟩ := exists_top_physical_subset v 0
    (pureGoods x y \ ({r,s} : Finset Good)) 3 (by omega)
  exact hno (h.funded_zero_top_complete hno hS
    (hpay.le.trans (hTU.trans (hS.greatest U hU hUc))))

end Star12Context
end Pro22TwoClans.StarResidual12Pro

namespace Pro22TwoClans.StarResidual12Pro

open EFXThirdMethod.Foundation EFXFourThird

namespace Star12Context

variable {v : Valuation} {x y r p q s : Good}

/-- At the unique-leaf row, a restricted triple can be moved into one
of the two complements of the other native row's paid pairs. The only
replacement needed replaces physical `p` by the omitted native leaf `s`. -/
theorem one_restricted_triple_replacement
    (h : Star12Context v x y r p q s)
    (T : Finset Good) (hTL : T ⊆ pureGoods x y) (hrT : r ∉ T)
    (hmiss : p ∉ T ∨ q ∉ T ∨ s ∉ T) (hc : T.card = 3) :
    ∃ U : Finset Good, U ⊆ pureGoods x y ∧ U.card = 3 ∧ r ∉ U ∧
      (p ∉ U ∨ q ∉ U) ∧ value v 1 T ≤ value v 1 U := by
  classical
  by_cases hpT : p ∈ T
  · by_cases hqT : q ∈ T
    · have hsT : s ∉ T := by
        rcases hmiss with hh | hh | hh
        · exact False.elim (hh hpT)
        · exact False.elim (hh hqT)
        · exact hh
      have hsub : T ⊆ pureGoods x y \ ({r,s} : Finset Good) := by
        intro g hg
        refine Finset.mem_sdiff.mpr ⟨hTL hg,?_⟩
        simp only [Finset.mem_insert,Finset.mem_singleton]
        rintro (rfl | rfl)
        · exact hrT hg
        · exact hsT hg
      have hpNo : p ∉ ({r,s} : Finset Good) := by
        simp [h.rp_ne.symm,h.ps_ne]
      have hne : ({r,s} : Finset Good) ≠ {r,p} := by
        intro he
        exact hpNo (by rw [he]; simp)
      have hprice : value v 1 ({r,p} : Finset Good) < value v 1 ({r,s} : Finset Good) :=
        (h.one_unique_pair_lt {r,p} h.rp_paid.1 h.rp_paid.2.1 hne.symm).trans_le
          h.rs_paid.2.2
      obtain ⟨U,hU,hUc,hTU⟩ := replace_clean_bank v 1 (pureGoods x y)
        {r,s} {r,p} T h.rs_paid.1 h.rp_paid.1 h.rs_paid.2.1 h.rp_paid.2.1
        hne ⟨r,by simp,by simp⟩ hprice hsub
      refine ⟨U,fun g hg => (Finset.mem_sdiff.mp (hU hg)).1,
        hUc.trans hc,?_,Or.inl ?_,hTU⟩
      · intro hh
        exact (Finset.mem_sdiff.mp (hU hh)).2 (by simp)
      · intro hh
        exact (Finset.mem_sdiff.mp (hU hh)).2 (by simp)
    · exact ⟨T,hTL,hc,hrT,Or.inr hqT,le_rfl⟩
  · exact ⟨T,hTL,hc,hrT,Or.inl hpT,le_rfl⟩

/-- A funded restricted triple at the one-leaf row completes. Its
greatest physical triple is selected over the two allowed complementary
pools, and the disjoint native paid pair is selected at the other row.
The latter maximum also controls padding by an unused second own leaf.
Every deletion head is a literal physical erase, including zero-price
goods. The existing adverse market performs all physical recuts. -/
theorem funded_one_restricted_triple_complete
    (h : Star12Context v x y r p q s)
    (T₀ : Finset Good) (hT₀L : T₀ ⊆ pureGoods x y) (hrT₀ : r ∉ T₀)
    (hmiss₀ : p ∉ T₀ ∨ q ∉ T₀ ∨ s ∉ T₀) (hc₀ : T₀.card = 3)
    (hpay₀ : v 1 x ≤ value v 1 T₀) : HasCompleteEFX v := by
  classical
  by_contra hno
  obtain ⟨U₀,hU₀L,hU₀c,hrU₀,hmissU₀,hTU₀⟩ :=
    h.one_restricted_triple_replacement T₀ hT₀L hrT₀ hmiss₀ hc₀
  let C : Finset (Finset Good) := Finset.univ.filter (fun U =>
    U ⊆ pureGoods x y ∧ U.card = 3 ∧ r ∉ U ∧ (p ∉ U ∨ q ∉ U))
  have hU₀C : U₀ ∈ C :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,hU₀L,hU₀c,hrU₀,hmissU₀⟩
  obtain ⟨T,hTC,hmax⟩ := Finset.exists_max_image C (value v 1) ⟨U₀,hU₀C⟩
  obtain ⟨hTL,hTc,hrT,hmissT⟩ := (Finset.mem_filter.mp hTC).2
  have hpay : v 1 x ≤ value v 1 T := hpay₀.trans (hTU₀.trans (hmax U₀ hU₀C))
  have hsT : s ∈ T := by
    by_contra hsT
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (by rw [hTc]; decide)
    have haPool : a ∈ pureGoods x y \ ({r,s} : Finset Good) := by
      refine Finset.mem_sdiff.mpr ⟨hTL ha,?_⟩
      simp only [Finset.mem_insert,Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact hrT ha
      · exact hsT ha
    have hprice : v 1 a < v 1 s := h.one_mark_gt s (Or.inr rfl) a haPool
    let U := insert s (T.erase a)
    have hsErase : s ∉ T.erase a := fun hh => hsT (Finset.mem_of_mem_erase hh)
    have hUL : U ⊆ pureGoods x y := by
      intro g hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact h.s_pure
      · exact hTL (Finset.mem_of_mem_erase hg)
    have hUc : U.card = 3 := by
      rw [Finset.card_insert_of_notMem hsErase,Finset.card_erase_of_mem ha,hTc]
    have hrU : r ∉ U := by
      intro hh
      rcases Finset.mem_insert.mp hh with he | he
      · exact h.rs_ne he
      · exact hrT (Finset.mem_of_mem_erase he)
    have hmissU : p ∉ U ∨ q ∉ U := by
      rcases hmissT with hp | hq
      · left
        intro hh
        rcases Finset.mem_insert.mp hh with he | he
        · exact h.ps_ne he
        · exact hp (Finset.mem_of_mem_erase he)
      · right
        intro hh
        rcases Finset.mem_insert.mp hh with he | he
        · exact h.qs_ne he
        · exact hq (Finset.mem_of_mem_erase he)
    have hm := hmax U (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hUL,hUc,hrU,hmissU⟩)
    have ht := value_erase v 1 a T ha
    have hu := value_insert v 1 s (T.erase a) hsErase
    change value v 1 (insert s (T.erase a)) ≤ value v 1 T at hm
    linarith
  let D : Finset (Finset Good) := Finset.univ.filter (fun E =>
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 E ∧ Disjoint T E)
  have hD : D.Nonempty := by
    rcases hmissT with hpT | hqT
    · refine ⟨{r,p},Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.rp_paid,?_⟩⟩
      apply Finset.disjoint_left.mpr
      intro g hg hgE
      rcases Finset.mem_insert.mp hgE with rfl | hgE
      · exact hrT hg
      · have he : g = p := Finset.mem_singleton.mp hgE
        exact hpT (he ▸ hg)
    · refine ⟨{r,q},Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.rq_paid,?_⟩⟩
      apply Finset.disjoint_left.mpr
      intro g hg hgE
      rcases Finset.mem_insert.mp hgE with rfl | hgE
      · exact hrT hg
      · have he : g = q := Finset.mem_singleton.mp hgE
        exact hqT (he ▸ hg)
  obtain ⟨E,hED,hEmax⟩ := Finset.exists_max_image D (value v 0) hD
  obtain ⟨hE,hTE⟩ := (Finset.mem_filter.mp hED).2
  have hEs : E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y) :=
    mem_paidSupport.mpr ⟨0,hE⟩
  have hTsub : T ⊆ pureGoods x y \ E := by
    intro g hg
    exact Finset.mem_sdiff.mpr ⟨hTL hg,fun he => Finset.disjoint_left.mp hTE hg he⟩
  have omitted (Q : Finset Good) (hQ : Q ⊆ pureGoods x y \ E) :
      r ∉ Q ∧ (p ∉ Q ∨ q ∉ Q) := by
    rcases (h.paid_zero E).mp hE with he | he
    · refine ⟨?_,Or.inl ?_⟩
      · intro hh
        exact (Finset.mem_sdiff.mp (hQ hh)).2 (by rw [he]; simp)
      · intro hh
        exact (Finset.mem_sdiff.mp (hQ hh)).2 (by rw [he]; simp)
    · refine ⟨?_,Or.inr ?_⟩
      · intro hh
        exact (Finset.mem_sdiff.mp (hQ hh)).2 (by rw [he]; simp)
      · intro hh
        exact (Finset.mem_sdiff.mp (hQ hh)).2 (by rw [he]; simp)
  have hTop : TopPhysicalSubset v 1 (pureGoods x y \ E) 3 T := by
    refine ⟨hTsub,hTc,?_⟩
    intro Q hQ hQc
    obtain ⟨hrQ,hmissQ⟩ := omitted Q hQ
    exact hmax Q (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun g hg => (Finset.mem_sdiff.mp (hQ hg)).1,hQc,hrQ,hmissQ⟩)
  obtain ⟨u,w,huw,huE,hwE,hstock⟩ :=
    pure_triple_pair_spares h.distinct hTL hE.1 hTc hE.2.1 hTE
  have spare (a : Good) (ha : a ∈ ({u,w} : Finset Good)) :
      a ∈ pureGoods x y \ E ∧ a ∉ T := by
    have haR : a ∈ insert u (insert w E) := by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · simp
      · have he : a = w := Finset.mem_singleton.mp ha
        simp [he]
    have haE : a ∉ E := by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact huE
      · have he : a = w := Finset.mem_singleton.mp ha
        simpa only [he] using hwE
    exact ⟨Finset.mem_sdiff.mpr ⟨hstock.right_subset haR,haE⟩,
      fun ht => Finset.disjoint_left.mp hstock.disjoint ht haR⟩
  have hcaps := h.clean_pair_caps hEs
  apply hno
  apply adverse_triple_market_at h.nonnegative h.distinct h.favorite 1 T E u w
    hTc hE.2.1 huw huE hwE hstock hpay
  · change v 0 x ≤ value v 0 E
    exact hE.2.2
  · intro i
    exact hcaps.head i T hTsub (by omega)
  · intro i hi a ha g hg
    have haM := (spare a ha).1
    have haT := (spare a ha).2
    have hsub : (insert a T).erase g ⊆ pureGoods x y \ E := by
      intro b hb
      rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hb) with rfl | hb
      · exact haM
      · exact hTsub hb
    have hc : ((insert a T).erase g).card ≤ 3 := by
      rw [Finset.card_erase_of_mem hg,Finset.card_insert_of_notMem haT,hTc]
    have hsubL : (insert a T).erase g ⊆ pureGoods x y :=
      fun b hb => (Finset.mem_sdiff.mp (hsub hb)).1
    obtain ⟨hrH,hmissH⟩ := omitted _ hsub
    have hmiss : p ∉ (insert a T).erase g ∨ q ∉ (insert a T).erase g ∨
        s ∉ (insert a T).erase g := hmissH.elim Or.inl (fun hh => Or.inr (Or.inl hh))
    fin_cases i
    · exact h.zero_three_caps hno _ hsubL hrH hmiss hc
    · exact False.elim (hi rfl)
    · exact h.foreign_three_caps hno 2 (by simp) _ hsubL hrH hmiss hc
    · exact h.foreign_three_caps hno 3 (by simp) _ hsubL hrH hmiss hc
  · intro a ha
    exact hTop.wide_heads (spare a ha).1 (spare a ha).2
  · intro a ha i g hg
    have haM := (spare a ha).1
    have haE := (Finset.mem_sdiff.mp haM).2
    have haT := (spare a ha).2
    have hsub : (insert a E).erase g ⊆ pureGoods x y := by
      intro b hb
      rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hb) with rfl | hb
      · exact (Finset.mem_sdiff.mp haM).1
      · exact hE.1 hb
    have hc : ((insert a E).erase g).card = 2 := by
      rw [Finset.card_erase_of_mem hg,Finset.card_insert_of_notMem haE,hE.2.1]
    have hTF : Disjoint T ((insert a E).erase g) := by
      apply Finset.disjoint_left.mpr
      intro b hbT hb
      rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hb) with rfl | hb
      · exact haT hbT
      · exact Finset.disjoint_left.mp hTE hbT hb
    fin_cases i
    · change value v 0 ((insert a E).erase g) ≤ value v 0 E
      by_cases hpaid : v 0 x ≤ value v 0 ((insert a E).erase g)
      · exact hEmax _ (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,⟨hsub,hc,hpaid⟩,hTF⟩)
      · exact (lt_of_not_ge hpaid).le.trans hE.2.2
    · change value v 1 ((insert a E).erase g) ≤ v 1 x
      apply (h.one_unique_pair_lt _ hsub hc ?_).le
      intro he
      exact Finset.disjoint_left.mp hTF hsT (by rw [he]; simp)
    · change value v 2 ((insert a E).erase g) ≤ v 2 y
      exact h.foreign_pair_caps 2 (by simp) _ hsub hc.le
    · change value v 3 ((insert a E).erase g) ≤ v 3 y
      exact h.foreign_pair_caps 3 (by simp) _ hsub hc.le
  · intro i
    apply hcaps i {u,w}
    · intro a ha
      exact (spare a ha).1
    · simp [huw]

/-- Native cap3 at the unique-leaf row, after the two-leaf row's cap3
has been established by its preliminary-gate and thin-width recuts. -/
theorem one_three_caps (h : Star12Context v x y r p q s)
    (hno : ¬ HasCompleteEFX v)
    (T : Finset Good) (hTL : T ⊆ pureGoods x y) (hrT : r ∉ T)
    (hmiss : p ∉ T ∨ q ∉ T ∨ s ∉ T) (hc : T.card ≤ 3) :
    value v 1 T ≤ v 1 x := by
  by_cases hsmall : T.card ≤ 2
  · exact h.restricted_pair_caps 1 T hTL hrT hsmall
  · by_contra! hbad
    exact hno (h.funded_one_restricted_triple_complete T hTL hrT hmiss (by omega) hbad.le)

end Star12Context
end Pro22TwoClans.StarResidual12Pro

namespace Pro22TwoClans.StarResidual12Pro

open EFXThirdMethod.Foundation EFXFourThird

namespace Star12Context

variable {v : Valuation} {x y r p q s : Good}

/-- The three paid complementary pools omit the common physical hub
and at least one of the three distinct leaves. -/
theorem restricted_of_clean (h : Star12Context v x y r p q s)
    {E T : Finset Good}
    (hE : E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y))
    (hT : T ⊆ pureGoods x y \ E) :
    T ⊆ pureGoods x y ∧ r ∉ T ∧ (p ∉ T ∨ q ∉ T ∨ s ∉ T) := by
  have hTL : T ⊆ pureGoods x y := fun _ hg => (Finset.mem_sdiff.mp (hT hg)).1
  have hr : r ∉ T := fun hg => (Finset.mem_sdiff.mp (hT hg)).2 (h.star E hE)
  refine ⟨hTL,hr,?_⟩
  rcases h.family hE with he | he | he
  · exact Or.inl (fun hg => (Finset.mem_sdiff.mp (hT hg)).2 (by simp [he]))
  · exact Or.inr (Or.inl (fun hg => (Finset.mem_sdiff.mp (hT hg)).2 (by simp [he])))
  · exact Or.inr (Or.inr (fun hg => (Finset.mem_sdiff.mp (hT hg)).2 (by simp [he])))

/-- All rows buy every physical head in each clean five-good pool.
The two native proofs are ordered: the two-leaf row is established before
the singleton-leaf row invokes it. -/
theorem all_three_caps (h : Star12Context v x y r p q s)
    (hno : ¬ HasCompleteEFX v) : SupportThreeCaps v x y := by
  intro E hE i T hT hc
  obtain ⟨hTL,hr,hm⟩ := h.restricted_of_clean hE hT
  fin_cases i
  · exact h.zero_three_caps hno T hTL hr hm hc
  · exact h.one_three_caps hno T hTL hr hm hc
  · exact h.foreign_three_caps hno 2 (by simp) T hTL hr hm hc
  · exact h.foreign_three_caps hno 3 (by simp) T hTL hr hm hc

theorem paid_row_native (h : Star12Context v x y r p q s)
    {i : Agent} {E : Finset Good}
    (hE : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i E) :
    i = 0 ∨ i = 1 := by
  fin_cases i
  · simp
  · simp
  · exact False.elim (h.foreign_unpaid 2 (by simp) E hE)
  · exact False.elim (h.foreign_unpaid 3 (by simp) E hE)

/-- The mate's edge is an actual unpaid physical pair at the cutter.
These are precisely the hand proof's replacements s ↦ p/q or p/q ↦ s. -/
theorem cheaper_mate_edge (h : Star12Context v x y r p q s)
    (i : Agent) (hi : i = 0 ∨ i = 1) :
    ∃ F : Finset Good,
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) (clanMate i) F ∧
      value v i F < v i (twoClanAnchors x y i) := by
  rcases hi with rfl | rfl
  · exact ⟨{r,s},h.rs_paid,h.rs_below_zero⟩
  · exact ⟨{r,p},h.rp_paid,h.rp_below_one⟩

/-- Restricted cap4 uses the actual quartet and paid pair. If the
quartet funds the owner of its omitted edge, replace the cheaper mate
endpoint before applying the same-clan foreign-anchor market. -/
theorem funded_clean_four_complete (h : Star12Context v x y r p q s)
    (hthree : SupportThreeCaps v x y)
    {i : Agent} {T E : Finset Good}
    (hEs : E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y))
    (hT : T ⊆ pureGoods x y \ E) (hTc : T.card = 4)
    (hpay : v i (twoClanAnchors x y i) ≤ value v i T) : HasCompleteEFX v := by
  classical
  obtain ⟨j,hE⟩ := mem_paidSupport.mp hEs
  have hTL : T ⊆ pureGoods x y := fun _ hg => (Finset.mem_sdiff.mp (hT hg)).1
  have hd : Disjoint T E := Finset.disjoint_left.mpr
    (fun g hg he => (Finset.mem_sdiff.mp (hT hg)).2 he)
  have hheads (k : Agent) : HeadBound v k T (v k (twoClanAnchors x y k)) := by
    intro g hg
    exact hthree E hEs k (T.erase g) ((Finset.erase_subset _ _).trans hT)
      (by rw [Finset.card_erase_of_mem hg,hTc])
  by_cases hdiff : twoClanAnchors x y i ≠ twoClanAnchors x y j
  · obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := opposite_clan_roles hdiff
    have hPure := Finset.union_subset hTL hE.1
    apply complete_two_funded_banks h.nonnegative h.favorite hab hac had hbc hbd hcd
      T E (by rw [hTc,hE.2.1]; decide) hd hpay hE.2.2
      (native_not_in_pure (clanMate i) hPure)
      (native_not_in_pure (clanMate j) hPure)
      (by simpa only [clanMate_native] using hdiff) hheads
    intro k
    exact small_bundle_head_le_favorite v h.nonnegative k _ (h.favorite k) E hE.2.1.le
  have hsame := not_not.mp hdiff
  by_cases hij : i = j
  · subst j
    obtain ⟨F,hF,hFcheap⟩ := h.cheaper_mate_edge i (h.paid_row_native hE)
    have hFs := mem_paidSupport.mpr (show ∃ k,
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) k F from ⟨clanMate i,hF⟩)
    have hEF : E ≠ F := by
      intro he
      have hh : v i (twoClanAnchors x y i) ≤ value v i F := by
        simpa only [he] using hE.2.2
      exact (not_lt_of_ge hh) hFcheap
    obtain ⟨Q,hQ,hQc,hQprice⟩ := replace_clean_bank v i (pureGoods x y) E F T
      hE.1 hF.1 hE.2.1 hF.2.1 hEF (h.intersect E hEs F hFs)
      (hFcheap.trans_le hE.2.2) hT
    have hQL : Q ⊆ pureGoods x y := fun _ hg => (Finset.mem_sdiff.mp (hQ hg)).1
    have hQF : Disjoint Q F := Finset.disjoint_left.mpr
      (fun g hg hf => (Finset.mem_sdiff.mp (hQ hg)).2 hf)
    apply same_clan_paid_four_pair_at h.nonnegative h.distinct h.favorite i Q F
      hQL hF.1 (hQc.trans hTc) hF.2.1 hQF (hpay.trans hQprice) hF.2.2
    intro k g hg
    exact hthree F hFs k (Q.erase g) ((Finset.erase_subset _ _).trans hQ)
      (by rw [Finset.card_erase_of_mem hg,hQc,hTc])
  · have hj : j = clanMate i := same_clan_mate h.distinct hij hsame
    apply same_clan_paid_four_pair_at h.nonnegative h.distinct h.favorite i T E
      hTL hE.1 hTc hE.2.1 hd hpay
    · simpa only [hj] using hE.2.2
    · exact hheads

theorem all_four_caps (h : Star12Context v x y r p q s)
    (hno : ¬ HasCompleteEFX v) :
    ∀ E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), CleanFourCap v x y E := by
  have hthree := h.all_three_caps hno
  intro E hE i T hT hc
  by_cases hsmall : T.card ≤ 3
  · exact hthree E hE i T hT hsmall
  · by_contra! hbad
    exact hno (h.funded_clean_four_complete hthree hE hT (by omega) hbad.le)

/-- The distinct-hub chapter reaches its complementary-bag test here.
The exact residual excludes the only possible two-mark outcome, so the
later common-r/separated-cut router is not required for this export. -/
theorem complete_of_no_dominant (h : Star12Context v x y r p q s)
    (hnd : ∀ a b, ¬ DominantMarks v x y a b) : HasCompleteEFX v := by
  classical
  by_contra hno
  have hE : ({r,s} : Finset Good) ∈
      paidSupport v (twoClanAnchors x y) (pureGoods x y) := mem_paidSupport.mpr ⟨1,h.rs_paid⟩
  rcases paid_pair_clean_five_complete_or_dominant h.nonnegative h.distinct h.favorite
      {r,s} ⟨1,h.rs_paid⟩ (h.all_four_caps hno {r,s} hE) with hc | ⟨a,b,ha,hb,hab,hd⟩
  · exact hno hc
  · exact hnd a b ⟨ha,hb,hab,hd⟩

end Star12Context

end Pro22TwoClans.StarResidual12Pro


namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird
open StarResidual12Pro

/-- Complete EFX under the exact residual hypotheses, with disjoint
native paid-leaf counts one and two. The paid clan is rows 0,1; both orders
within that clan are included. Disjointness and the identity of the hub
are consequences of the existing residual hypotheses and the counts.
All physical goods, literal deletions, and the fixed tie order are kept. -/
theorem complete_star_residual12
    (v : Valuation) (x y : Good) (ctx : StrictContext v x y)
    (_hstaff : ¬ CrossStaffed v (twoClanAnchors x y) (pureGoods x y))
    (_hown : ∀ i, ¬ OwnInternalMatching v (twoClanAnchors x y) (pureGoods x y) i)
    (_hne : (paidSupport v (twoClanAnchors x y) (pureGoods x y)).Nonempty)
    (_hinter : IntersectingSupport v x y)
    (_hcommon : ¬ CommonPaidEdge v x y)
    (hnd : ∀ a b, ¬ DominantMarks v x y a b)
    (hboth : ¬ BothClansPaid v x y)
    (_hhull : ¬ SharedSmallHull v x y)
    (_hsmall : ¬ SmallSharedStar v x y)
    (hhub : ¬ SharedHubPair v x y)
    (_hrow : ¬ OnePaidRow v x y)
    (hstar : ∃ a : Good,
      ∀ E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y), a ∈ E)
    (r : Good)
    (hleaves :
      ((starLeaves v x y r 0).card = 1 ∧ (starLeaves v x y r 1).card = 2) ∨
      ((starLeaves v x y r 0).card = 2 ∧ (starLeaves v x y r 1).card = 1)) :
    HasCompleteEFX v := by
  rcases hleaves with ⟨hzero,hone⟩ | ⟨hzero,hone⟩
  · obtain ⟨p,q,s,h⟩ :=
      swapped_context_of_native_leaf_counts ctx hboth hhub hstar hzero hone
    exact unpermute_rows_complete_efx (Equiv.swap (0 : Agent) 1)
      (h.complete_of_no_dominant (no_dominant_swap hnd))
  · obtain ⟨p,q,s,h⟩ :=
      context_of_native_leaf_counts ctx hboth hhub hstar hzero hone
    exact h.complete_of_no_dominant hnd

end Pro22TwoClans

-- These audit commands are requests for a future pinned replay, not
-- a claim that their output was obtained in the authoring environment.
#print Pro22TwoClans.complete_star_residual12
#print axioms Pro22TwoClans.complete_star_residual12
