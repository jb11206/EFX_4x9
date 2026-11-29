import Pro22TwoClans.PureTripleCaps
import Pro22TwoClans.TwoFundedBanks

/-!
The all-pure-pair-cap branch of the pinned physical two-clan proof.
Source: two-clans-all-pure-pair-caps-complete.md, pinned at
21ec19824fc1bc2f7b8c2d1597c4aaee30ecfc24.

All packet comparisons below quantify over actual Finset erasures. A zero
price never removes a physical deletion from a head bound.
UNCHECKED: Lean 4.36.0 was unavailable and its exact download was denied.
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

set_option maxHeartbeats 4000000

@[local simp] private theorem pairCapsSwap01at0 :
    (Equiv.swap (0 : Agent) 1) 0 = 1 := by decide
@[local simp] private theorem pairCapsSwap01at1 :
    (Equiv.swap (0 : Agent) 1) 1 = 0 := by decide
@[local simp] private theorem pairCapsSwap01at2 :
    (Equiv.swap (0 : Agent) 1) 2 = 2 := by decide
@[local simp] private theorem pairCapsSwap01at3 :
    (Equiv.swap (0 : Agent) 1) 3 = 3 := by decide
@[local simp] private theorem pairCapsSwap02at0 :
    (Equiv.swap (0 : Agent) 2) 0 = 2 := by decide
@[local simp] private theorem pairCapsSwap02at1 :
    (Equiv.swap (0 : Agent) 2) 1 = 1 := by decide
@[local simp] private theorem pairCapsSwap02at2 :
    (Equiv.swap (0 : Agent) 2) 2 = 0 := by decide
@[local simp] private theorem pairCapsSwap02at3 :
    (Equiv.swap (0 : Agent) 2) 3 = 3 := by decide
@[local simp] private theorem pairCapsSwap03at0 :
    (Equiv.swap (0 : Agent) 3) 0 = 3 := by decide
@[local simp] private theorem pairCapsSwap03at1 :
    (Equiv.swap (0 : Agent) 3) 1 = 1 := by decide
@[local simp] private theorem pairCapsSwap03at2 :
    (Equiv.swap (0 : Agent) 3) 2 = 2 := by decide
@[local simp] private theorem pairCapsSwap03at3 :
    (Equiv.swap (0 : Agent) 3) 3 = 0 := by decide
@[local simp] private theorem pairCapsSwap12at0 :
    (Equiv.swap (1 : Agent) 2) 0 = 0 := by decide
@[local simp] private theorem pairCapsSwap12at1 :
    (Equiv.swap (1 : Agent) 2) 1 = 2 := by decide
@[local simp] private theorem pairCapsSwap12at2 :
    (Equiv.swap (1 : Agent) 2) 2 = 1 := by decide
@[local simp] private theorem pairCapsSwap12at3 :
    (Equiv.swap (1 : Agent) 2) 3 = 3 := by decide
@[local simp] private theorem pairCapsSwap13at0 :
    (Equiv.swap (1 : Agent) 3) 0 = 0 := by decide
@[local simp] private theorem pairCapsSwap13at1 :
    (Equiv.swap (1 : Agent) 3) 1 = 3 := by decide
@[local simp] private theorem pairCapsSwap13at2 :
    (Equiv.swap (1 : Agent) 3) 2 = 2 := by decide
@[local simp] private theorem pairCapsSwap13at3 :
    (Equiv.swap (1 : Agent) 3) 3 = 1 := by decide
@[local simp] private theorem pairCapsSwap23at0 :
    (Equiv.swap (2 : Agent) 3) 0 = 0 := by decide
@[local simp] private theorem pairCapsSwap23at1 :
    (Equiv.swap (2 : Agent) 3) 1 = 1 := by decide
@[local simp] private theorem pairCapsSwap23at2 :
    (Equiv.swap (2 : Agent) 3) 2 = 3 := by decide
@[local simp] private theorem pairCapsSwap23at3 :
    (Equiv.swap (2 : Agent) 3) 3 = 2 := by decide
set_option maxRecDepth 4000

namespace PairCaps

structure Context (v : Valuation) (x y : Good) : Prop where
  nonnegative : Nonnegative v
  distinct : x ≠ y
  favorite : ∀ i, Favorite v i (twoClanAnchors x y i)
  pairCap : PureCap v (twoClanAnchors x y) (pureGoods x y) 2

def PaidTriple (v : Valuation) (x y : Good) (i : Agent)
    (T : Finset Good) : Prop :=
  T ⊆ pureGoods x y ∧ T.card = 3 ∧
    v i (twoClanAnchors x y i) < value v i T

def CapAt (v : Valuation) (i : Agent) (S : Finset Good) (k : ℕ) (b : ℝ) : Prop :=
  ∀ T : Finset Good, T ⊆ S → T.card ≤ k → value v i T ≤ b

theorem CapAt.head {v : Valuation} {i : Agent} {S T : Finset Good}
    {k : ℕ} {b : ℝ} (h : CapAt v i S k b) (hT : T ⊆ S)
    (hc : T.card ≤ k + 1) : HeadBound v i T b := by
  intro g hg
  apply h (T.erase g) ((Finset.erase_subset _ _).trans hT)
  rw [Finset.card_erase_of_mem hg]
  omega

theorem CapAt.mono {v : Valuation} {i : Agent} {S T : Finset Good}
    {k : ℕ} {b : ℝ} (h : CapAt v i S k b) (hT : T ⊆ S) :
    CapAt v i T k b := by
  intro U hU hc
  exact h U (hU.trans hT) hc

theorem Context.head {v : Valuation} {x y : Good} (h : Context v x y)
    (i : Agent) (T : Finset Good)
    (hshape : (T ⊆ pureGoods x y ∧ T.card ≤ 3) ∨ T.card ≤ 2) :
    HeadBound v i T (v i (twoClanAnchors x y i)) := by
  rcases hshape with ⟨hT,hc⟩ | hc
  · exact h.pairCap.head i T hT (by omega)
  · exact small_bundle_head_le_favorite v h.nonnegative i _ (h.favorite i) T hc

theorem complete_from_native_floors {v : Valuation} {x y : Good}
    (h : Context v x y) (X : Agent → Finset Good) (hc : Complete X)
    (hshape : ∀ j, (X j ⊆ pureGoods x y ∧ (X j).card ≤ 3) ∨ (X j).card ≤ 2)
    (hfloor : ∀ i, v i (twoClanAnchors x y i) ≤ value v i (X i)) :
    HasCompleteEFX v := by
  refine ⟨X,hc,?_⟩
  intro i j g hg
  exact (h.head i (X j) (hshape j) g hg).trans (hfloor i)

theorem complete_from_native_floors_except {v : Valuation} {x y : Good}
    (h : Context v x y) (X : Agent → Finset Good) (hc : Complete X)
    (hshape : ∀ j, (X j ⊆ pureGoods x y ∧ (X j).card ≤ 3) ∨ (X j).card ≤ 2)
    (k : Agent)
    (hfloor : ∀ i, i ≠ k → v i (twoClanAnchors x y i) ≤ value v i (X i))
    (hk : ∀ j, HeadBound v k (X j) (value v k (X k))) :
    HasCompleteEFX v := by
  refine ⟨X,hc,?_⟩
  intro i j g hg
  by_cases he : i = k
  · subst i
    exact hk j g hg
  · exact (h.head i (X j) (hshape j) g hg).trans (hfloor i he)

theorem paidTriple_head {v : Valuation} {x y : Good} (h : Context v x y)
    {i : Agent} {T : Finset Good} (hT : PaidTriple v x y i T) (j : Agent) :
    HeadBound v j T (v j (twoClanAnchors x y j)) :=
  h.pairCap.head j T hT.1 (by rw [hT.2.1])

private theorem pure_comm (x y : Good) : pureGoods y x = pureGoods x y := by
  ext g
  simp [pureGoods, or_comm]

/-- Row normalization only. The order of the nine physical goods is untouched. -/
theorem normalize_paid_rows (x y : Good) (hxy : x ≠ y)
    (i j : Agent) (hij : i ≠ j) :
    ∃ (e : Equiv.Perm Agent) (a b : Good), a ≠ b ∧
      pureGoods a b = pureGoods x y ∧
      (∀ k, twoClanAnchors x y (e k) = twoClanAnchors a b k) ∧
      e 0 = i ∧ (e 1 = j ∨ e 2 = j) := by
  classical
  let c : Equiv.Perm Agent := (Equiv.swap 0 2).trans (Equiv.swap 1 3)
  fin_cases i <;> fin_cases j
  all_goals first | exact False.elim (hij rfl) | skip
  · refine ⟨Equiv.refl Agent,x,y,hxy,rfl,?_,rfl,Or.inl rfl⟩
    intro k; rfl
  · refine ⟨Equiv.refl Agent,x,y,hxy,rfl,?_,rfl,Or.inr rfl⟩
    intro k; rfl
  · refine ⟨Equiv.swap 2 3,x,y,hxy,rfl,?_,by first | rfl | simp [Equiv.swap_apply_def],Or.inr (by first | rfl | simp [Equiv.swap_apply_def])⟩
    intro k; fin_cases k <;> first | rfl | simp [twoClanAnchors,Equiv.swap_apply_def]
  · refine ⟨Equiv.swap 0 1,x,y,hxy,rfl,?_,by first | rfl | simp [Equiv.swap_apply_def],Or.inl (by first | rfl | simp [Equiv.swap_apply_def])⟩
    intro k; fin_cases k <;> first | rfl | simp [twoClanAnchors,Equiv.swap_apply_def]
  · refine ⟨Equiv.swap 0 1,x,y,hxy,rfl,?_,by first | rfl | simp [Equiv.swap_apply_def],Or.inr (by first | rfl | simp [Equiv.swap_apply_def])⟩
    intro k; fin_cases k <;> first | rfl | simp [twoClanAnchors,Equiv.swap_apply_def]
  · refine ⟨(Equiv.swap 0 1).trans (Equiv.swap 2 3),x,y,hxy,rfl,?_,
      by first | rfl | simp [Equiv.swap_apply_def],Or.inr (by first | rfl | simp [Equiv.swap_apply_def])⟩
    intro k; fin_cases k <;> first | rfl | simp [twoClanAnchors,Equiv.swap_apply_def]
  · refine ⟨c,y,x,hxy.symm,pure_comm x y,?_,by first | rfl | simp [c,Equiv.swap_apply_def],Or.inr (by first | rfl | simp [c,Equiv.swap_apply_def])⟩
    intro k; fin_cases k <;> first | rfl | simp [c,twoClanAnchors,Equiv.swap_apply_def]
  · refine ⟨c.trans (Equiv.swap 0 1),y,x,hxy.symm,pure_comm x y,?_,
      by first | rfl | simp [c,Equiv.swap_apply_def],Or.inr (by first | rfl | simp [c,Equiv.swap_apply_def])⟩
    intro k; fin_cases k <;> first | rfl | simp [c,twoClanAnchors,Equiv.swap_apply_def]
  · refine ⟨c,y,x,hxy.symm,pure_comm x y,?_,by first | rfl | simp [c,Equiv.swap_apply_def],Or.inl (by first | rfl | simp [c,Equiv.swap_apply_def])⟩
    intro k; fin_cases k <;> first | rfl | simp [c,twoClanAnchors,Equiv.swap_apply_def]
  · refine ⟨c.trans (Equiv.swap 2 3),y,x,hxy.symm,pure_comm x y,?_,
      by first | rfl | simp [c,Equiv.swap_apply_def],Or.inr (by first | rfl | simp [c,Equiv.swap_apply_def])⟩
    intro k; fin_cases k <;> first | rfl | simp [c,twoClanAnchors,Equiv.swap_apply_def]
  · refine ⟨(c.trans (Equiv.swap 2 3)).trans (Equiv.swap 0 1),
      y,x,hxy.symm,pure_comm x y,?_,by first | rfl | simp [c,Equiv.swap_apply_def],Or.inr (by first | rfl | simp [c,Equiv.swap_apply_def])⟩
    intro k; fin_cases k <;> first | rfl | simp [c,twoClanAnchors,Equiv.swap_apply_def]
  · refine ⟨c.trans (Equiv.swap 2 3),y,x,hxy.symm,pure_comm x y,?_,
      by first | rfl | simp [c,Equiv.swap_apply_def],Or.inl (by first | rfl | simp [c,Equiv.swap_apply_def])⟩
    intro k; fin_cases k <;> first | rfl | simp [c,twoClanAnchors,Equiv.swap_apply_def]

theorem Context.revalue {v : Valuation} {x y a b : Good}
    (h : Context v x y) (e : Equiv.Perm Agent) (hab : a ≠ b)
    (hL : pureGoods a b = pureGoods x y)
    (ha : ∀ k, twoClanAnchors x y (e k) = twoClanAnchors a b k) :
    Context (fun k g => v (e k) g) a b := by
  constructor
  · intro k g; exact h.nonnegative (e k) g
  · exact hab
  · intro k g
    simpa only [ha k] using h.favorite (e k) g
  · intro k T hT hc
    have hT' : T ⊆ pureGoods x y := by simpa only [hL] using hT
    simpa only [value, ha k] using h.pairCap (e k) T hT' hc

theorem PaidTriple.revalue {v : Valuation} {x y a b : Good}
    (e : Equiv.Perm Agent) (hL : pureGoods a b = pureGoods x y)
    (ha : ∀ k, twoClanAnchors x y (e k) = twoClanAnchors a b k)
    {i k : Agent} (hk : e k = i) {T : Finset Good}
    (hT : PaidTriple v x y i T) :
    PaidTriple (fun k g => v (e k) g) a b k T := by
  refine ⟨?_,hT.2.1,?_⟩
  · simpa only [hL] using hT.1
  · have hh := hT.2.2
    rw [← hk, ha k] at hh
    simpa only [value] using hh

private theorem atom_le {v : Valuation} (hn : Nonnegative v) (i : Agent)
    {T : Finset Good} {g : Good} (hg : g ∈ T) : v i g ≤ value v i T := by
  exact Finset.single_le_sum (fun a _ => hn i a) hg

private theorem pair_head {v : Valuation} (i : Agent) {a b : Good}
    (hab : a ≠ b) {r : ℝ} (ha : v i a ≤ r) (hb : v i b ≤ r) :
    HeadBound v i {a,b} r := by
  intro g hg
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl
  · simpa [value,hab,hab.symm] using hb
  · simpa [value,hab,hab.symm] using ha

private theorem pure_not_native {x y : Good} {T : Finset Good}
    (hT : T ⊆ pureGoods x y) : x ∉ T ∧ y ∉ T := by
  constructor
  · intro hx; exact (mem_pureGoods.mp (hT hx)).1 rfl
  · intro hy; exact (mem_pureGoods.mp (hT hy)).2 rfl

/-- Two disjoint triples leave one actual pure label. -/
theorem paid_triples_remainder {v : Valuation} {x y : Good}
    (h : Context v x y) {i j : Agent} {T U : Finset Good}
    (hT : PaidTriple v x y i T) (hU : PaidTriple v x y j U)
    (hd : Disjoint T U) :
    ∃ t : Good, t ∈ pureGoods x y ∧ t ∉ T ∧ t ∉ U ∧
      T ∪ U ∪ {t} = pureGoods x y := by
  classical
  let R := pureGoods x y \ (T ∪ U)
  have hR : R.card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset hT.1 hU.1),
      pureGoods_card h.distinct, Finset.card_union_of_disjoint hd,hT.2.1,hU.2.1]
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp hR
  have htR : t ∈ R := by rw [ht]; simp
  have hdR := Finset.mem_sdiff.mp htR
  refine ⟨t,hdR.1,?_,?_,?_⟩
  · intro htm; exact hdR.2 (Finset.mem_union_left U htm)
  · intro htm; exact hdR.2 (Finset.mem_union_right T htm)
  · rw [← ht]
    exact Finset.union_sdiff_of_subset (Finset.union_subset hT.1 hU.1)

/-- Checked funded-bank infrastructure applies to opposite-clan paid triples. -/
theorem opposite_paid_triples {v : Valuation} {x y : Good}
    (h : Context v x y) {T U : Finset Good}
    (hT : PaidTriple v x y 0 T) (hU : PaidTriple v x y 2 U)
    (hd : Disjoint T U) : HasCompleteEFX v := by
  have hx : x ∉ T ∪ U := by
    simpa using (pure_not_native (Finset.union_subset hT.1 hU.1)).1
  have hy : y ∉ T ∪ U := by
    simpa using (pure_not_native (Finset.union_subset hT.1 hU.1)).2
  exact complete_two_funded_banks h.nonnegative h.favorite
    (a := 0) (b := 2) (c := 1) (d := 3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    T U (by rw [hT.2.1,hU.2.1]; decide) hd hT.2.2.le hU.2.2.le
    hx hy h.distinct (fun i => paidTriple_head h hT i)
    (fun i => paidTriple_head h hU i)

/-- Spend the other clan's greatest exposed two-head when both funded
triples belong to the same clan. The old omitted label is physically retained. -/
theorem same_clan_crop {v : Valuation} {x y : Good}
    (h : Context v x y) {T U E : Finset Good}
    (hT : PaidTriple v x y 0 T) (hU : PaidTriple v x y 1 U)
    (hd : Disjoint T U) (t : Good) (htL : t ∈ pureGoods x y)
    (htT : t ∉ T) (htU : t ∉ U)
    (hE : E ⊆ T) (hEc : E.card = 2)
    (hET : HeadBound v 2 T (value v 2 E))
    (hEU : HeadBound v 2 U (value v 2 E))
    (hhigh : v 2 x + v 2 t < value v 2 E) : HasCompleteEFX v := by
  classical
  have hrem : (T \ E).card = 1 := by
    rw [Finset.card_sdiff_of_subset hE,hT.2.1,hEc]
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hrem
  have ham : a ∈ T \ E := by rw [ha]; simp
  have haT := (Finset.mem_sdiff.mp ham).1
  have haE := (Finset.mem_sdiff.mp ham).2
  have hEL : E ⊆ pureGoods x y := hE.trans hT.1
  have htE : t ∉ E := fun ht => htT (hE ht)
  have haU : a ∉ U := Finset.disjoint_left.mp hd haT
  have hat : a ≠ t := by intro he; exact htT (he ▸ haT)
  have hEUD : Disjoint E U := hd.mono_left hE
  have hxT := (pure_not_native hT.1).1
  have hyT := (pure_not_native hT.1).2
  have hxU := (pure_not_native hU.1).1
  have hyU := (pure_not_native hU.1).2
  have hxE := (pure_not_native hEL).1
  have hyE := (pure_not_native hEL).2
  have hax := (mem_pureGoods.mp (hT.1 haT)).1
  have hay := (mem_pureGoods.mp (hT.1 haT)).2
  have htx := (mem_pureGoods.mp htL).1
  have hty := (mem_pureGoods.mp htL).2
  let X : Agent → Finset Good := ![{x,a},U,insert t E,{y}]
  have hc : Complete X := by
    apply complete_of_disjoint_card
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [X,Finset.disjoint_insert_left,Finset.disjoint_insert_right,hat.symm,h.distinct.symm,hay.symm,htx.symm,hty.symm,hEUD.symm]
    · rw [Fin.sum_univ_four]
      simp [X,Finset.card_insert_of_notMem,hax.symm,htE,hEc,hU.2.1]
  have hshape : ∀ j, (X j ⊆ pureGoods x y ∧ (X j).card ≤ 3) ∨ (X j).card ≤ 2 := by
    intro j
    fin_cases j
    · right; simp [X,Finset.card_insert_of_notMem,hax.symm]
    · left; exact ⟨hU.1,by simpa [X,hU.2.1]⟩
    · left
      refine ⟨Finset.insert_subset_iff.mpr ⟨htL,hEL⟩,?_⟩
      simp [X,Finset.card_insert_of_notMem,htE,hEc]
    · right; simp [X]
  have hfloor : ∀ i, i ≠ 2 → v i (twoClanAnchors x y i) ≤ value v i (X i) := by
    intro i hi
    fin_cases i
    · exact atom_le h.nonnegative 0 (by simp [X])
    · simpa [X,twoClanAnchors] using hU.2.2.le
    · exact False.elim (hi rfl)
    · simp [X,twoClanAnchors,value]
  have hEnew : value v 2 E ≤ value v 2 (X 2) :=
    value_subset_monotone h.nonnegative 2 (Finset.subset_insert t E)
  have hxnew : v 2 x ≤ value v 2 (X 2) := by
    have ht0 := h.nonnegative 2 t
    linarith
  have hanew : v 2 a ≤ value v 2 (X 2) := by
    obtain ⟨g,hg⟩ := Finset.card_pos.mp (by rw [hEc]; decide : 0 < E.card)
    have hag : a ≠ g := by intro he; exact haE (he.symm ▸ hg)
    exact (atom_le h.nonnegative 2 (Finset.mem_erase.mpr ⟨hag,haT⟩)).trans
      ((hET g (hE hg)).trans hEnew)
  apply complete_from_native_floors_except h X hc hshape 2 hfloor
  intro j
  fin_cases j
  · exact pair_head 2 hax.symm hxnew hanew
  · exact fun g hg => (hEU g hg).trans hEnew
  · exact fun g hg => value_erase_le v h.nonnegative 2 (X 2) g hg
  · intro g hg
    have he : g = y := Finset.mem_singleton.mp hg
    subst g
    simpa [X,value] using value_nonnegative v h.nonnegative 2 (X 2)

/-- All two distinct same-clan paid triples, including the nonnative
observer's head-spending repair. -/
theorem same_clan_paid_triples {v : Valuation} {x y : Good}
    (h : Context v x y) {T U : Finset Good}
    (hT : PaidTriple v x y 0 T) (hU : PaidTriple v x y 1 U)
    (hd : Disjoint T U) : HasCompleteEFX v := by
  classical
  obtain ⟨t,htL,htT,htU,hstock⟩ := paid_triples_remainder h hT hU hd
  let F := (Finset.univ : Finset (Finset Good)).filter
    (fun E => E.card = 2 ∧ (E ⊆ T ∨ E ⊆ U))
  have memF (E : Finset Good) : E ∈ F ↔ E.card = 2 ∧ (E ⊆ T ∨ E ⊆ U) := by
    simp [F]
  have hFn : F.Nonempty := by
    obtain ⟨g,hg⟩ := Finset.card_pos.mp (by rw [hT.2.1]; decide : 0 < T.card)
    refine ⟨T.erase g,(memF _).mpr ⟨?_,Or.inl (Finset.erase_subset _ _)⟩⟩
    rw [Finset.card_erase_of_mem hg,hT.2.1]
  obtain ⟨E,hEm,hmax⟩ := Finset.exists_max_image F (value v 2) hFn
  obtain ⟨hEc,hEplace⟩ := (memF E).mp hEm
  have hET : HeadBound v 2 T (value v 2 E) := by
    intro g hg
    apply hmax _ ((memF _).mpr ⟨?_,Or.inl (Finset.erase_subset _ _)⟩)
    rw [Finset.card_erase_of_mem hg,hT.2.1]
  have hEU : HeadBound v 2 U (value v 2 E) := by
    intro g hg
    apply hmax _ ((memF _).mpr ⟨?_,Or.inr (Finset.erase_subset _ _)⟩)
    rw [Finset.card_erase_of_mem hg,hU.2.1]
  by_cases hh : value v 2 E ≤ v 2 x + v 2 t
  · have hxT := (pure_not_native hT.1).1
    have hyT := (pure_not_native hT.1).2
    have hxU := (pure_not_native hU.1).1
    have hyU := (pure_not_native hU.1).2
    have htx := (mem_pureGoods.mp htL).1
    have hty := (mem_pureGoods.mp htL).2
    let X : Agent → Finset Good := ![T,U,{x,t},{y}]
    have hc : Complete X := by
      apply complete_of_disjoint_card
      · intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp_all [X,Finset.disjoint_insert_left,Finset.disjoint_insert_right,hd.symm,h.distinct.symm,hty.symm]
      · rw [Fin.sum_univ_four]
        simp [X,hT.2.1,hU.2.1,Finset.card_insert_of_notMem,htx.symm]
    have hshape : ∀ j, (X j ⊆ pureGoods x y ∧ (X j).card ≤ 3) ∨ (X j).card ≤ 2 := by
      intro j
      fin_cases j
      · exact Or.inl ⟨hT.1,by simpa [X,hT.2.1]⟩
      · exact Or.inl ⟨hU.1,by simpa [X,hU.2.1]⟩
      · right; simp [X,Finset.card_insert_of_notMem,htx.symm]
      · right; simp [X]
    apply complete_from_native_floors_except h X hc hshape 2
    · intro i hi
      fin_cases i
      · simpa [X,twoClanAnchors] using hT.2.2.le
      · simpa [X,twoClanAnchors] using hU.2.2.le
      · exact False.elim (hi rfl)
      · simp [X,twoClanAnchors,value]
    · intro j
      fin_cases j
      · intro g hg
        simpa [X,value,htx.symm] using (hET g hg).trans hh
      · intro g hg
        simpa [X,value,htx.symm] using (hEU g hg).trans hh
      · exact fun g hg => value_erase_le v h.nonnegative 2 (X 2) g hg
      · intro g hg
        have he : g = y := Finset.mem_singleton.mp hg
        subst g
        simpa [X,value] using value_nonnegative v h.nonnegative 2 (X 2)
  have hhigh := lt_of_not_ge hh
  rcases hEplace with hE | hE
  · exact same_clan_crop h hT hU hd t htL htT htU hE hEc hET hEU hhigh
  · let e : Equiv.Perm Agent := Equiv.swap 0 1
    have he : ∀ k, twoClanAnchors x y (e k) = twoClanAnchors x y k := by
      intro k; fin_cases k <;> simp [e,twoClanAnchors]
    have hnew := h.revalue e h.distinct rfl he
    have hU' := hU.revalue e rfl he (show e 0 = 1 by simp [e])
    have hT' := hT.revalue e rfl he (show e 1 = 0 by simp [e])
    apply unpermute_rows_complete_efx e
    apply same_clan_crop hnew hU' hT' hd.symm t htL htU htT hE hEc
    · simpa [HeadBound,value,e] using hEU
    · simpa [HeadBound,value,e] using hET
    · simpa [value,e] using hhigh

theorem distinct_rows_paid_triples {v : Valuation} {x y : Good}
    (h : Context v x y) {i j : Agent} (hij : i ≠ j) {T U : Finset Good}
    (hT : PaidTriple v x y i T) (hU : PaidTriple v x y j U)
    (hd : Disjoint T U) : HasCompleteEFX v := by
  obtain ⟨e,a,b,hab,hL,ha,hei,hej⟩ := normalize_paid_rows x y h.distinct i j hij
  have hnew := h.revalue e hab hL ha
  have hT' := hT.revalue e hL ha hei
  apply unpermute_rows_complete_efx e
  rcases hej with hej | hej
  · exact same_clan_paid_triples hnew hT' (hU.revalue e hL ha hej) hd
  · exact opposite_paid_triples hnew hT' (hU.revalue e hL ha hej) hd

theorem sdiff_stock {L T : Finset Good} (hT : T ⊆ L) : ScalarStock L T (L \ T) := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro g hg hg'
    exact (Finset.mem_sdiff.mp hg').2 hg
  · exact Finset.union_sdiff_of_subset hT

private theorem normalize_cutter (x y : Good) (hxy : x ≠ y) (i : Agent) :
    ∃ (e : Equiv.Perm Agent) (a b : Good), a ≠ b ∧
      pureGoods a b = pureGoods x y ∧ e 1 = i ∧
      ∀ k, twoClanAnchors x y (e k) = twoClanAnchors a b k := by
  classical
  fin_cases i
  · refine ⟨Equiv.swap 0 1,x,y,hxy,rfl,by simp,?_⟩
    intro k; fin_cases k <;> simp [twoClanAnchors]
  · refine ⟨Equiv.refl Agent,x,y,hxy,rfl,rfl,?_⟩
    intro k; rfl
  · refine ⟨(Equiv.swap 0 3).trans (Equiv.swap 1 2),
      y,x,hxy.symm,pure_comm x y,by simp,?_⟩
    intro k; fin_cases k <;> simp [twoClanAnchors]
  · refine ⟨(Equiv.swap 0 2).trans (Equiv.swap 1 3),
      y,x,hxy.symm,pure_comm x y,by simp,?_⟩
    intro k; fin_cases k <;> simp [twoClanAnchors]

private theorem funded_scalar_three_four {v : Valuation} {x y : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v)
    {P W : Finset Good} (hc : ScalarCut v 1 (pureGoods x y) P W)
    (hPc : P.card = 3) (hWc : W.card = 4)
    (hpaid : v 1 x < value v 1 P) : HasCompleteEFX v := by
  have hs : ScalarStock (pureGoods x y) P W := ⟨hc.1,hc.2.1⟩
  have hP : PaidTriple v x y 1 P := ⟨hs.left_subset,hPc,hpaid⟩
  have caps (j : Agent) (hj : j ≠ 1) :
      HeadBound v j W (v j (twoClanAnchors x y j)) := by
    intro g hg
    by_contra! hbad
    have hQ : PaidTriple v x y j (W.erase g) :=
      ⟨(Finset.erase_subset _ _).trans hs.right_subset,
        by rw [Finset.card_erase_of_mem hg,hWc],hbad⟩
    exact hno (distinct_rows_paid_triples h hj.symm hP hQ
      (hs.disjoint.mono_right (Finset.erase_subset _ _)))
  exact scalar_cut_with_bare_guards h.nonnegative h.distinct hc
    (h.pairCap.head 0 P hs.left_subset (by omega)) (caps 0 (by decide))
    (h.pairCap.head 3 P hs.left_subset (by omega)) (caps 3 (by decide))

/-- A single row's two disjoint paid triples give a funded 3/4 scalar
cut through the checkpoint's exact floor-and-width scalar theorem. -/
theorem own_paid_triples {v : Valuation} {x y : Good}
    (h : Context v x y) (i : Agent) {T U : Finset Good}
    (hT : PaidTriple v x y i T) (hU : PaidTriple v x y i U)
    (hd : Disjoint T U) : HasCompleteEFX v := by
  obtain ⟨e,a,b,hab,hL,hei,ha⟩ := normalize_cutter x y h.distinct i
  have hnew := h.revalue e hab hL ha
  have hT' := hT.revalue e hL ha hei
  have hU' := hU.revalue e hL ha hei
  apply unpermute_rows_complete_efx e
  let w : Valuation := fun k g => v (e k) g
  change HasCompleteEFX w
  by_contra hno
  let q := min (value w 1 T) (value w 1 U)
  have hq : w 1 a < q := lt_min hT'.2.2 hU'.2.2
  let V := pureGoods a b \ T
  have hs : ScalarStock (pureGoods a b) T V := sdiff_stock hT'.1
  have hUV : U ⊆ V := by
    intro g hg
    exact Finset.mem_sdiff.mpr ⟨hU'.1 hg,Finset.disjoint_left.mp hd.symm hg⟩
  have hVc : V.card = 4 := by
    rw [Finset.card_sdiff_of_subset hT'.1,pureGoods_card hab,hT'.2.1]
  obtain ⟨P,W,hPW,hPc,hWc,hqP,hqW,hcut⟩ :=
    exists_scalar_cut_with_floor_and_width hnew.nonnegative 1
      (pureGoods a b) 3 q
      (fun S hS hSc g hg => (hnew.pairCap.head 1 S hS (by omega) g hg).trans hq.le)
      ⟨T,V,hs,by rw [hT'.2.1],by rw [hVc]; decide,
        min_le_left _ _,(min_le_right _ _).trans
          (value_subset_monotone hnew.nonnegative 1 hUV)⟩
  have hsum : P.card + W.card = 7 := by
    rw [← Finset.card_union_of_disjoint hPW.disjoint,hPW.union_eq,pureGoods_card hab]
  have hcut' : ScalarCut w 1 (pureGoods a b) P W :=
    ⟨hPW.disjoint,hPW.union_eq,hcut⟩
  by_cases hP3 : P.card = 3
  · exact hno (funded_scalar_three_four hnew hno hcut' hP3 (by omega) (hq.trans_le hqP))
  · exact hno (funded_scalar_three_four hnew hno
      (scalarCut_swap w 1 _ P W hcut') (by omega) (by omega) (hq.trans_le hqW))

/-- In a genuine residual, all rows' strict paid-triple families together
are intersecting, including two witnesses funded at one and the same row. -/
theorem paid_triples_intersect {v : Valuation} {x y : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v)
    (i j : Agent) (T U : Finset Good)
    (hT : PaidTriple v x y i T) (hU : PaidTriple v x y j U) :
    ¬ Disjoint T U := by
  intro hd
  by_cases hij : i = j
  · subst j
    exact hno (own_paid_triples h i hT hU hd)
  · exact hno (distinct_rows_paid_triples h hij hT hU hd)

/-- A paid triple's physical complement has the pure-three cap at every row. -/
theorem complement_cap {v : Valuation} {x y : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v)
    {i : Agent} {T : Finset Good} (hT : PaidTriple v x y i T) (j : Agent) :
    CapAt v j (pureGoods x y \ T) 3 (v j (twoClanAnchors x y j)) := by
  intro U hU hc
  by_cases hc2 : U.card ≤ 2
  · exact h.pairCap j U (hU.trans Finset.sdiff_subset) hc2
  · by_contra! hbad
    have hpaid : PaidTriple v x y j U :=
      ⟨hU.trans Finset.sdiff_subset,by omega,hbad⟩
    apply paid_triples_intersect h hno i j T U hT hpaid
    apply Finset.disjoint_left.mpr
    intro g hg hg'
    exact (Finset.mem_sdiff.mp (hU hg')).2 hg

/-- Opposite active rows can use any paid triple when its whole complement
buys all of the triple's actual deletion heads. -/
private theorem opposite_complement_normal {v : Valuation} {x y : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v)
    {T : Finset Good} (hT : PaidTriple v x y 1 T)
    (hpays : HeadBound v 2 T (value v 2 (pureGoods x y \ T))) :
    HasCompleteEFX v := by
  let W := pureGoods x y \ T
  have hs : ScalarStock (pureGoods x y) T W := sdiff_stock hT.1
  have hWc : W.card = 4 := by
    rw [Finset.card_sdiff_of_subset hT.1,pureGoods_card h.distinct,hT.2.1]
  exact complete_pure_cut h.nonnegative h.distinct hs
    (paidTriple_head h hT 0)
    ((complement_cap h hno hT 0).head (fun _ hg => hg) (by omega))
    (fun g hg => ((complement_cap h hno hT 1).head
      (fun _ hg => hg) (by change W.card ≤ 4; omega) g hg).trans hT.2.2.le)
    hpays (paidTriple_head h hT 3)
    ((complement_cap h hno hT 3).head (fun _ hg => hg) (by omega))

/-- Every opposite-clan row must strictly veto the whole complement of
every paid triple in a residual. The veto is a literal physical head. -/
theorem opposite_complement_veto {v : Valuation} {x y : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v)
    {i j : Agent} (hopp : twoClanAnchors x y i ≠ twoClanAnchors x y j)
    {T : Finset Good} (hT : PaidTriple v x y i T) :
    ¬ HeadBound v j T (value v j (pureGoods x y \ T)) := by
  intro hhead
  have hij : i ≠ j := by intro he; exact hopp (congrArg (twoClanAnchors x y) he)
  obtain ⟨e,a,b,hab,hL,ha,hei,hej⟩ := normalize_paid_rows x y h.distinct i j hij
  have hnotSame : e 1 ≠ j := by
    intro hh
    apply hopp
    have hsame : twoClanAnchors x y (e 0) = twoClanAnchors x y (e 1) :=
      (ha 0).trans (ha 1).symm
    simpa only [hei,hh] using hsame
  have hej2 : e 2 = j := hej.resolve_left hnotSame
  let f : Equiv.Perm Agent := (Equiv.swap 0 1).trans e
  have hf1 : f 1 = i := by simp [f,hei]
  have hf2 : f 2 = j := by simp [f,hej2]
  have hfa : ∀ k, twoClanAnchors x y (f k) = twoClanAnchors a b k := by
    intro k
    change twoClanAnchors x y (e (Equiv.swap 0 1 k)) = _
    rw [ha]
    fin_cases k <;> simp [twoClanAnchors]
  have hfctx := h.revalue f hab hL hfa
  have hfpaid := hT.revalue f hL hfa hf1
  have hfno : ¬ HasCompleteEFX (fun k g => v (f k) g) :=
    fun hh => hno (unpermute_rows_complete_efx f hh)
  apply hno
  apply unpermute_rows_complete_efx f
  apply opposite_complement_normal hfctx hfno hfpaid
  simpa only [HeadBound,value,hf2,hL] using hhead

private theorem subset_erase_subset {S T : Finset Good} (h : S ⊆ T) (g : Good) :
    S.erase g ⊆ T.erase g := by
  intro a ha
  exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ha).1,
    h (Finset.mem_of_mem_erase ha)⟩

private theorem subset_in_head {v : Valuation} (hn : Nonnegative v) (i : Agent)
    {S T : Finset Good} (h : S ⊆ T) (hc : S.card < T.card) :
    ∃ g ∈ T, value v i S ≤ value v i (T.erase g) := by
  classical
  have hex : ∃ g ∈ T, g ∉ S := by
    by_contra! hh
    have hh' : T ⊆ S := fun g hg => hh g hg
    exact (not_lt_of_ge (Finset.card_le_card hh')) hc
  obtain ⟨g,hg,hgS⟩ := hex
  refine ⟨g,hg,value_subset_monotone hn i ?_⟩
  intro a ha
  refine Finset.mem_erase.mpr ⟨?_,h ha⟩
  intro he
  exact hgS (he ▸ ha)

private theorem left_into_complement {L P W U : Finset Good}
    (hs : ScalarStock L P W) (hU : U ⊆ W) : P ⊆ L \ U := by
  intro g hg
  exact Finset.mem_sdiff.mpr ⟨hs.left_subset hg,
    fun hu => Finset.disjoint_left.mp hs.disjoint hg (hU hu)⟩

/-- The same-clan complement reversal is essential here: these caps are
restricted to the large side of C's particular cut, not global pure-three caps. -/
theorem restricted_scalar_caps {v : Valuation} {x y : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v)
    {P W : Finset Good} (hc : ScalarCut v 2 (pureGoods x y) P W)
    (hW : 4 ≤ W.card) (j : Agent) (hj : j = 0 ∨ j = 1 ∨ j = 3) :
    CapAt v j W 3 (v j (twoClanAnchors x y j)) := by
  intro U hU hUc
  have hs : ScalarStock (pureGoods x y) P W := ⟨hc.1,hc.2.1⟩
  by_cases hU2 : U.card ≤ 2
  · exact h.pairCap j U (hU.trans hs.right_subset) hU2
  by_contra! hpaid
  have hU3 : U.card = 3 := by omega
  have hUp : PaidTriple v x y j U := ⟨hU.trans hs.right_subset,hU3,hpaid⟩
  have hPV : P ⊆ pureGoods x y \ U := left_into_complement hs hU
  have hPVprice := value_subset_monotone h.nonnegative 2 hPV
  rcases hj with rfl | rfl | rfl
  · apply opposite_complement_veto h hno
      (show twoClanAnchors x y 0 ≠ twoClanAnchors x y 2 from h.distinct) hUp
    obtain ⟨g,hg,hhead⟩ := subset_in_head h.nonnegative 2 hU (by omega)
    intro a ha
    exact (value_erase_le v h.nonnegative 2 U a ha).trans
      (hhead.trans ((hc.2.2.2 g hg).trans hPVprice))
  · apply opposite_complement_veto h hno
      (show twoClanAnchors x y 1 ≠ twoClanAnchors x y 2 from h.distinct) hUp
    obtain ⟨g,hg,hhead⟩ := subset_in_head h.nonnegative 2 hU (by omega)
    intro a ha
    exact (value_erase_le v h.nonnegative 2 U a ha).trans
      (hhead.trans ((hc.2.2.2 g hg).trans hPVprice))
  · let V := pureGoods x y \ U
    have hVs : ScalarStock (pureGoods x y) U V := sdiff_stock hUp.1
    have hVc : V.card = 4 := by
      rw [Finset.card_sdiff_of_subset hUp.1,pureGoods_card h.distinct,hU3]
    have hbad := opposite_complement_veto h hno
      (show twoClanAnchors x y 3 ≠ twoClanAnchors x y 0 from h.distinct.symm) hUp
    obtain ⟨g,hg,hgain⟩ := (not_headBound_iff v 0 U (value v 0 V)).mp hbad
    have hwhole : value v 0 V < value v 0 U :=
      hgain.trans_le (value_erase_le v h.nonnegative 0 U g hg)
    have hC : HeadBound v 2 U (value v 2 V) := by
      intro a ha
      exact (value_subset_monotone h.nonnegative 2 (subset_erase_subset hU a)).trans
        ((hc.2.2.2 a (hU ha)).trans hPVprice)
    let X : Agent → Finset Good := ![U,{x},V,{y}]
    apply hno
    apply complete_of_two_pure_heads h.nonnegative x y U V X
      (complete_swap_first (pure_partition_complete h.distinct hVs))
    · intro i; fin_cases i <;> simp [X]
    · intro i a ha
      fin_cases i
      · exact value_erase_le v h.nonnegative 0 U a ha
      · simpa [X,value,twoClanAnchors] using paidTriple_head h hUp 1 a ha
      · exact hC a ha
      · simpa [X,value,twoClanAnchors] using paidTriple_head h hUp 3 a ha
    · intro i a ha
      fin_cases i
      · exact (value_erase_le v h.nonnegative 0 V a ha).trans hwhole.le
      · simpa [X,value,twoClanAnchors] using
          (complement_cap h hno hUp 1).head (fun _ ht => ht) (by change V.card ≤ 4; omega) a ha
      · exact value_erase_le v h.nonnegative 2 V a ha
      · simpa [X,value,twoClanAnchors] using
          (complement_cap h hno hUp 3).head (fun _ ht => ht) (by change V.card ≤ 4; omega) a ha

private theorem cutter_two_with_guards {v : Valuation} {x y : Good}
    (h : Context v x y) {P W : Finset Good}
    (hc : ScalarCut v 2 (pureGoods x y) P W)
    (h0P : HeadBound v 0 P (v 0 x)) (h0W : HeadBound v 0 W (v 0 x))
    (h3P : HeadBound v 3 P (v 3 y)) (h3W : HeadBound v 3 W (v 3 y)) :
    HasCompleteEFX v := by
  have hs : ScalarStock (pureGoods x y) P W := ⟨hc.1,hc.2.1⟩
  rcases le_total (value v 1 P) (value v 1 W) with hchoose | hchoose
  · exact complete_pure_cut h.nonnegative h.distinct hs.symm
      h0W h0P (fun g hg => (value_erase_le v h.nonnegative 1 P g hg).trans hchoose)
      hc.2.2.2 h3W h3P
  · exact complete_pure_cut h.nonnegative h.distinct hs
      h0P h0W (fun g hg => (value_erase_le v h.nonnegative 1 W g hg).trans hchoose)
      hc.2.2.1 h3P h3W

theorem scalar_three_four_complete {v : Valuation} {x y : Good}
    (h : Context v x y) {P W : Finset Good}
    (hc : ScalarCut v 2 (pureGoods x y) P W)
    (hP : P.card = 3) (hW : W.card = 4) : HasCompleteEFX v := by
  by_contra hno
  have hs : ScalarStock (pureGoods x y) P W := ⟨hc.1,hc.2.1⟩
  exact hno (cutter_two_with_guards h hc
    (h.pairCap.head 0 P hs.left_subset (by omega))
    ((restricted_scalar_caps h hno hc (by omega) 0 (Or.inl rfl)).head
      (fun _ ht => ht) (by omega))
    (h.pairCap.head 3 P hs.left_subset (by omega))
    ((restricted_scalar_caps h hno hc (by omega) 3 (Or.inr (Or.inr rfl))).head
      (fun _ ht => ht) (by omega)))

private theorem cutter_transfer {v : Valuation} {x y : Good}
    (h : Context v x y) {P W : Finset Good}
    (hc : ScalarCut v 2 (pureGoods x y) P W) {t : Good} (ht : t ∈ W) :
    HeadBound v 2 (W.erase t) (value v 2 (insert t P)) := by
  intro g hg
  have hh : (W.erase t).erase g ⊆ W.erase g :=
    subset_erase_subset (Finset.erase_subset _ _) g
  exact (value_subset_monotone h.nonnegative 2 hh).trans
    ((hc.2.2.2 g (Finset.mem_of_mem_erase hg)).trans
      (value_subset_monotone h.nonnegative 2 (Finset.subset_insert t P)))

private theorem two_five_trial {v : Valuation} {x y : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v) {P W : Finset Good}
    (hc : ScalarCut v 2 (pureGoods x y) P W) (hP : P.card = 2) (hW : W.card = 5)
    {t : Good} (ht : t ∈ W)
    (haccept : HeadBound v 1 (insert t P) (value v 1 (W.erase t))) :
    HasCompleteEFX v := by
  have hs : ScalarStock (pureGoods x y) P W := ⟨hc.1,hc.2.1⟩
  have hnew := hs.transfer ht
  have htP : t ∉ P := Finset.disjoint_left.mp hs.disjoint.symm ht
  have hQc : (insert t P).card = 3 := by rw [Finset.card_insert_of_notMem htP,hP]
  have hUc : (W.erase t).card = 4 := by rw [Finset.card_erase_of_mem ht,hW]
  exact complete_pure_cut h.nonnegative h.distinct hnew.symm
    ((restricted_scalar_caps h hno hc (by omega) 0 (Or.inl rfl)).head
      (Finset.erase_subset _ _) (by omega))
    (h.pairCap.head 0 _ hnew.left_subset (by omega)) haccept
    (cutter_transfer h hc ht)
    ((restricted_scalar_caps h hno hc (by omega) 3 (Or.inr (Or.inr rfl))).head
      (Finset.erase_subset _ _) (by omega))
    (h.pairCap.head 3 _ hnew.left_subset (by omega))

private theorem two_five_trial_at {v : Valuation} {x y : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v) {P W : Finset Good}
    (hc : ScalarCut v 2 (pureGoods x y) P W) (hP : P.card = 2) (hW : W.card = 5)
    (i : Agent) (hi : i = 0 ∨ i = 1) {t : Good} (ht : t ∈ W)
    (haccept : HeadBound v i (insert t P) (value v i (W.erase t))) :
    HasCompleteEFX v := by
  rcases hi with rfl | rfl
  · let e : Equiv.Perm Agent := Equiv.swap 0 1
    have he : ∀ k, twoClanAnchors x y (e k) = twoClanAnchors x y k := by
      intro k; fin_cases k <;> simp [e,twoClanAnchors]
    have hnew := h.revalue e h.distinct rfl he
    have hno' : ¬ HasCompleteEFX (fun k g => v (e k) g) :=
      fun hh => hno (unpermute_rows_complete_efx e hh)
    apply unpermute_rows_complete_efx e
    exact two_five_trial hnew hno'
      (by simpa [ScalarCut,ScalarEFX,value,e] using hc) hP hW ht
      (by simpa [HeadBound,value,e] using haccept)
  · exact two_five_trial h hno hc hP hW ht haccept

/-- The cheapest-crop failure gives every complement reversal at each
of the two physical x-rows, with strictness coming only from actual debt. -/
theorem two_five_complement_strict {v : Valuation} {x y : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v) {P W : Finset Good}
    (hc : ScalarCut v 2 (pureGoods x y) P W) (hP : P.card = 2) (hW : W.card = 5)
    (i : Agent) (hi : i = 0 ∨ i = 1) :
    ∀ t ∈ W, value v i (W.erase t) < value v i (insert t P) := by
  classical
  have hs : ScalarStock (pureGoods x y) P W := ⟨hc.1,hc.2.1⟩
  obtain ⟨u,hu,hmin⟩ := Finset.exists_min_image W (v i)
    (Finset.card_pos.mp (by rw [hW]; decide))
  have hbad : ¬ HeadBound v i (insert u P) (value v i (W.erase u)) :=
    fun ha => hno (two_five_trial_at h hno hc hP hW i hi hu ha)
  obtain ⟨g,hg,hdebt⟩ := (not_headBound_iff v i _ _).mp hbad
  have hrejected := hdebt.trans_le (value_erase_le v h.nonnegative i (insert u P) g hg)
  have notP (a : Good) (ha : a ∈ W) : a ∉ P :=
    Finset.disjoint_left.mp hs.disjoint.symm ha
  intro t ht
  have hprice := hmin t ht
  have hwu := value_erase v i u W hu
  have hwt := value_erase v i t W ht
  have hpu := value_insert v i u P (notP u hu)
  have hpt := value_insert v i t P (notP t ht)
  linarith

/-- Entire 2/5 cutter branch under pair caps, including either bare
observer's four-head spend and both simultaneous vetoes. -/
theorem scalar_two_five_complete {v : Valuation} {x y : Good}
    (h : Context v x y) {P W : Finset Good}
    (hc : ScalarCut v 2 (pureGoods x y) P W)
    (hP : P.card = 2) (hW : W.card = 5) : HasCompleteEFX v := by
  classical
  by_contra hno
  have hs : ScalarStock (pureGoods x y) P W := ⟨hc.1,hc.2.1⟩
  have cap0 := restricted_scalar_caps h hno hc (by omega) 0 (Or.inl rfl)
  have cap1 := restricted_scalar_caps h hno hc (by omega) 1 (Or.inr (Or.inl rfl))
  have cap3 := restricted_scalar_caps h hno hc (by omega) 3 (Or.inr (Or.inr rfl))
  have smallC : value v 2 P ≤ v 2 y := h.pairCap 2 P hs.left_subset (by omega)
  by_cases h0 : HeadBound v 0 W (v 0 x)
  · by_cases h3 : HeadBound v 3 W (v 3 y)
    · exact hno (cutter_two_with_guards h hc
        (h.pairCap.head 0 P hs.left_subset (by omega)) h0
        (h.pairCap.head 3 P hs.left_subset (by omega)) h3)
    obtain ⟨t,ht,hpaid⟩ := (not_headBound_iff v 3 W (v 3 y)).mp h3
    let Q := insert t P
    let U := W.erase t
    have htP : t ∉ P := Finset.disjoint_left.mp hs.disjoint.symm ht
    have hQc : Q.card = 3 := by rw [Finset.card_insert_of_notMem htP,hP]
    have hUc : U.card = 4 := by rw [Finset.card_erase_of_mem ht,hW]
    have hnew : ScalarStock (pureGoods x y) Q U := hs.transfer ht
    have hgrow := two_five_complement_strict h hno hc hP hW 1 (Or.inr rfl) t ht
    let X : Agent → Finset Good := ![{x},Q,{y},U]
    apply hno
    apply complete_of_two_pure_heads h.nonnegative x y Q U X
      (complete_swap_last (pure_partition_complete h.distinct hnew))
    · intro i; fin_cases i <;> simp [X]
    · intro i g hg
      fin_cases i
      · simpa [X,value,twoClanAnchors] using h.pairCap.head 0 Q hnew.left_subset (by omega) g hg
      · exact value_erase_le v h.nonnegative 1 Q g hg
      · simpa [X,value,twoClanAnchors] using h.pairCap.head 2 Q hnew.left_subset (by omega) g hg
      · exact (h.pairCap.head 3 Q hnew.left_subset (by omega) g hg).trans hpaid.le
    · intro i g hg
      fin_cases i
      · simpa [X,value] using cap0.head (Finset.erase_subset _ _) (by change U.card ≤ 4; omega) g hg
      · exact (value_erase_le v h.nonnegative 1 U g hg).trans hgrow.le
      · have hgW : g ∈ W := Finset.mem_of_mem_erase hg
        have hh := (value_subset_monotone h.nonnegative 2
          (subset_erase_subset (Finset.erase_subset t W) g)).trans
          ((hc.2.2.2 g hgW).trans smallC)
        simpa [X,value] using hh
      · exact value_erase_le v h.nonnegative 3 U g hg
  · obtain ⟨t,ht,hpaid⟩ := (not_headBound_iff v 0 W (v 0 x)).mp h0
    let Q := insert t P
    let U := W.erase t
    have htP : t ∉ P := Finset.disjoint_left.mp hs.disjoint.symm ht
    have hQc : Q.card = 3 := by rw [Finset.card_insert_of_notMem htP,hP]
    have hUc : U.card = 4 := by rw [Finset.card_erase_of_mem ht,hW]
    have hnew : ScalarStock (pureGoods x y) Q U := hs.transfer ht
    let X : Agent → Finset Good := ![U,{x},Q,{y}]
    apply hno
    apply complete_of_two_pure_heads h.nonnegative x y U Q X
      (complete_swap_first (pure_partition_complete h.distinct hnew.symm))
    · intro i; fin_cases i <;> simp [X]
    · intro i g hg
      fin_cases i
      · exact value_erase_le v h.nonnegative 0 U g hg
      · simpa [X,value] using cap1.head (Finset.erase_subset _ _) (by change U.card ≤ 4; omega) g hg
      · exact cutter_transfer h hc ht g hg
      · simpa [X,value] using cap3.head (Finset.erase_subset _ _) (by change U.card ≤ 4; omega) g hg
    · intro i g hg
      fin_cases i
      · exact (h.pairCap.head 0 Q hnew.left_subset (by omega) g hg).trans hpaid.le
      · simpa [X,value,twoClanAnchors] using h.pairCap.head 1 Q hnew.left_subset (by omega) g hg
      · exact value_erase_le v h.nonnegative 2 Q g hg
      · simpa [X,value,twoClanAnchors] using h.pairCap.head 3 Q hnew.left_subset (by omega) g hg

/-- A maximum physical k-subset, also dominating all smaller subsets by
nonnegativity. Physical ties may be resolved in the fixed label order. -/
structure TopSet (v : Valuation) (i : Agent) (R : Finset Good) (k : ℕ)
    (Q : Finset Good) : Prop where
  subset : Q ⊆ R
  card : Q.card = k
  maximum : ∀ T : Finset Good, T ⊆ R → T.card ≤ k → value v i T ≤ value v i Q

theorem exists_top_set {v : Valuation} (hn : Nonnegative v) (i : Agent)
    (R : Finset Good) (k : ℕ) (hk : k ≤ R.card) :
    ∃ Q : Finset Good, TopSet v i R k Q := by
  classical
  let F := (Finset.univ : Finset (Finset Good)).filter (fun Q => Q ⊆ R ∧ Q.card = k)
  have memF (Q : Finset Good) : Q ∈ F ↔ Q ⊆ R ∧ Q.card = k := by simp [F]
  have hnF : F.Nonempty := by
    obtain ⟨Q,hQ,hQc⟩ := Finset.exists_subset_card_eq hk
    exact ⟨Q,(memF Q).mpr ⟨hQ,hQc⟩⟩
  obtain ⟨Q,hQ,hmax⟩ := Finset.exists_max_image F (value v i) hnF
  obtain ⟨hQR,hQc⟩ := (memF Q).mp hQ
  refine ⟨Q,hQR,hQc,?_⟩
  intro T hT hc
  obtain ⟨U,hTU,hUR,hUc⟩ := Finset.exists_subsuperset_card_eq hT hc hk
  exact (value_subset_monotone hn i hTU).trans (hmax U ((memF U).mpr ⟨hUR,hUc⟩))

theorem TopSet.exchange {v : Valuation} {i : Agent} {R Q : Finset Good}
    {k : ℕ} (h : TopSet v i R k Q) {a b : Good}
    (ha : a ∈ Q) (hb : b ∈ R) (hbQ : b ∉ Q) : v i b ≤ v i a := by
  have hbE : b ∉ Q.erase a := fun hh => hbQ (Finset.mem_of_mem_erase hh)
  have hsub : insert b (Q.erase a) ⊆ R :=
    Finset.insert_subset_iff.mpr ⟨hb,(Finset.erase_subset _ _).trans h.subset⟩
  have hc : (insert b (Q.erase a)).card ≤ k := by
    rw [Finset.card_insert_of_notMem hbE,Finset.card_erase_of_mem ha,h.card]
    have hpos : 0 < k := by rw [← h.card]; exact Finset.card_pos.mpr ⟨a,ha⟩
    omega
  have hm := h.maximum _ hsub hc
  have he := value_erase v i a Q ha
  have hi := value_insert v i b (Q.erase a) hbE
  linarith

structure FourRank (v : Valuation) (i : Agent) (R Q : Finset Good) (f : Good) : Prop where
  top : TopSet v i R 4 Q
  fifth : f ∈ R \ Q
  upper : ∀ g ∈ R \ Q, v i g ≤ v i f

theorem exists_four_rank {v : Valuation} (hn : Nonnegative v) (i : Agent)
    (R : Finset Good) (hR : R.card = 6) :
    ∃ Q : Finset Good, ∃ f : Good, FourRank v i R Q f := by
  classical
  obtain ⟨Q,hQ⟩ := exists_top_set hn i R 4 (by rw [hR]; decide)
  have hrem : (R \ Q).card = 2 := by
    rw [Finset.card_sdiff_of_subset hQ.subset,hR,hQ.card]
  obtain ⟨f,hf,hmax⟩ := Finset.exists_max_image (R \ Q) (v i)
    (Finset.card_pos.mp (by rw [hrem]; decide))
  exact ⟨Q,f,hQ,hf,hmax⟩

theorem FourRank.lower {v : Valuation} {i : Agent} {R Q : Finset Good} {f : Good}
    (h : FourRank v i R Q f) : ∀ g ∈ insert f Q, v i f ≤ v i g := by
  intro g hg
  rcases Finset.mem_insert.mp hg with rfl | hg
  · exact le_rfl
  · exact h.top.exchange hg (Finset.mem_sdiff.mp h.fifth).1
      (Finset.mem_sdiff.mp h.fifth).2

/-- Every actual pair on six labels contains an atom at least as dear
as the fifth-ranked physical label. The proof counts labels, not positive prices. -/
theorem FourRank.fifth_pair {v : Valuation} {i : Agent} {R Q : Finset Good} {f : Good}
    (h : FourRank v i R Q f) (hR : R.card = 6)
    (T : Finset Good) (hT : T ⊆ R) (hTc : T.card = 2) :
    ∃ g ∈ T, v i f ≤ v i g := by
  classical
  by_contra! hbad
  have hsub : T ⊆ (R \ Q).erase f := by
    intro g hg
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_sdiff.mpr ⟨hT hg,?_⟩⟩
    · intro he
      exact (lt_irrefl (v i f)) (he ▸ hbad g hg)
    · intro hgQ
      exact (not_lt_of_ge (h.lower g (Finset.mem_insert_of_mem hgQ))) (hbad g hg)
  have hc := Finset.card_le_card hsub
  rw [hTc,Finset.card_erase_of_mem h.fifth,
    Finset.card_sdiff_of_subset h.top.subset,hR,h.top.card] at hc
  omega

structure StrictMark (v : Valuation) (x y m : Good) : Prop where
  pure : m ∈ pureGoods x y
  dominant : ∀ t ∈ (pureGoods x y).erase m,
    value v 2 (((pureGoods x y).erase m).erase t) < v 2 m

theorem StrictMark.card {v : Valuation} {x y m : Good}
    (h : Context v x y) (hm : StrictMark v x y m) :
    ((pureGoods x y).erase m).card = 6 := by
  rw [Finset.card_erase_of_mem hm.pure,pureGoods_card h.distinct]

theorem StrictMark.subset {v : Valuation} {x y m : Good}
    (h : Context v x y) (hm : StrictMark v x y m)
    (T : Finset Good) (hT : T ⊆ (pureGoods x y).erase m) (hc : T.card ≤ 5) :
    value v 2 T < v 2 m :=
  dominant_singleton_subset h.nonnegative 2 (pureGoods x y)
    (pureGoods_card h.distinct) m hm.pure hm.dominant T hT hc

theorem StrictMark.scalar {v : Valuation} {x y m : Good}
    (h : Context v x y) (hm : StrictMark v x y m) :
    ScalarCut v 2 (pureGoods x y) {m} ((pureGoods x y).erase m) := by
  have hs := sdiff_stock (Finset.singleton_subset_iff.mpr hm.pure)
  have hs' : ScalarStock (pureGoods x y) {m} ((pureGoods x y).erase m) := by
    simpa only [Finset.sdiff_singleton_eq_erase] using hs
  refine ⟨hs'.disjoint,hs'.union_eq,?_,?_⟩
  · intro g hg
    have he : g = m := Finset.mem_singleton.mp hg
    subst g
    simpa using value_nonnegative v h.nonnegative 2 ((pureGoods x y).erase m)
  · intro g hg
    simpa [value] using (hm.dominant g hg).le

theorem StrictMark.caps {v : Valuation} {x y m : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v) (hm : StrictMark v x y m)
    (i : Agent) (hi : i = 0 ∨ i = 1 ∨ i = 3) :
    CapAt v i ((pureGoods x y).erase m) 3 (v i (twoClanAnchors x y i)) :=
  restricted_scalar_caps h hno (hm.scalar h) (by rw [hm.card h]; decide) i hi

private theorem marked_complement_stock {x y m : Good}
    (hm : m ∈ pureGoods x y) {Q : Finset Good}
    (hQ : Q ⊆ (pureGoods x y).erase m) :
    ScalarStock (pureGoods x y) Q (insert m (((pureGoods x y).erase m) \ Q)) := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro g hg hg'
    rcases Finset.mem_insert.mp hg' with he | he
    · exact (Finset.mem_erase.mp (hQ hg)).1 he
    · exact (Finset.mem_sdiff.mp he).2 hg
  · ext g
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_sdiff,Finset.mem_erase]
    constructor
    · intro hg
      rcases hg with hg | rfl | hg
      · exact Finset.mem_of_mem_erase (hQ hg)
      · exact hm
      · exact hg.1.2
    · intro hg
      by_cases hgm : g = m
      · exact Or.inr (Or.inl hgm)
      by_cases hgQ : g ∈ Q
      · exact Or.inl hgQ
      · exact Or.inr (Or.inr ⟨⟨hgm,hg⟩,hgQ⟩)

private theorem strict_mark_trial {v : Valuation} {x y m : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v) (hm : StrictMark v x y m)
    {Q : Finset Good} (hQ : Q ⊆ (pureGoods x y).erase m) (hQc : Q.card = 4)
    (haccept : HeadBound v 1 (insert m (((pureGoods x y).erase m) \ Q)) (value v 1 Q)) :
    HasCompleteEFX v := by
  let R := (pureGoods x y).erase m
  let K := R \ Q
  have hKc : K.card = 2 := by
    rw [Finset.card_sdiff_of_subset hQ,hm.card h,hQc]
  have hmR : m ∉ R := fun hmem => (Finset.mem_erase.mp hmem).1 rfl
  have hmK : m ∉ K := fun hg => hmR (Finset.mem_sdiff.mp hg).1
  have hVc : (insert m K).card = 3 := by rw [Finset.card_insert_of_notMem hmK,hKc]
  have hs := marked_complement_stock hm.pure hQ
  have hfloor : v 2 m ≤ value v 2 (insert m K) := atom_le h.nonnegative 2 (by simp)
  exact complete_pure_cut h.nonnegative h.distinct hs
    ((hm.caps h hno 0 (Or.inl rfl)).head hQ (by omega))
    (h.pairCap.head 0 _ hs.right_subset (by change (insert m K).card ≤ 3; omega)) haccept
    (fun g hg => (hm.subset h (Q.erase g)
      ((Finset.erase_subset _ _).trans hQ) (by rw [Finset.card_erase_of_mem hg,hQc]; decide)).le.trans hfloor)
    ((hm.caps h hno 3 (Or.inr (Or.inr rfl))).head hQ (by omega))
    (h.pairCap.head 3 _ hs.right_subset (by change (insert m K).card ≤ 3; omega))

private theorem strict_mark_trial_at {v : Valuation} {x y m : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v) (hm : StrictMark v x y m)
    {Q : Finset Good} (hQ : Q ⊆ (pureGoods x y).erase m) (hQc : Q.card = 4)
    (i : Agent) (hi : i = 0 ∨ i = 1)
    (haccept : HeadBound v i (insert m (((pureGoods x y).erase m) \ Q)) (value v i Q)) :
    HasCompleteEFX v := by
  rcases hi with rfl | rfl
  · let e : Equiv.Perm Agent := Equiv.swap 0 1
    have he : ∀ k, twoClanAnchors x y (e k) = twoClanAnchors x y k := by
      intro k; fin_cases k <;> simp [e,twoClanAnchors]
    have hnew := h.revalue e h.distinct rfl he
    have hno' : ¬ HasCompleteEFX (fun k g => v (e k) g) :=
      fun hh => hno (unpermute_rows_complete_efx e hh)
    have hm' : StrictMark (fun k g => v (e k) g) x y m := by
      refine ⟨hm.pure,?_⟩
      simpa [value,e] using hm.dominant
    apply unpermute_rows_complete_efx e
    apply strict_mark_trial hnew hno' hm' hQ hQc
    simpa [HeadBound,value,e] using haccept
  · exact strict_mark_trial h hno hm hQ hQc haccept

/-- Both failed four-good trials yield the strict fifth-price margin
used by every subsequent singleton endgame recut. -/
theorem strict_mark_margin {v : Valuation} {x y m : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v) (hm : StrictMark v x y m)
    (i : Agent) (hi : i = 0 ∨ i = 1) {Q : Finset Good} {f : Good}
    (hrank : FourRank v i ((pureGoods x y).erase m) Q f) :
    value v i Q < v i m + v i f := by
  classical
  let R := (pureGoods x y).erase m
  let K := R \ Q
  have hKc : K.card = 2 := by
    rw [Finset.card_sdiff_of_subset hrank.top.subset,hm.card h,hrank.top.card]
  have hmK : m ∉ K := by
    intro hg
    exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hg).1).1 rfl
  have hbad : ¬ HeadBound v i (insert m K) (value v i Q) :=
    fun ha => hno (strict_mark_trial_at h hno hm hrank.top.subset hrank.top.card i hi ha)
  obtain ⟨g,hg,hdebt⟩ := (not_headBound_iff v i _ _).mp hbad
  rcases Finset.mem_insert.mp hg with hgm | hgK
  · subst g
    have hprice : value v i K ≤ value v i Q :=
      hrank.top.maximum K Finset.sdiff_subset (by rw [hKc]; decide)
    have he : (insert m K).erase m = K := by simp [hmK]
    rw [he] at hdebt
    exact False.elim ((not_lt_of_ge hprice) hdebt)
  · have hgm : g ≠ m := by intro he; exact hmK (he ▸ hgK)
    have hcard : (K.erase g).card = 1 := by rw [Finset.card_erase_of_mem hgK,hKc]
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hcard
    have haK : a ∈ K := Finset.mem_of_mem_erase (by rw [ha]; simp)
    have hmax := hrank.upper a haK
    have hset : (insert m K).erase g = insert m (K.erase g) := by
      ext b
      simp only [Finset.mem_erase,Finset.mem_insert]
      aesop
    have hnot : m ∉ K.erase g := fun hh => hmK (Finset.mem_of_mem_erase hh)
    rw [hset,value_insert v i m (K.erase g) hnot,ha] at hdebt
    simp only [value,Finset.sum_singleton] at hdebt
    change value v i Q < v i m + v i a at hdebt
    linarith

private theorem split_pair_max (v : Valuation) (i : Agent)
    (K : Finset Good) (hK : K.card = 2) :
    ∃ t u : Good, t ≠ u ∧ K = {t,u} ∧ v i u ≤ v i t := by
  classical
  obtain ⟨t,ht,hmax⟩ := Finset.exists_max_image K (v i)
    (Finset.card_pos.mp (by rw [hK]; decide))
  have hc : (K.erase t).card = 1 := by rw [Finset.card_erase_of_mem ht,hK]
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp hc
  have hum : u ∈ K.erase t := by rw [hu]; simp
  refine ⟨t,u,(Finset.mem_erase.mp hum).1.symm,?_,hmax u (Finset.mem_of_mem_erase hum)⟩
  have hh := Finset.insert_erase ht
  rw [hu] at hh
  exact hh.symm

/-- A four-set paid by the y-mate closes the strict-mark branch. The
only exposed foreign native price is repaired by the second literal layout. -/
theorem strict_mark_paid_four_D {v : Valuation} {x y m : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v) (hm : StrictMark v x y m)
    {Q : Finset Good} (hQ : Q ⊆ (pureGoods x y).erase m) (hQc : Q.card = 4)
    (hpaid : v 3 y < value v 3 Q) : HasCompleteEFX v := by
  classical
  let R := (pureGoods x y).erase m
  let K := R \ Q
  have hKc : K.card = 2 := by
    rw [Finset.card_sdiff_of_subset hQ,hm.card h,hQc]
  obtain ⟨t,u,htu,hK,htuprice⟩ := split_pair_max v 1 K hKc
  have htK : t ∈ K := by rw [hK]; simp
  have huK : u ∈ K := by rw [hK]; simp
  have htR := (Finset.mem_sdiff.mp htK).1
  have huR := (Finset.mem_sdiff.mp huK).1
  have htQ := (Finset.mem_sdiff.mp htK).2
  have huQ := (Finset.mem_sdiff.mp huK).2
  have htm := (Finset.mem_erase.mp htR).1
  have hum := (Finset.mem_erase.mp huR).1
  have hmQ : m ∉ Q := fun hg => (Finset.mem_erase.mp (hQ hg)).1 rfl
  have hQL : Q ⊆ pureGoods x y := hQ.trans (Finset.erase_subset _ _)
  have hxQ := (pure_not_native hQL).1
  have hyQ := (pure_not_native hQL).2
  have hmx := (mem_pureGoods.mp hm.pure).1
  have hmy := (mem_pureGoods.mp hm.pure).2
  have htx := (mem_pureGoods.mp (Finset.mem_of_mem_erase htR)).1
  have hty := (mem_pureGoods.mp (Finset.mem_of_mem_erase htR)).2
  have hux := (mem_pureGoods.mp (Finset.mem_of_mem_erase huR)).1
  have huy := (mem_pureGoods.mp (Finset.mem_of_mem_erase huR)).2
  obtain ⟨B,f,hrank⟩ := exists_four_rank h.nonnegative 1 R (hm.card h)
  have hmargin := strict_mark_margin h hno hm 1 (Or.inr rfl) hrank
  obtain ⟨a,ha,hfa⟩ := hrank.fifth_pair (hm.card h) K Finset.sdiff_subset hKc
  have hat : v 1 a ≤ v 1 t := by
    rw [hK] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact le_rfl
    · exact htuprice
  have hfund : value v 1 B < v 1 m + v 1 t := by linarith
  have hQprice : value v 1 Q ≤ value v 1 B := hrank.top.maximum Q hQ (by omega)
  have huprice : v 1 u ≤ value v 1 B := by
    have hh := hrank.top.maximum {u} (Finset.singleton_subset_iff.mpr huR) (by simp)
    simpa [value] using hh
  have cap0 := hm.caps h hno 0 (Or.inl rfl)
  have hCQ : HeadBound v 2 Q (v 2 m) := by
    intro g hg
    exact (hm.subset h (Q.erase g) ((Finset.erase_subset _ _).trans hQ)
      (by rw [Finset.card_erase_of_mem hg,hQc]; decide)).le
  by_cases hyB : v 1 y ≤ v 1 m + v 1 t
  · let X : Agent → Finset Good := ![{x},{m,t},{y,u},Q]
    have hc : Complete X := by
      apply complete_of_disjoint_card
      · intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp_all [X,Finset.disjoint_insert_left,Finset.disjoint_insert_right,hmx.symm,htx.symm,h.distinct,h.distinct.symm,hux.symm,hmy.symm,hty.symm,htu.symm,hum.symm]
      · rw [Fin.sum_univ_four]
        simp [X,Finset.card_insert_of_notMem,htm.symm,huy.symm,hQc]
    have hf : ∀ i, i ≠ 1 → v i (twoClanAnchors x y i) ≤ value v i (X i) := by
      intro i hi
      fin_cases i
      · simp [X,twoClanAnchors,value]
      · exact False.elim (hi rfl)
      · exact atom_le h.nonnegative 2 (by simp [X])
      · exact hpaid.le
    refine ⟨X,hc,?_⟩
    intro i j g hg
    fin_cases j
    · have he : g = x := Finset.mem_singleton.mp hg
      subst g
      simpa [X,value] using value_nonnegative v h.nonnegative i (X i)
    · by_cases hi : i = 1
      · subst i
        exact value_erase_le v h.nonnegative 1 (X 1) g hg
      · exact (small_bundle_head_le_favorite v h.nonnegative i _ (h.favorite i)
          (X 1) (by simp [X,Finset.card_insert_of_notMem,htm.symm]) g hg).trans (hf i hi)
    · by_cases hi : i = 1
      · subst i
        have huB : v 1 u ≤ v 1 m + v 1 t := huprice.trans hfund.le
        have hh := pair_head 1 huy.symm hyB huB g hg
        simpa [X,value,htm.symm] using hh
      · exact (small_bundle_head_le_favorite v h.nonnegative i _ (h.favorite i)
          (X 2) (by simp [X,Finset.card_insert_of_notMem,huy.symm]) g hg).trans (hf i hi)
    · fin_cases i
      · simpa [X,value,twoClanAnchors] using cap0.head hQ (by omega) g hg
      · have hh := (value_erase_le v h.nonnegative 1 Q g hg).trans (hQprice.trans hfund.le)
        simpa [X,value,htm.symm] using hh
      · exact (hCQ g hg).trans ((h.favorite 2 m).trans (hf 2 (by decide)))
      · exact value_erase_le v h.nonnegative 3 Q g hg
  · have hyhigh : v 1 m + v 1 t < v 1 y := lt_of_not_ge hyB
    let V := insert m K
    have hs : ScalarStock (pureGoods x y) Q V := marked_complement_stock hm.pure hQ
    have hmK : m ∉ K := fun hg => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hg).1).1 rfl
    have hVc : V.card = 3 := by rw [Finset.card_insert_of_notMem hmK,hKc]
    let X : Agent → Finset Good := ![{x},{y},V,Q]
    have hc0 := complete_row_permutation (pure_partition_complete h.distinct hs) (Equiv.swap 1 3)
    have hc : Complete X := by
      convert hc0 using 1
      funext i; fin_cases i <;> simp [X]
    have hBV : HeadBound v 1 V (v 1 y) := by
      intro g hg
      have hVeq : V = {m,t,u} := by simp [V,hK]
      rw [hVeq] at hg ⊢
      simp only [Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with hgm | hgt | hgu
      · subst g
        have hKprice := hrank.top.maximum K Finset.sdiff_subset (by rw [hKc]; decide)
        have hh := hKprice.trans (hfund.le.trans hyhigh.le)
        rw [Finset.erase_insert (by simp [Ne.symm htm, Ne.symm hum])]
        rwa [hK] at hh
      · subst g
        rw [Finset.erase_insert_of_ne (Ne.symm htm), Finset.erase_insert (by simp [htu])]
        rw [value_insert v 1 m {u} (by simp [Ne.symm hum])]
        simp only [value, Finset.sum_singleton]
        linarith
      · subst g
        rw [Finset.erase_insert_of_ne (Ne.symm hum),
          Finset.erase_insert_of_ne htu, Finset.erase_singleton]
        change value v 1 ({m,t} : Finset Good) ≤ v 1 y
        rw [value_insert v 1 m {t} (by simp [Ne.symm htm])]
        simpa [value] using hyhigh.le
    apply complete_of_two_pure_heads h.nonnegative x y V Q X hc
    · intro i; fin_cases i <;> simp [X]
    · intro i g hg
      fin_cases i
      · simpa [X,value,twoClanAnchors] using h.pairCap.head 0 V hs.right_subset (by omega) g hg
      · simpa [X,value] using hBV g hg
      · exact value_erase_le v h.nonnegative 2 V g hg
      · exact (h.pairCap.head 3 V hs.right_subset (by omega) g hg).trans hpaid.le
    · intro i g hg
      fin_cases i
      · simpa [X,value,twoClanAnchors] using cap0.head hQ (by omega) g hg
      · have hh := (value_erase_le v h.nonnegative 1 Q g hg).trans
          (hQprice.trans (hfund.le.trans hyhigh.le))
        simpa [X,value] using hh
      · exact (hCQ g hg).trans (atom_le h.nonnegative 2 (by simp [X,V]))
      · exact value_erase_le v h.nonnegative 3 Q g hg

/-- A paid four at one x-row leaves a top-five atom for the other x-row.
C keeps the dearer physical singleton among x and its strict pure mark. -/
theorem strict_mark_paid_four_X {v : Valuation} {x y m : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v) (hm : StrictMark v x y m)
    (capD : CapAt v 3 ((pureGoods x y).erase m) 4 (v 3 y))
    {Q : Finset Good} (hQ : Q ⊆ (pureGoods x y).erase m) (hQc : Q.card = 4)
    (hpaid : v 1 x < value v 1 Q) : HasCompleteEFX v := by
  classical
  let R := (pureGoods x y).erase m
  obtain ⟨A,f,hrank⟩ := exists_four_rank h.nonnegative 0 R (hm.card h)
  have hmargin := strict_mark_margin h hno hm 0 (Or.inl rfl) hrank
  have hfA := (Finset.mem_sdiff.mp hrank.fifth).2
  have hfR := (Finset.mem_sdiff.mp hrank.fifth).1
  have hFcard : (insert f A).card = 5 := by
    rw [Finset.card_insert_of_notMem hfA,hrank.top.card]
  have hFsub : insert f A ⊆ R := Finset.insert_subset_iff.mpr ⟨hfR,hrank.top.subset⟩
  have hex : ∃ t ∈ insert f A, t ∉ Q := by
    by_contra! hh
    have hs : insert f A ⊆ Q := fun g hg => hh g hg
    have hc := Finset.card_le_card hs
    rw [hFcard,hQc] at hc
    omega
  obtain ⟨t,htF,htQ⟩ := hex
  have htR := hFsub htF
  have htm := (Finset.mem_erase.mp htR).1
  have htL := Finset.mem_of_mem_erase htR
  have htx := (mem_pureGoods.mp htL).1
  have hty := (mem_pureGoods.mp htL).2
  have hmx := (mem_pureGoods.mp hm.pure).1
  have hmy := (mem_pureGoods.mp hm.pure).2
  have hmarginT : value v 0 A < v 0 m + v 0 t := by
    have hh := hrank.lower t htF
    linarith
  let W := R.erase t
  have hWc : W.card = 5 := by rw [Finset.card_erase_of_mem htR,hm.card h]
  have hQW : Q ⊆ W := by
    intro g hg
    refine Finset.mem_erase.mpr ⟨?_,hQ hg⟩
    intro he
    exact htQ (he ▸ hg)
  have hBfloor : v 1 x ≤ value v 1 W :=
    hpaid.le.trans (value_subset_monotone h.nonnegative 1 hQW)
  obtain ⟨c,d,hform,hcm,hcdprice⟩ : ∃ c d : Good,
      ((c = x ∧ d = m) ∨ (c = m ∧ d = x)) ∧
      v 2 m ≤ v 2 c ∧ v 2 d ≤ v 2 c := by
    rcases le_total (v 2 x) (v 2 m) with hh | hh
    · exact ⟨m,x,Or.inr ⟨rfl,rfl⟩,le_rfl,hh⟩
    · exact ⟨x,m,Or.inl ⟨rfl,rfl⟩,hh,hh⟩
  have hcd : c ≠ d := by
    rcases hform with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hmx.symm
    · exact hmx
  have hcy : c ≠ y := by
    rcases hform with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact h.distinct
    · exact hmy
  have hdy : d ≠ y := by
    rcases hform with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact hmy
    · exact h.distinct
  have hct : c ≠ t := by
    rcases hform with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact htx.symm
    · exact htm.symm
  have hdt : d ≠ t := by
    rcases hform with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact htm.symm
    · exact htx.symm
  have hAd : v 0 m ≤ v 0 d := by
    rcases hform with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact le_rfl
    · exact h.favorite 0 m
  have hxW : x ∉ W := by
    intro hg
    exact (mem_pureGoods.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg))).1 rfl
  have hyW : y ∉ W := by
    intro hg
    exact (mem_pureGoods.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg))).2 rfl
  have hmW : m ∉ W := fun hg => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hg)).1 rfl
  have htW : t ∉ W := fun hmem => (Finset.mem_erase.mp hmem).1 rfl
  have hcW : c ∉ W := by rcases hform with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> assumption
  have hdW : d ∉ W := by rcases hform with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> assumption
  let X : Agent → Finset Good := ![{d,t},W,{c},{y}]
  have hc : Complete X := by
    apply complete_of_disjoint_card
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [X,Finset.disjoint_insert_left,Finset.disjoint_insert_right,hdy.symm,hty.symm,hcy.symm]
    · rw [Fin.sum_univ_four]
      simp [X,Finset.card_insert_of_notMem,hdt,hWc]
  have hCt : v 2 t ≤ v 2 c := by
    have hh := hm.subset h {t} (Finset.singleton_subset_iff.mpr htR) (by simp)
    have hh' : v 2 t ≤ v 2 m := by simpa [value] using hh.le
    exact hh'.trans hcm
  apply complete_of_two_pure_heads h.nonnegative c y {d,t} W X hc
  · intro i; fin_cases i <;> simp [X]
  · intro i g hg
    fin_cases i
    · exact value_erase_le v h.nonnegative 0 {d,t} g hg
    · exact pair_head 1 hdt ((h.favorite 1 d).trans hBfloor)
        ((h.favorite 1 t).trans hBfloor) g hg
    · simpa [X,value] using pair_head 2 hdt hcdprice hCt g hg
    · simpa [X,value,twoClanAnchors] using pair_head 3 hdt (h.favorite 3 d) (h.favorite 3 t) g hg
  · intro i g hg
    fin_cases i
    · have hsmall : (W.erase g).card ≤ 4 := by rw [Finset.card_erase_of_mem hg,hWc]
      have hh := hrank.top.maximum (W.erase g)
        ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) hsmall
      have hb : value v 0 (W.erase g) ≤ v 0 d + v 0 t := by linarith
      simpa [X,value,hdt] using hb
    · exact value_erase_le v h.nonnegative 1 W g hg
    · have hh := (hm.subset h (W.erase g)
        ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
        (by rw [Finset.card_erase_of_mem hg,hWc]; decide)).le.trans hcm
      simpa [X,value] using hh
    · simpa [X,value] using capD.head (Finset.erase_subset _ _) (by rw [hWc]) g hg

private theorem strict_mark_paid_four_X_at {v : Valuation} {x y m : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v) (hm : StrictMark v x y m)
    (capD : CapAt v 3 ((pureGoods x y).erase m) 4 (v 3 y))
    {Q : Finset Good} (hQ : Q ⊆ (pureGoods x y).erase m) (hQc : Q.card = 4)
    (i : Agent) (hi : i = 0 ∨ i = 1) (hpaid : v i x < value v i Q) :
    HasCompleteEFX v := by
  rcases hi with rfl | rfl
  · let e : Equiv.Perm Agent := Equiv.swap 0 1
    have he : ∀ k, twoClanAnchors x y (e k) = twoClanAnchors x y k := by
      intro k; fin_cases k <;> simp [e,twoClanAnchors]
    have hnew := h.revalue e h.distinct rfl he
    have hno' : ¬ HasCompleteEFX (fun k g => v (e k) g) :=
      fun hh => hno (unpermute_rows_complete_efx e hh)
    have hm' : StrictMark (fun k g => v (e k) g) x y m := by
      refine ⟨hm.pure,?_⟩
      simpa [value,e] using hm.dominant
    apply unpermute_rows_complete_efx e
    exact strict_mark_paid_four_X hnew hno' hm'
      (by simpa [CapAt,value,e] using capD) hQ hQc
      (by simpa [value,e] using hpaid)
  · exact strict_mark_paid_four_X h hno hm capD hQ hQc hpaid

/-- After the four-good spends, all three noncutters cap every actual
four-subset of the six-label remainder. -/
theorem strict_mark_caps_four {v : Valuation} {x y m : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v) (hm : StrictMark v x y m)
    (i : Agent) (hi : i = 0 ∨ i = 1 ∨ i = 3) :
    CapAt v i ((pureGoods x y).erase m) 4 (v i (twoClanAnchors x y i)) := by
  have capD : CapAt v 3 ((pureGoods x y).erase m) 4 (v 3 y) := by
    intro Q hQ hc
    by_cases hc3 : Q.card ≤ 3
    · exact hm.caps h hno 3 (Or.inr (Or.inr rfl)) Q hQ hc3
    · by_contra! hpaid
      exact hno (strict_mark_paid_four_D h hno hm hQ (by omega) hpaid)
  intro Q hQ hc
  by_cases hc3 : Q.card ≤ 3
  · exact hm.caps h hno i hi Q hQ hc3
  rcases hi with rfl | rfl | rfl
  · by_contra! hpaid
    exact hno (strict_mark_paid_four_X_at h hno hm capD hQ (by omega) 0 (Or.inl rfl) hpaid)
  · by_contra! hpaid
    exact hno (strict_mark_paid_four_X_at h hno hm capD hQ (by omega) 1 (Or.inr rfl) hpaid)
  · exact capD Q hQ hc

theorem strict_mark_caps_four_all {v : Valuation} {x y m : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v) (hm : StrictMark v x y m) :
    PureCap v (twoClanAnchors x y) ((pureGoods x y).erase m) 4 := by
  intro i T hT hc
  fin_cases i
  · exact strict_mark_caps_four h hno hm 0 (Or.inl rfl) T hT hc
  · exact strict_mark_caps_four h hno hm 1 (Or.inr (Or.inl rfl)) T hT hc
  · exact (hm.subset h T hT (by omega)).le.trans (h.favorite 2 m)
  · exact strict_mark_caps_four h hno hm 3 (Or.inr (Or.inr rfl)) T hT hc

private theorem five_remainder {v : Valuation} {x y m : Good}
    (h : Context v x y) (hm : StrictMark v x y m)
    {Q : Finset Good} (hQ : Q ⊆ (pureGoods x y).erase m) (hQc : Q.card = 5) :
    ∃ t : Good, t ∈ (pureGoods x y).erase m ∧ t ∉ Q ∧
      ScalarStock (pureGoods x y) Q {m,t} := by
  have hrem : (((pureGoods x y).erase m) \ Q).card = 1 := by
    rw [Finset.card_sdiff_of_subset hQ,hm.card h,hQc]
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp hrem
  have htm : t ∈ ((pureGoods x y).erase m) \ Q := by rw [ht]; simp
  refine ⟨t,(Finset.mem_sdiff.mp htm).1,(Finset.mem_sdiff.mp htm).2,?_⟩
  simpa only [ht] using marked_complement_stock hm.pure hQ

/-- A five-set paid by an x-row and the strict mark plus its physical
omission form the complete five/pair endgame. -/
theorem strict_mark_paid_five_X {v : Valuation} {x y m : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v) (hm : StrictMark v x y m)
    {Q : Finset Good} (hQ : Q ⊆ (pureGoods x y).erase m) (hQc : Q.card = 5)
    (i : Agent) (hi : i = 0 ∨ i = 1) (hpaid : v i x < value v i Q) :
    HasCompleteEFX v := by
  obtain ⟨t,htR,htQ,hs⟩ := five_remainder h hm hQ hQc
  have htm : t ≠ m := (Finset.mem_erase.mp htR).1
  have hpair : ({m,t} : Finset Good).card = 2 := by simp [htm.symm]
  have hx : x ∉ ({m,t} : Finset Good) ∪ Q :=
    (pure_not_native (Finset.union_subset hs.right_subset hs.left_subset)).1
  have hy : y ∉ ({m,t} : Finset Good) ∪ Q :=
    (pure_not_native (Finset.union_subset hs.right_subset hs.left_subset)).2
  have cap := strict_mark_caps_four_all h hno hm
  have hQhead : ∀ j, HeadBound v j Q (v j (twoClanAnchors x y j)) :=
    fun j => cap.head j Q hQ (by omega)
  have hPhead : ∀ j, HeadBound v j {m,t} (v j (twoClanAnchors x y j)) :=
    fun j => h.head j {m,t} (Or.inr (by omega))
  have hC : HeadBound v 2 Q (value v 2 {m,t}) := by
    intro g hg
    exact (hm.subset h (Q.erase g) ((Finset.erase_subset _ _).trans hQ)
      (by rw [Finset.card_erase_of_mem hg,hQc]; decide)).le.trans
      (atom_le h.nonnegative 2 (by simp))
  rcases hi with rfl | rfl
  · exact complete_two_bare_banks h.nonnegative h.favorite
      (a := 2) (b := 0) (c := 1) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      {m,t} Q (by rw [hpair,hQc]) hs.disjoint.symm hpaid.le hx hy h.distinct hPhead hQhead hC
  · exact complete_two_bare_banks h.nonnegative h.favorite
      (a := 2) (b := 1) (c := 0) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      {m,t} Q (by rw [hpair,hQc]) hs.disjoint.symm hpaid.le hx hy h.distinct hPhead hQhead hC

/-- If D pays a five-set, either B accepts its head from mark plus
omission, or B takes the five-set and C keeps mark plus omission. -/
theorem strict_mark_paid_five_D {v : Valuation} {x y m : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v) (hm : StrictMark v x y m)
    {Q : Finset Good} (hQ : Q ⊆ (pureGoods x y).erase m) (hQc : Q.card = 5)
    (hpaid : v 3 y < value v 3 Q) : HasCompleteEFX v := by
  classical
  obtain ⟨t,htR,htQ,hs⟩ := five_remainder h hm hQ hQc
  have htm : t ≠ m := (Finset.mem_erase.mp htR).1
  have hpair : ({m,t} : Finset Good).card = 2 := by simp [htm.symm]
  have hx : x ∉ ({m,t} : Finset Good) ∪ Q :=
    (pure_not_native (Finset.union_subset hs.right_subset hs.left_subset)).1
  have hy : y ∉ ({m,t} : Finset Good) ∪ Q :=
    (pure_not_native (Finset.union_subset hs.right_subset hs.left_subset)).2
  have cap := strict_mark_caps_four_all h hno hm
  have hQhead : ∀ j, HeadBound v j Q (v j (twoClanAnchors x y j)) :=
    fun j => cap.head j Q hQ (by omega)
  have hPhead : ∀ j, HeadBound v j {m,t} (v j (twoClanAnchors x y j)) :=
    fun j => h.head j {m,t} (Or.inr (by omega))
  by_cases hB : HeadBound v 1 Q (value v 1 {m,t})
  · exact complete_two_bare_banks h.nonnegative h.favorite
      (a := 1) (b := 3) (c := 0) (d := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      {m,t} Q (by rw [hpair,hQc]) hs.disjoint.symm hpaid.le hx hy h.distinct hPhead hQhead hB
  · obtain ⟨g,hg,hdebt⟩ := (not_headBound_iff v 1 Q (value v 1 {m,t})).mp hB
    have hwhole : value v 1 {m,t} < value v 1 Q :=
      hdebt.trans_le (value_erase_le v h.nonnegative 1 Q g hg)
    have hBpair : HeadBound v 1 {m,t} (value v 1 Q) :=
      fun a ha => (value_erase_le v h.nonnegative 1 {m,t} a ha).trans hwhole.le
    have hC : HeadBound v 2 Q (value v 2 {m,t}) := by
      intro a ha
      exact (hm.subset h (Q.erase a) ((Finset.erase_subset _ _).trans hQ)
        (by rw [Finset.card_erase_of_mem ha,hQc]; decide)).le.trans
        (atom_le h.nonnegative 2 (by simp))
    exact complete_pure_cut h.nonnegative h.distinct hs
      (hQhead 0) (hPhead 0) hBpair hC (hQhead 3) (hPhead 3)

/-- All strict-singleton endgames: four-good spends, five-good spends,
and the final six-good remainder. This is a complete literal allocation. -/
theorem strict_mark_complete {v : Valuation} {x y m : Good}
    (h : Context v x y) (hm : StrictMark v x y m) : HasCompleteEFX v := by
  classical
  by_contra hno
  have cap4 := strict_mark_caps_four_all h hno hm
  have cap5 (i : Agent) (hi : i = 0 ∨ i = 1 ∨ i = 3) :
      CapAt v i ((pureGoods x y).erase m) 5 (v i (twoClanAnchors x y i)) := by
    intro Q hQ hc
    by_cases hc4 : Q.card ≤ 4
    · exact cap4 i Q hQ hc4
    · by_contra! hpaid
      rcases hi with rfl | rfl | rfl
      · exact hno (strict_mark_paid_five_X h hno hm hQ (by omega) 0 (Or.inl rfl) hpaid)
      · exact hno (strict_mark_paid_five_X h hno hm hQ (by omega) 1 (Or.inr rfl) hpaid)
      · exact hno (strict_mark_paid_five_D h hno hm hQ (by omega) hpaid)
  let R := (pureGoods x y).erase m
  have hc := hm.scalar h
  have hs : ScalarStock (pureGoods x y) R {m} :=
    ⟨hc.1.symm,(Finset.union_comm _ _).trans hc.2.1⟩
  have single (i : Agent) (b : ℝ) (hb : 0 ≤ b) : HeadBound v i {m} b := by
    intro g hg
    have he : g = m := Finset.mem_singleton.mp hg
    subst g
    simpa using hb
  apply hno
  exact complete_pure_cut h.nonnegative h.distinct hs
    ((cap5 0 (Or.inl rfl)).head (fun _ hg => hg) (by rw [hm.card h]))
    (single 0 (v 0 x) (h.nonnegative 0 x))
    (single 1 (value v 1 R) (value_nonnegative v h.nonnegative 1 R))
    (fun g hg => by simpa [value] using (hm.dominant g hg).le)
    ((cap5 3 (Or.inr (Or.inr rfl))).head (fun _ hg => hg) (by rw [hm.card h]))
    (single 3 (v 3 y) (h.nonnegative 3 y))

/-- The entire all-pure-pair-cap route, with every physical scalar recut
and strict-mark endgame. There is no temporary route theorem parameter. -/
theorem complete {v : Valuation} {x y : Good} (h : Context v x y) :
    HasCompleteEFX v := by
  rcases scalar_seven_or_strict_singleton v h.nonnegative 2 (pureGoods x y)
    (pureGoods_card h.distinct) with hscalar | hmark
  · obtain ⟨P,W,hcut,hwidth⟩ := hscalar
    rcases hwidth with ⟨hP,hW⟩ | ⟨hP,hW⟩
    · exact scalar_two_five_complete h hcut hP hW
    · exact scalar_three_four_complete h hcut hP hW
  · obtain ⟨m,hm,hd⟩ := hmark
    exact strict_mark_complete h ⟨hm,hd⟩

end PairCaps

/-- Full all-pure-pair-cap theorem for two native favorite clans. New
source is unchecked until replayed with the pinned Lean/Mathlib setup. -/
theorem complete_of_pure_pair_caps
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (hcap : PureCap v (twoClanAnchors x y) (pureGoods x y) 2) :
    HasCompleteEFX v :=
  PairCaps.complete ⟨hn,hxy,hp,hcap⟩

end Pro22TwoClans
