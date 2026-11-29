import Pro22TwoClans.SoleInternalMarkets
import Pro22TwoClans.PhysicalMove
import Pro22TwoClans.RowReindex

/-!
Original-price infrastructure for the pinned one-defective-row sector.
Only row 2 may exceed its actual native favorite on a pure pair.  The
promotion below changes one scalar entry, never a physical good or its order.
                                                            
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird

namespace OneDefect

structure Context (v : Valuation) (x y : Good) : Prop where
  nonnegative : Nonnegative v
  distinct : x ≠ y
  favorite : ∀ i, Favorite v i (twoClanAnchors x y i)
  pairCap : ∀ i, i ≠ 2 →
    PairCaps.CapAt v i (pureGoods x y) 2 (v i (twoClanAnchors x y i))

theorem Context.head {v : Valuation} {x y : Good}
    (h : Context v x y) (i : Agent) (hi : i ≠ 2)
    {T : Finset Good}
    (hshape : (T ⊆ pureGoods x y ∧ T.card ≤ 3) ∨ T.card ≤ 2) :
    HeadBound v i T (v i (twoClanAnchors x y i)) := by
  rcases hshape with ⟨hT,hc⟩ | hc
  · exact (h.pairCap i hi).head hT (by omega)
  · exact small_bundle_head_le_favorite v h.nonnegative i _ (h.favorite i) T hc

theorem atom_le {v : Valuation} (hn : Nonnegative v) (i : Agent)
    {S : Finset Good} {a : Good} (ha : a ∈ S) : v i a ≤ value v i S := by
  exact Finset.single_le_sum (fun g _ => hn i g) ha

theorem pure_not_x {x y : Good} {S : Finset Good} (hS : S ⊆ pureGoods x y) :
    x ∉ S := fun hx => (mem_pureGoods.mp (hS hx)).1 rfl

theorem pure_not_y {x y : Good} {S : Finset Good} (hS : S ⊆ pureGoods x y) :
    y ∉ S := fun hy => (mem_pureGoods.mp (hS hy)).2 rfl

theorem native_atom {v : Valuation} {x y : Good} (h : Context v x y)
    (i : Agent) (g : Good) : v i g ≤ v i (twoClanAnchors x y i) := h.favorite i g

theorem native_insert {v : Valuation} {x y : Good} (h : Context v x y)
    (i : Agent) (S : Finset Good) :
    v i (twoClanAnchors x y i) ≤ value v i (insert (twoClanAnchors x y i) S) :=
  atom_le h.nonnegative i (Finset.mem_insert_self _ _)

theorem singleton_buys {v : Valuation} (hn : Nonnegative v)
    (i : Agent) (R : Finset Good) (a : Good) : Buys v i R {a} := by
  intro g hg
  obtain rfl := Finset.mem_singleton.mp hg
  simpa [value] using value_nonnegative v hn i R

theorem pair_buys {v : Valuation} (i : Agent) {R : Finset Good}
    {a b : Good} (hab : a ≠ b)
    (ha : v i a ≤ value v i R) (hb : v i b ≤ value v i R) :
    Buys v i R {a,b} :=
  SoleInternal.pair_head_bound i hab ha hb

theorem all_literal
    {v : Valuation} (hn : Nonnegative v) (X : Agent → Finset Good)
    (hc : Complete X)
    (hbuy : ∀ i j, i ≠ j → Buys v i (X i) (X j)) : HasCompleteEFX v := by
  refine ⟨X,hc,?_⟩
  intro i j g hg
  by_cases hij : i = j
  · subst j
    exact value_erase_le v hn i (X i) g hg
  · exact hbuy i j hij g hg

theorem all_native_except
    {v : Valuation} {x y : Good} (h : Context v x y)
    (X : Agent → Finset Good) (hc : Complete X)
    (hshape : ∀ j, (X j ⊆ pureGoods x y ∧ (X j).card ≤ 3) ∨ (X j).card ≤ 2)
    (hfloor : ∀ i, i ≠ 2 → v i (twoClanAnchors x y i) ≤ value v i (X i))
    (hC : ∀ j, Buys v 2 (X 2) (X j)) : HasCompleteEFX v := by
  apply all_literal h.nonnegative X hc
  intro i j hij
  by_cases hi : i = 2
  · subst i
    exact hC j
  · exact fun g hg => (h.head i hi (hshape j) g hg).trans (hfloor i hi)

/-- The ordinary row permutation inside the X clan preserves the defect. -/
theorem Context.swapX {v : Valuation} {x y : Good} (h : Context v x y) :
    Context (fun i g => v ((Equiv.swap 0 1 : Equiv.Perm Agent) i) g) x y := by
  constructor
  · intro i g
    exact h.nonnegative _ g
  · exact h.distinct
  · intro i g
    fin_cases i
    · simpa [twoClanAnchors,Equiv.swap_apply_def] using h.favorite 1 g
    · simpa [twoClanAnchors,Equiv.swap_apply_def] using h.favorite 0 g
    · simpa [twoClanAnchors,Equiv.swap_apply_def] using h.favorite 2 g
    · simpa [twoClanAnchors,Equiv.swap_apply_def] using h.favorite 3 g
  · intro i hi T hT hc
    fin_cases i
    · simpa [value,twoClanAnchors,Equiv.swap_apply_def] using h.pairCap 1 (by decide) T hT hc
    · simpa [value,twoClanAnchors,Equiv.swap_apply_def] using h.pairCap 0 (by decide) T hT hc
    · exact False.elim (hi rfl)
    · simpa [value,twoClanAnchors,Equiv.swap_apply_def] using h.pairCap 3 (by decide) T hT hc

/-- Exact physical stock for two disjoint pure triples and the seventh atom. -/
structure TripleStock (x y : Good) (T U : Finset Good) (t : Good) : Prop where
  left_pure : T ⊆ pureGoods x y
  right_pure : U ⊆ pureGoods x y
  left_card : T.card = 3
  right_card : U.card = 3
  disjoint : Disjoint T U
  spare_pure : t ∈ pureGoods x y
  spare_left : t ∉ T
  spare_right : t ∉ U
  union_eq : T ∪ U ∪ {t} = pureGoods x y

theorem triple_stock_exists {x y : Good} (hxy : x ≠ y)
    {T U : Finset Good} (hT : T ⊆ pureGoods x y) (hU : U ⊆ pureGoods x y)
    (hTc : T.card = 3) (hUc : U.card = 3) (hd : Disjoint T U) :
    ∃ t, TripleStock x y T U t := by
  classical
  let R := pureGoods x y \ (T ∪ U)
  have hc : R.card = 1 := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset hT hU),
      pureGoods_card hxy,Finset.card_union_of_disjoint hd,hTc,hUc]
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp hc
  have hm : t ∈ R := by rw [ht]; simp
  obtain ⟨htL,htTU⟩ := Finset.mem_sdiff.mp hm
  refine ⟨t,hT,hU,hTc,hUc,hd,htL,?_,?_,?_⟩
  · exact fun hh => htTU (Finset.mem_union_left U hh)
  · exact fun hh => htTU (Finset.mem_union_right T hh)
  · rw [← ht]
    exact Finset.union_sdiff_of_subset (Finset.union_subset hT hU)

theorem TripleStock.symm {x y t : Good} {T U : Finset Good}
    (s : TripleStock x y T U t) : TripleStock x y U T t := by
  refine ⟨s.right_pure,s.left_pure,s.right_card,s.left_card,s.disjoint.symm,
    s.spare_pure,s.spare_right,s.spare_left,?_⟩
  simpa only [Finset.union_comm U T] using s.union_eq

theorem TripleStock.complete {x y t : Good} {T U : Finset Good}
    (s : TripleStock x y T U t) (hxy : x ≠ y) :
    Complete (![T,{x},{y,t},U] : Agent → Finset Good) := by
  have hxt := (mem_pureGoods.mp s.spare_pure).1
  have hyt := (mem_pureGoods.mp s.spare_pure).2
  have hxT := pure_not_x s.left_pure
  have hyT := pure_not_y s.left_pure
  have hxU := pure_not_x s.right_pure
  have hyU := pure_not_y s.right_pure
  have hTY : Disjoint T ({y,t} : Finset Good) := Finset.disjoint_left.mpr (fun g hg he =>
    (Finset.mem_insert.mp he).elim (fun eg => hyT (eg ▸ hg))
      (fun eg => s.spare_left ((Finset.mem_singleton.mp eg) ▸ hg)))
  have hUY : Disjoint U ({y,t} : Finset Good) := Finset.disjoint_left.mpr (fun g hg he =>
    (Finset.mem_insert.mp he).elim (fun eg => hyU (eg ▸ hg))
      (fun eg => s.spare_right ((Finset.mem_singleton.mp eg) ▸ hg)))
  apply complete_of_disjoint_card
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | contradiction
      | exact s.disjoint
      | exact s.disjoint.symm
      | exact hTY
      | exact hUY
      | simpa [Finset.disjoint_left,hxT,hyT,hxU,hyU,
          s.spare_left,s.spare_right,hxy,hxy.symm,hxt,hyt,hxt.symm,hyt.symm]
  · rw [Fin.sum_univ_four]
    simp [s.left_card,s.right_card,Finset.card_insert_of_notMem,hyt.symm]

/-- Every atom of a packet of size at least two is covered by its literal
head bound. The omitted atom can have price zero. -/
theorem atom_le_of_heads {v : Valuation} (hn : Nonnegative v)
    (i : Agent) {S : Finset Good} {b : ℝ} (hc : 2 ≤ S.card)
    (hhead : HeadBound v i S b) {a : Good} (ha : a ∈ S) : v i a ≤ b := by
  have hne : (S.erase a).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem ha]
    omega
  obtain ⟨g,hg⟩ := hne
  have ha' : a ∈ S.erase g := Finset.mem_erase.mpr
    ⟨(Finset.mem_erase.mp hg).1.symm,ha⟩
  exact (atom_le hn i ha').trans (hhead g (Finset.mem_of_mem_erase hg))

/-- One raised entry, with its exact pure-pair ceiling certificate. -/
structure Promotion (v w : Valuation) (x y : Good) : Prop where
  lower : ∀ i g, v i g ≤ w i g
  away : ∀ i g, i ≠ 2 ∨ g ≠ y → w i g = v i g
  original : Context v x y
  promoted : PairCaps.Context w x y

theorem Promotion.value_away {v w : Valuation} {x y : Good}
    (p : Promotion v w x y) (i : Agent) {S : Finset Good}
    (hs : i ≠ 2 ∨ y ∉ S) : value w i S = value v i S := by
  apply Finset.sum_congr rfl
  intro g hg
  apply p.away
  rcases hs with hi | hy
  · exact Or.inl hi
  · exact Or.inr (fun he => hy (he ▸ hg))

theorem Promotion.pure_value {v w : Valuation} {x y : Good}
    (p : Promotion v w x y) (i : Agent) {S : Finset Good}
    (hs : S ⊆ pureGoods x y) : value w i S = value v i S :=
  p.value_away i (Or.inr (pure_not_y hs))

/-- Restoring the raised favorite is immediate precisely when the
exceptional row does not own that physical good. -/
theorem Promotion.restore {v w : Valuation} {x y : Good}
    (p : Promotion v w x y) {X : Agent → Finset Good}
    (hc : Complete X) (he : LiteralEFX w X) (hy : y ∉ X 2) :
    HasCompleteEFX v := by
  refine ⟨X,hc,?_⟩
  intro i j g hg
  have hm : value v i ((X j).erase g) ≤ value w i ((X j).erase g) := by
    exact Finset.sum_le_sum (fun a _ => p.lower i a)
  have hr : value w i (X i) = value v i (X i) :=
    p.value_away i (by
      by_cases hi : i = 2
      · subst i
        exact Or.inr hy
      · exact Or.inl hi)
  rw [← hr]
  exact hm.trans (he i j g hg)

theorem exists_promotion {v : Valuation} {x y : Good} (h : Context v x y) :
    ∃ w : Valuation, Promotion v w x y := by
  classical
  obtain ⟨Q,hQ⟩ := PairCaps.exists_top_set h.nonnegative 2 (pureGoods x y) 2
    (by rw [pureGoods_card h.distinct]; decide)
  let M := max (v 2 y) (value v 2 Q)
  let w : Valuation := fun i g => if i = 2 ∧ g = y then M else v i g
  have hlow (i : Agent) (g : Good) : v i g ≤ w i g := by
    by_cases he : i = 2 ∧ g = y
    · rw [he.1,he.2]
      simpa [w,M] using (le_max_left (v 2 y) (value v 2 Q))
    · simp [w,he]
  have haway (i : Agent) (g : Good) (he : i ≠ 2 ∨ g ≠ y) : w i g = v i g := by
    have hh : ¬ (i = 2 ∧ g = y) := by tauto
    simp [w,hh]
  have hpure (i : Agent) (S : Finset Good) (hs : S ⊆ pureGoods x y) :
      value w i S = value v i S := by
    apply Finset.sum_congr rfl
    intro g hg
    exact haway i g (Or.inr (mem_pureGoods.mp (hs hg)).2)
  refine ⟨w,hlow,haway,h,?_⟩
  constructor
  · intro i g
    exact (h.nonnegative i g).trans (hlow i g)
  · exact h.distinct
  · intro i g
    by_cases hi : i = 2
    · subst i
      by_cases hg : g = y
      · subst g
        exact le_rfl
      · have hvg : v 2 g ≤ v 2 y := h.favorite 2 g
        simpa [w,twoClanAnchors,hg,M] using hvg.trans (le_max_left _ _)
    · rw [haway i g (Or.inl hi),
        haway i (twoClanAnchors x y i) (Or.inl hi)]
      exact h.favorite i g
  · intro i S hs hc
    rw [hpure i S hs]
    by_cases hi : i = 2
    · subst i
      have hnat : twoClanAnchors x y (2 : Agent) = y := rfl
      rw [hnat]
      simpa [w,M] using (hQ.maximum S hs hc).trans (le_max_right (v 2 y) (value v 2 Q))
    · rw [haway i (twoClanAnchors x y i) (Or.inl hi)]
      exact h.pairCap i hi S hs hc


/-- Literal two-active-row market with the native X mate bare. The D
receipt is natively funded; it and the bare X row see only pure two-heads
and atomic heads. No native floor is required at the active X row. -/
theorem complete_bare_X
    {v : Valuation} {x y : Good} (h : Context v x y)
    (A C D : Finset Good)
    (hc : Complete (![A,{x},C,D] : Agent → Finset Good))
    (hA : (A ⊆ pureGoods x y ∧ A.card ≤ 3) ∨ A.card ≤ 2)
    (hC : (C ⊆ pureGoods x y ∧ C.card ≤ 3) ∨ C.card ≤ 2)
    (hD : (D ⊆ pureGoods x y ∧ D.card ≤ 3) ∨ D.card ≤ 2)
    (hfloorD : v 3 y ≤ value v 3 D)
    (hAC : Buys v 0 A C) (hAD : Buys v 0 A D)
    (hCA : Buys v 2 C A) (hCD : Buys v 2 C D) :
    HasCompleteEFX v := by
  apply all_literal h.nonnegative (![A,{x},C,D] : Agent → Finset Good) hc
  intro i j hij
  fin_cases i <;> fin_cases j
  all_goals first | exact False.elim (hij rfl) | skip
  · exact singleton_buys h.nonnegative 0 A x
  · exact hAC
  · exact hAD
  · simpa [Buys,value,twoClanAnchors] using h.head 1 (by decide) hA
  · simpa [Buys,value,twoClanAnchors] using h.head 1 (by decide) hC
  · simpa [Buys,value,twoClanAnchors] using h.head 1 (by decide) hD
  · exact hCA
  · exact singleton_buys h.nonnegative 2 C x
  · exact hCD
  · exact fun g hg => (h.head 3 (by decide) hA g hg).trans hfloorD
  · exact singleton_buys h.nonnegative 3 D x
  · exact fun g hg => (h.head 3 (by decide) hC g hg).trans hfloorD

/-- Replacement for the manuscript's underfunded native-D crop. Exchange
the whole D bank with the native pair. The active X row faces exactly
the same physical packets as before, so its incoming guards are retained. -/
theorem native_D_whole_exchange
    {v : Valuation} {x y t : Good} {T U : Finset Good}
    (h : Context v x y) (s : TripleStock x y T U t)
    (hAU : Buys v 0 T U) (hAN : Buys v 0 T ({y,t} : Finset Good))
    (hCT : Buys v 2 U T) (hCy : v 2 y ≤ value v 2 U) :
    HasCompleteEFX v := by
  apply complete_bare_X h T U {y,t}
    (complete_swap_last (s.complete h.distinct))
    (Or.inl ⟨s.left_pure,s.left_card.le⟩)
    (Or.inl ⟨s.right_pure,s.right_card.le⟩)
    (Or.inr Finset.card_le_two)
    (atom_le h.nonnegative 3 (by simp)) hAU hAN hCT
  exact pair_buys 2 (mem_pureGoods.mp s.spare_pure).2.symm hCy
    ((h.favorite 2 t).trans hCy)

/-- A greatest offending C head inside the D bank satisfies the whole
exchange's exact guards, independently of the active X receipt's floor. -/
theorem greatest_D_head_exchange
    {v : Valuation} {x y t : Good} {T U E : Finset Good}
    (h : Context v x y) (s : TripleStock x y T U t)
    (hAU : Buys v 0 T U) (hAN : Buys v 0 T ({y,t} : Finset Good))
    (hE : E ⊆ U) (hET : HeadBound v 2 T (value v 2 E))
    (hhigh : v 2 y + v 2 t < value v 2 E) :
    HasCompleteEFX v := by
  have hEU := value_subset_monotone h.nonnegative 2 hE
  apply native_D_whole_exchange h s hAU hAN
    (fun g hg => (hET g hg).trans hEU)
  linarith [h.nonnegative 2 t]

end OneDefect
end Pro22TwoClans

