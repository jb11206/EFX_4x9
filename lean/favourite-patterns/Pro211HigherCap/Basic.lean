import EFXFourThird.ShiftedHallComplete
import Pro211HigherCap.PhysicalOrder

/-!
# C-capped native physical stock

This module uses the pinned third-method definitions without modification.
The native pair and all complementary stocks are sets of physical Fin 9
goods. All heads below quantify over literal Finset.erase operations.

                                                                   
-/

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

def higherOutside (x y z p q : Good) : Finset Good :=
  threeTails x y z \ ({p,q} : Finset Good)

def higherDelta (v : Valuation) (z p q : Good) : ℝ :=
  value v 3 ({p,q} : Finset Good) - v 3 z

def higherGamma (v : Valuation) (y z : Good) : ℝ :=
  v 2 y - v 2 z

/-- The native stock after the separately owned lower-cap exits.
No one-pad bound on D, no B purchase of raw P, and no C wide-poverty
condition are part of this structure. -/
structure HigherCapNative (v : Valuation) (x y z p q : Good) : Prop where
  ctx : OrientedThreeAnchors v x y z
  capC : NativePurePairCap v 2 y (threeTails x y z)
  a_order : v 0 z ≤ v 0 y
  topD : TopTwo v 3 (threeTails x y z) p q
  paidD : v 3 z < value v 3 ({p,q} : Finset Good)

theorem HigherCapNative.outside_card
    {v : Valuation} {x y z p q : Good}
    (h : HigherCapNative v x y z p q) :
    (higherOutside x y z p q).card = 4 := by
  unfold higherOutside
  rw [Finset.card_sdiff_of_subset h.topD.pair_subset,
    threeTails_card x y z h.ctx.xy h.ctx.xz h.ctx.yz,h.topD.pair_size]

theorem HigherCapNative.delta_pos
    {v : Valuation} {x y z p q : Good}
    (h : HigherCapNative v x y z p q) :
    0 < higherDelta v z p q := sub_pos.mpr h.paidD

theorem HigherCapNative.gamma_nonnegative
    {v : Valuation} {x y z p q : Good}
    (h : HigherCapNative v x y z p q) :
    0 ≤ higherGamma v y z := by
  have favorite : Favorite v 2 y := h.ctx.favorites 2
  exact sub_nonneg.mpr (favorite z)

theorem HigherCapNative.shared_pure
    {v : Valuation} {x y z p q : Good}
    (h : HigherCapNative v x y z p q) :
    ∀ i : Agent, i = 0 ∨ i = 1 → ∀ T : Finset Good,
      T ⊆ threeTails x y z → T.card = 2 → value v i T < v i x := by
  exact three_anchors_shared_pure_pair_caps h.ctx.nonnegative x y z
    h.ctx.xy h.ctx.xz h.ctx.yz h.ctx.no_seed

/-- Equality is a paid seed: consequently the ordinary z+s bound is
strict in the no-seed native branch, even if s is worth zero. -/
theorem HigherCapNative.shared_outside_z
    {v : Valuation} {x y z p q : Good}
    (h : HigherCapNative v x y z p q) :
    ∀ i : Agent, i = 0 ∨ i = 1 →
      ∀ s ∈ higherOutside x y z p q, v i z + v i s < v i x := by
  intro i hi s hs
  obtain ⟨hsL,hsP⟩ := Finset.mem_sdiff.mp hs
  by_contra! paid
  exact hsP (three_anchors_paid_pair_contains_paid_pad h.ctx.nonnegative x y z
    h.ctx.xy h.ctx.xz h.ctx.yz h.ctx.no_seed hi (Or.inr rfl) hsL paid
    ({p,q} : Finset Good) h.topD.pair_subset h.topD.pair_size h.paidD.le)

/-- The fixed physical tie rule chooses the first D maximum and then the
first D maximum after that physical label is erased. Uncapped D makes this
actual top pair strictly paid. -/
theorem exists_higher_cap_native
    {v : Valuation} {x y z : Good}
    (ctx : OrientedThreeAnchors v x y z)
    (capC : NativePurePairCap v 2 y (threeTails x y z))
    (uncappedD : ¬ NativePurePairCap v 3 z (threeTails x y z))
    (aOrder : v 0 z ≤ v 0 y) :
    ∃ p q, HigherCapNative v x y z p q ∧
      FirstMax v 3 (threeTails x y z) p ∧
      FirstMax v 3 ((threeTails x y z).erase p) q := by
  obtain ⟨p,q,top,firstP,firstQ⟩ := exists_first_top_two v 3 (threeTails x y z)
    (by rw [threeTails_card x y z ctx.xy ctx.xz ctx.yz]; decide)
  have paid : v 3 z < value v 3 ({p,q} : Finset Good) := by
    by_contra! cheap
    apply uncappedD
    intro T hT hc
    exact (top.value_maximal hT hc).trans cheap
  exact ⟨p,q,⟨ctx,capC,aOrder,top,paid⟩,firstP,firstQ⟩

/-- This is a direct use of the already checked shifted-Hall theorem,
not a replacement endpoint or a new same-route assumption. -/
theorem higher_cap_shifted_hall
    {v : Valuation} {x y z p q : Good}
    (ctx : OrientedThreeAnchors v x y z)
    (paid : ShiftedHallPaid v x y z p q) : HasCompleteEFX v :=
  shifted_hall_complete ctx paid

/-- Exact unbundled port: the quartet is paid at C and every one of its
physical triple deletions is bought by B:y+p and D:z+q. -/
theorem higher_cap_shifted_quartet
    {v : Valuation} {x y z p q : Good}
    (ctx : OrientedThreeAnchors v x y z)
    (hq : q ∈ threeTails x y z)
    (hp : p ∈ (threeTails x y z).erase q)
    (cFloor : v 2 y ≤ value v 2 (((threeTails x y z).erase q).erase p))
    (bHeads : ∀ t ∈ ((threeTails x y z).erase q).erase p,
      value v 1 ((((threeTails x y z).erase q).erase p).erase t) ≤ v 1 y + v 1 p)
    (dHeads : ∀ t ∈ ((threeTails x y z).erase q).erase p,
      value v 3 ((((threeTails x y z).erase q).erase p).erase t) ≤ v 3 z + v 3 q) :
    HasCompleteEFX v :=
  shifted_hall_complete ctx ⟨hq,hp,cFloor,bHeads,dHeads⟩

/-- Once this predicate holds, a remaining callback cannot hide a use of
the shifted-Hall lemma: every witness has already been discharged. -/
def NoShiftedHall (v : Valuation) (x y z : Good) : Prop :=
  ¬ ∃ p q : Good, ShiftedHallPaid v x y z p q

/-- Complete a four-element physical stock after three distinct marks are
chosen. The conclusion has precisely the stock orientation used by the
two-scalar hinge: S = {a,f} disjoint-union {d,e}. -/
theorem exists_fourth_split
    (S : Finset Good) (hc : S.card = 4)
    {a d e : Good} (ha : a ∈ S) (hd : d ∈ S) (he : e ∈ S)
    (had : a ≠ d) (hae : a ≠ e) (hde : d ≠ e) :
    ∃ f : Good, a ≠ f ∧ ScalarStock S ({a,f} : Finset Good) ({d,e} : Finset Good) := by
  classical
  have hd' : d ∈ S.erase a := Finset.mem_erase.mpr ⟨had.symm,hd⟩
  have he' : e ∈ (S.erase a).erase d :=
    Finset.mem_erase.mpr ⟨hde.symm,Finset.mem_erase.mpr ⟨hae.symm,he⟩⟩
  let R := ((S.erase a).erase d).erase e
  have rc : R.card = 1 := by
    dsimp [R]
    rw [Finset.card_erase_of_mem he',Finset.card_erase_of_mem hd',
      Finset.card_erase_of_mem ha,hc]
  obtain ⟨f,hf⟩ := Finset.card_eq_one.mp rc
  have fR : f ∈ R := by rw [hf]; simp
  have fneE : f ≠ e := (Finset.mem_erase.mp fR).1
  have fneD : f ≠ d := (Finset.mem_erase.mp (Finset.mem_of_mem_erase fR)).1
  have fneA : f ≠ a :=
    (Finset.mem_erase.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase fR))).1
  have stock : insert a (insert d (insert e R)) = S := by
    dsimp [R]
    rw [Finset.insert_erase he',Finset.insert_erase hd',Finset.insert_erase ha]
  rw [hf] at stock
  refine ⟨f,fneA.symm,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro t ht hu
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht hu
    rcases ht with rfl | rfl
    · exact hu.elim had hae
    · exact hu.elim fneD fneE
  · rw [← stock]
    ext t
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_singleton]
    tauto

/-- Explicit complements for the opposed-maxima fallback, with no ordering
of numerical prices replacing physical distinctness. -/
theorem exists_outside_pair_split
    (S : Finset Good) (hc : S.card = 4)
    {a d : Good} (ha : a ∈ S) (hd : d ∈ S) (had : a ≠ d) :
    ∃ e f : Good, d ≠ e ∧ a ≠ f ∧
      ScalarStock S ({a,f} : Finset Good) ({d,e} : Finset Good) := by
  classical
  have hd' : d ∈ S.erase a := Finset.mem_erase.mpr ⟨had.symm,hd⟩
  have rest : ((S.erase a).erase d).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hd',Finset.card_erase_of_mem ha,hc]
    decide
  obtain ⟨e,he⟩ := rest
  have heS : e ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he)
  have hae : a ≠ e := (Finset.mem_erase.mp (Finset.mem_of_mem_erase he)).1.symm
  have hde : d ≠ e := (Finset.mem_erase.mp he).1.symm
  obtain ⟨f,haf,stock⟩ := exists_fourth_split S hc ha hd heS had hae hde
  exact ⟨e,f,hde,haf,stock⟩

end Pro211HigherCap
