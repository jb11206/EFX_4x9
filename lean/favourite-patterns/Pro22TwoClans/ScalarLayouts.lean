import Pro22TwoClans.ScalarMaximum

/-!
# Physical scalar inventory and finite recut layouts

Core and low labels remain physical.  A layout assigns finite sets of
the five low indices to a permutation of the four actual cores.  The
stock theorem proves disjointness, one-core ownership, physical load,
and completeness when five low indices are assigned.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

structure ScalarInventory (B : Finset Good) (base : Agent → Good)
    (lo : Fin 5 → Good) : Prop where
  core : ∀ i, base i ∈ B
  coreInjective : Function.Injective base
  coreCover : ∀ g ∈ B, ∃ i, base i = g
  low : ∀ i, lo i ∉ B
  lowInjective : Function.Injective lo

theorem ScalarInventory.base_ne_low
    {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    (h : ScalarInventory B base low) (i : Agent) (j : Fin 5) : base i ≠ low j :=
  fun he => h.low j (he ▸ h.core i)

theorem ScalarInventory.low_ne
    {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    (h : ScalarInventory B base low) (i j : Fin 5) (hij : i ≠ j) : low i ≠ low j :=
  fun he => hij (h.lowInjective he)

theorem ScalarInventory.core_ne
    {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    (h : ScalarInventory B base low) (i j : Agent) (hij : i ≠ j) : base i ≠ base j :=
  fun he => hij (h.coreInjective he)

theorem ScalarInventory.permute_lows
    {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    (h : ScalarInventory B base low) (e : Equiv.Perm (Fin 5)) :
    ScalarInventory B base (fun k => low (e k)) := by
  exact ⟨h.core,h.coreInjective,h.coreCover,fun k => h.low (e k),
    fun _ _ he => e.injective (h.lowInjective he)⟩

theorem ScalarInventory.permute_cores
    {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    (h : ScalarInventory B base low) (e : Equiv.Perm Agent) :
    ScalarInventory B (fun i => base (e i)) low := by
  refine ⟨fun i => h.core (e i),h.coreInjective.comp e.injective,?_,h.low,h.lowInjective⟩
  intro g hg
  obtain ⟨i,hi⟩ := h.coreCover g hg
  exact ⟨e.symm i,by simpa using hi⟩

def scalarLayout (base : Agent → Good) (low : Fin 5 → Good)
    (e : Equiv.Perm Agent) (K : Agent → Finset (Fin 5)) : Agent → Finset Good :=
  fun i => insert (base (e i)) ((K i).image low)

def scalarLayoutBy (base : Agent → Good) (low : Fin 5 → Good)
    (e : Agent → Agent) (K : Agent → Finset (Fin 5)) : Agent → Finset Good :=
  fun i => insert (base (e i)) ((K i).image low)

theorem ScalarInventory.layout
    {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    (h : ScalarInventory B base low) (e : Equiv.Perm Agent) (K : Agent → Finset (Fin 5))
    (hdis : ∀ i j, i ≠ j → Disjoint (K i) (K j)) :
    PartialCoreState B (scalarLayout base low e K) := by
  apply assemble_partial_core_state B (fun i => base (e i)) (fun i => (K i).image low)
    (fun i => h.core (e i)) (h.coreInjective.comp e.injective)
    (fun g hg => by
      obtain ⟨i,hi⟩ := h.coreCover g hg
      exact ⟨e.symm i,by simpa using hi⟩)
  · intro i g hg
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hg
    exact h.low a
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro g hg hg'
    obtain ⟨a,ha,haeq⟩ := Finset.mem_image.mp hg
    obtain ⟨b,hb,hbeq⟩ := Finset.mem_image.mp hg'
    have hab : a = b := h.lowInjective (haeq.trans hbeq.symm)
    subst b
    exact Finset.disjoint_left.mp (hdis i j hij) ha hb

theorem ScalarInventory.layout_load
    {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    (h : ScalarInventory B base low) (e : Equiv.Perm Agent) (K : Agent → Finset (Fin 5)) :
    physicalLoad (scalarLayout base low e K) = (∑ i : Agent, (K i).card) + 4 := by
  have hcard (i : Agent) :
      (scalarLayout base low e K i).card = (K i).card + 1 := by
    have hnot : base (e i) ∉ (K i).image low := by
      intro hm
      obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hm
      exact h.low a (ha.symm ▸ h.core (e i))
    rw [scalarLayout,Finset.card_insert_of_notMem hnot,
      Finset.card_image_of_injective _ h.lowInjective]
  unfold physicalLoad
  simp_rw [hcard]
  rw [Finset.sum_add_distrib]
  simp

theorem ScalarInventory.layout_complete
    {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    (h : ScalarInventory B base low) (e : Equiv.Perm Agent) (K : Agent → Finset (Fin 5))
    (hdis : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hcount : (∑ i : Agent, (K i).card) = 5) :
    Complete (scalarLayout base low e K) := by
  apply (h.layout e K hdis).complete
  rw [h.layout_load,hcount]

theorem ScalarInventory.layoutBy
    {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    (h : ScalarInventory B base low) (e : Agent → Agent) (he : Function.Bijective e)
    (K : Agent → Finset (Fin 5)) (hdis : ∀ i j, i ≠ j → Disjoint (K i) (K j)) :
    PartialCoreState B (scalarLayoutBy base low e K) :=
  h.layout (Equiv.ofBijective e he) K hdis

theorem ScalarInventory.layoutBy_load
    {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    (h : ScalarInventory B base low) (e : Agent → Agent) (he : Function.Bijective e)
    (K : Agent → Finset (Fin 5)) :
    physicalLoad (scalarLayoutBy base low e K) = (∑ i : Agent, (K i).card) + 4 :=
  h.layout_load (Equiv.ofBijective e he) K

theorem ScalarInventory.layoutBy_complete
    {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
    (h : ScalarInventory B base low) (e : Agent → Agent) (he : Function.Bijective e)
    (K : Agent → Finset (Fin 5)) (hdis : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hcount : (∑ i : Agent, (K i).card) = 5) :
    Complete (scalarLayoutBy base low e K) :=
  h.layout_complete (Equiv.ofBijective e he) K hdis hcount

/-- The actual normalized 2+1+1 old stock determines five distinct low
labels.  Disjoint old packets and the one genuinely free label establish
all cross-packet inequalities; x≠y records the two physical source pads. -/
theorem scalar_inventory_of_double_single_single
    (C D F G x y t p q : Good) (hxy : x ≠ y)
    (X : Agent → Finset Good) (hXshape : X = ![{C,x,y},{D,t},{F,p},{G}])
    (hX : PartialCoreState {C,D,F,G} X)
    (hlo : ∀ l ∈ ({x,y,t,p,q} : Finset Good), l ∉ ({C,D,F,G} : Finset Good))
    (hq : ∀ i, q ∉ X i) :
    ScalarInventory {C,D,F,G} (![C,D,F,G] : Agent → Good)
      (![x,y,t,p,q] : Fin 5 → Good) := by
  let base : Agent → Good := ![C,D,F,G]
  let low : Fin 5 → Good := ![x,y,t,p,q]
  have hb (i : Agent) : base i ∈ ({C,D,F,G} : Finset Good) := by fin_cases i <;> simp [base]
  have hbX (i : Agent) : base i ∈ X i := by fin_cases i <;> simp [base,hXshape]
  have cross (i j : Agent) (hij : i ≠ j) (a b : Good) (ha : a ∈ X i) (hb : b ∈ X j) :
      a ≠ b := by
    intro he
    exact Finset.disjoint_left.mp (hX.disjoint i j hij) ha (he.symm ▸ hb)
  have fresh (i : Agent) (a : Good) (ha : a ∈ X i) : a ≠ q :=
    fun he => hq i (he ▸ ha)
  have hxt : x ≠ t := cross 0 1 (by decide) x t (by simp [hXshape]) (by simp [hXshape])
  have hxp : x ≠ p := cross 0 2 (by decide) x p (by simp [hXshape]) (by simp [hXshape])
  have hyt : y ≠ t := cross 0 1 (by decide) y t (by simp [hXshape]) (by simp [hXshape])
  have hyp : y ≠ p := cross 0 2 (by decide) y p (by simp [hXshape]) (by simp [hXshape])
  have htp : t ≠ p := cross 1 2 (by decide) t p (by simp [hXshape]) (by simp [hXshape])
  have hxq : x ≠ q := fresh 0 x (by simp [hXshape])
  have hyq : y ≠ q := fresh 0 y (by simp [hXshape])
  have htq : t ≠ q := fresh 1 t (by simp [hXshape])
  have hpq : p ≠ q := fresh 2 p (by simp [hXshape])
  refine ⟨hb,hX.cores_injective base hbX,hX.cores_cover base hb hbX,?_,?_⟩
  · intro i
    fin_cases i <;> apply hlo <;> simp [low]
  · intro i j he
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact rfl
      | exact False.elim (hxy he)
      | exact False.elim (hxy he.symm)
      | exact False.elim (hxt he)
      | exact False.elim (hxt he.symm)
      | exact False.elim (hxp he)
      | exact False.elim (hxp he.symm)
      | exact False.elim (hyt he)
      | exact False.elim (hyt he.symm)
      | exact False.elim (hyp he)
      | exact False.elim (hyp he.symm)
      | exact False.elim (htp he)
      | exact False.elim (htp he.symm)
      | exact False.elim (hxq he)
      | exact False.elim (hxq he.symm)
      | exact False.elim (hyq he)
      | exact False.elim (hyq he.symm)
      | exact False.elim (htq he)
      | exact False.elim (htq he.symm)
      | exact False.elim (hpq he)
      | exact False.elim (hpq he.symm)

end Pro22TwoClans
