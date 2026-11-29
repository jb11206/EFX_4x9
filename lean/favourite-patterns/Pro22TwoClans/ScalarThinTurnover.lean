import Pro22TwoClans.HardNonsourceComplete

/-!
# Thin two-source turnovers along actual old paths

The source pool is replaced by C and D with exactly one fresh pad,
while all outside physical packets follow the old path permutation.
The marked outside F+p is preserved; bare G emits no nonempty head.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

def optionalScalarPad (padded : Bool) (c q : Good) : Finset Good :=
  if padded then {c,q} else {c}

theorem optionalScalarPad_heads
    (w : Valuation) (hn : Nonnegative w) (padded : Bool) (c q : Good)
    (hcq : c ≠ q) (i : Agent) (hqc : w i q ≤ w i c)
    (floor : ℝ) (hc : w i c ≤ floor) :
    ∀ g, g ∈ optionalScalarPad padded c q →
      value w i ((optionalScalarPad padded c q).erase g) ≤ floor := by
  cases padded
  · intro g hg
    have he : g = c := Finset.mem_singleton.mp hg
    subst g
    simpa [optionalScalarPad,value] using (hn i c).trans hc
  · exact opposite_pair_heads w i c q hcq floor hqc hc

variable {w : Valuation} {priority : Equiv.Perm Agent}
  {C D F G x y t p q : Good} {X : Agent → Finset Good}

theorem DoubleSingleConfig.thin_turnover_state
    (h : DoubleSingleConfig w priority C D F G x y t p q X)
    (padC : Bool) (i j : Agent) (hij : i ≠ j) (e : Equiv.Perm Agent)
    (hei : e i = 0) (hej : e j = 1) :
    PartialCoreState {C,D,F,G}
      (pooledTurnover X e i j (optionalScalarPad padC C q) (optionalScalarPad (!padC) D q)) ∧
    physicalLoad
      (pooledTurnover X e i j (optionalScalarPad padC C q) (optionalScalarPad (!padC) D q)) ≤ 8 := by
  classical
  let Q := optionalScalarPad padC C q
  let R := optionalScalarPad (!padC) D q
  have hCD : C ≠ D := fun he => (by decide : (0 : Agent) ≠ 1)
    (h.inventory.coreInjective he)
  have hCq : C ≠ q := h.inventory.base_ne_low 0 4
  have hDq : D ≠ q := h.inventory.base_ne_low 1 4
  have hstock : Q ∪ R ⊆ insert q (X 0 ∪ X 1) := by
    intro g hg
    have hm : g = C ∨ g = D ∨ g = q := by
      cases padC <;>
        simpa [Q,R,optionalScalarPad,or_assoc,or_left_comm,or_comm] using hg
    rcases hm with rfl | rfl | rfl <;> simp [h.shape]
  have hd : Disjoint Q R := by
    apply Finset.disjoint_left.mpr
    intro a hq hr
    cases padC
    · change a∈({C}:Finset Good) at hq
      change a∈({D,q}:Finset Good) at hr
      have e := Finset.mem_singleton.mp hq
      subst a
      simp [hCD,hCq] at hr
    · change a∈({C,q}:Finset Good) at hq
      change a∈({D}:Finset Good) at hr
      have e := Finset.mem_singleton.mp hr
      subst a
      simp [hCD.symm,hDq] at hq
  have one (c : Good) (hc : c ∈ ({C,D,F,G} : Finset Good)) (padded : Bool) :
      ∃! d, d ∈ ({C,D,F,G} : Finset Good) ∧ d ∈ optionalScalarPad padded c q := by
    refine ⟨c,⟨hc,by cases padded <;> simp [optionalScalarPad]⟩,?_⟩
    intro d hd'
    cases padded
    · exact Finset.mem_singleton.mp hd'.2
    · have hm : d = c ∨ d = q := by simpa [optionalScalarPad] using hd'.2
      rcases hm with he | he
      · exact he
      · exact False.elim (h.inventory.low 4 (he ▸ hd'.1))
  have hkeep : ∀ c ∈ ({C,D,F,G} : Finset Good), c ∈ X 0 ∪ X 1 → c ∈ Q ∪ R := by
    intro c hc hm
    rcases Finset.mem_union.mp hm with hm | hm
    · have he : c = C := (h.maximum.state.cores 0).unique
        ⟨hc,hm⟩ ⟨by simp,by simp [h.shape]⟩
      cases padC <;> simp [Q,R,optionalScalarPad,he]
    · have he : c = D := (h.maximum.state.cores 1).unique
        ⟨hc,hm⟩ ⟨by simp,by simp [h.shape]⟩
      cases padC <;> simp [Q,R,optionalScalarPad,he]
  have hQsize : Q.card ≤ (X 0).card := by
    cases padC <;> simp [Q,optionalScalarPad,h.shape,hCq,
      (show C≠x from h.inventory.base_ne_low 0 0),(show C≠y from h.inventory.base_ne_low 0 1),(show x≠y from h.inventory.low_ne 0 1 (by decide))]
  have hRsize : R.card ≤ (X 1).card := by
    cases padC <;> simp [R,optionalScalarPad,h.shape,hDq,(show D≠t from h.inventory.base_ne_low 1 2)]
  exact ⟨pooled_turnover_state h.maximum.state 0 1 i j hij e hei hej Q R q h.free
      hstock hd (one C (by simp) padC) (one D (by simp) (!padC)) hkeep,
    (pooled_turnover_load X 0 1 i j hij e hei hej Q R hQsize hRsize).trans h.bounded.eligible.2.2.1⟩

theorem DoubleSingleConfig.thin_turnover_literalEFX
    (h : DoubleSingleConfig w priority C D F G x y t p q X)
    (padC : Bool) (i j : Agent) (hij : i ≠ j) (e : Equiv.Perm Agent)
    (hei : e i = 0) (hej : e j = 1) (later : Agent)
    (hgains : ∀ k, k ≠ later → value w k (X k) ≤
      value w k (pooledTurnover X e i j
        (optionalScalarPad padC C q) (optionalScalarPad (!padC) D q) k))
    (hC : w later C ≤ value w later (pooledTurnover X e i j
      (optionalScalarPad padC C q) (optionalScalarPad (!padC) D q) later))
    (hD : w later D ≤ value w later (pooledTurnover X e i j
      (optionalScalarPad padC C q) (optionalScalarPad (!padC) D q) later))
    (hF : w later F ≤ value w later (pooledTurnover X e i j
      (optionalScalarPad padC C q) (optionalScalarPad (!padC) D q) later)) :
    LiteralEFX w (pooledTurnover X e i j
      (optionalScalarPad padC C q) (optionalScalarPad (!padC) D q)) := by
  let Q := optionalScalarPad padC C q
  let R := optionalScalarPad (!padC) D q
  let Y := pooledTurnover X e i j Q R
  have hQheads : OldPaidHeads w X Q := fun k => optionalScalarPad_heads w h.nonnegative padC C q
    (h.inventory.base_ne_low 0 4) k (h.premium k C (by simp) q (h.inventory.low 4)) _ (h.rawC k)
  have hRheads : OldPaidHeads w X R := fun k => optionalScalarPad_heads w h.nonnegative (!padC) D q
    (h.inventory.base_ne_low 1 4) k (h.premium k D (by simp) q (h.inventory.low 4)) _ (h.rawD k)
  have hheads (k : Agent) : OldPaidHeads w X (Y k) := by
    by_cases hki : k = i
    · subst k
      simpa [Y,pooledTurnover] using hQheads
    by_cases hkj : k = j
    · subst k
      simpa [Y,pooledTurnover,hij.symm] using hRheads
    · intro a g hg
      have hh := h.maximum.efx a (e k) g (by simpa [Y,pooledTurnover,hki,hkj] using hg)
      simpa [Y,pooledTurnover,hki,hkj] using hh
  apply literalEFX_of_old_paid_packets_except w X Y later hheads hgains
  intro k g hg
  by_cases hki : k = i
  · subst k
    simpa [Y,pooledTurnover] using optionalScalarPad_heads w h.nonnegative padC C q
      (h.inventory.base_ne_low 0 4) later
      (h.premium later C (by simp) q (h.inventory.low 4)) _ hC g
      (by simpa [Y,pooledTurnover] using hg)
  by_cases hkj : k = j
  · subst k
    simpa [Y,pooledTurnover,hij.symm] using optionalScalarPad_heads w h.nonnegative (!padC) D q
      (h.inventory.base_ne_low 1 4) later
      (h.premium later D (by simp) q (h.inventory.low 4)) _ hD g
      (by simpa [Y,pooledTurnover,hij.symm] using hg)
  have he0 : e k ≠ 0 := fun he => hki (e.injective (he.trans hei.symm))
  have he1 : e k ≠ 1 := fun he => hkj (e.injective (he.trans hej.symm))
  have exhaust : ∀ a : Agent, a≠0 → a≠1 → a=2∨a=3 := by decide
  have he23 : e k = 2 ∨ e k = 3 := exhaust (e k) he0 he1
  rcases he23 with he | he
  · have hpacket : Y k = {F,p} := by simp [Y,pooledTurnover,hki,hkj,h.shape,he]
    rw [hpacket] at hg ⊢
    exact opposite_pair_heads w later F p (h.inventory.base_ne_low 2 3) _
      (h.premium later F (by simp) p (h.inventory.low 3)) hF g hg
  · have hpacket : Y k = {G} := by simp [Y,pooledTurnover,hki,hkj,h.shape,he]
    rw [hpacket] at hg ⊢
    have heq : g = G := Finset.mem_singleton.mp hg
    subst g
    simpa [value] using value_nonnegative w h.nonnegative later (Y later)

end Pro22TwoClans
