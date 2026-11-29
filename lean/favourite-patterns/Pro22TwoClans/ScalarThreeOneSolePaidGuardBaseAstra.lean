import Pro22TwoClans.ScalarThreeOneSolePaidSetup

/-! Every no-hard sole-S instance with both small guards.  The I raw-D
gate uses the actual first-depth witness; every omitted D bill comes
from a real compatible witness, including the alternate-witness repair.
                                          -/

set_option maxHeartbeats 14000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

structure SolePaidGuards {w : Valuation} {B : Finset Good}
    {base : Agent → Good} {low : Fin 5 → Good} {lower : Agent → ℝ}
    {X : Agent → Finset Good} (h : SolePaidContext w B base low lower X) : Prop where
  J : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), price w base low 3 0 {3,a} ≤ w 3 (base 3)

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable {h : SolePaidContext w B base low lower X} (g : SolePaidGuards h)

include g

theorem SolePaidGuards.small (a : Fin 5)
    (ha : a ∈ ({0,1,2} : Finset (Fin 5))) (r : Agent) :
    price w base low r 0 {3,a} ≤ price w base low r r (threeOneTails r) := by
  by_cases hr : r = 3
  · subst r
    simpa [threeOneTails,price] using g.J a ha
  · simpa [h.receipt] using h.small_C r hr a ha

theorem SolePaidGuards.row_prices (i : Agent) :
    price w base low i 0 {3,0} ≤ price w base low i i (threeOneTails i) ∧
    price w base low i 0 {3,1} ≤ price w base low i i (threeOneTails i) ∧
    price w base low i 0 {3,2} ≤ price w base low i i (threeOneTails i) :=
  ⟨g.small 0 (by decide) i,g.small 1 (by decide) i,g.small 2 (by decide) i⟩

theorem SolePaidGuards.permute_originals
    (e : Equiv.Perm (Fin 5)) (he3 : e 3 = 3) (he4 : e 4 = 4) :
    SolePaidGuards (h.permute_originals e he3 he4) := by
  constructor
  intro a ha
  have ha3 : a ≠ 3 := by fin_cases a <;> simp_all
  have ha4 : a ≠ 4 := by fin_cases a <;> simp_all
  have h3 : e a ≠ 3 := fun hh => ha3 (e.injective (hh.trans he3.symm))
  have h4 : e a ≠ 4 := fun hh => ha4 (e.injective (hh.trans he4.symm))
  have hm : e a ∈ ({0,1,2} : Finset (Fin 5)) := by
    have hh : e a = 0 ∨ e a = 1 ∨ e a = 2 := by omega
    simpa using hh
  simpa [price,ha3,ha3.symm,h3,h3.symm,he3] using g.J (e a) hm

end

macro "sole_guard_prices " g:term " with " h:term " at " i:term : tactic =>
  `(tactic| (sole_paid_prices $h at $i) <;>
             rcases ($g).row_prices $i with ⟨sg0,sg1,sg2⟩)

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable {h : SolePaidContext w B base low lower X} (g : SolePaidGuards h)

include g

theorem SolePaidGuards.large_T (a b : Fin 5)
    (ha : a ∈ ({0,1,2} : Finset (Fin 5)))
    (hb : b ∈ ({0,1,2} : Finset (Fin 5))) (hab : a ≠ b) :
    price w base low 1 0 {3,a,b} ≤ w 1 (base 2) := by
  by_contra! hbad
  let e : Agent → Agent := ![1,0,2,3]
  let K : Agent → Finset (Fin 5) := ![{4},{3,a,b},∅,∅]
  have ha3 : a ≠ 3 := by
    intro he; subst a; simpa using ha
  have hb3 : b ≠ 3 := by
    intro he; subst b; simpa using hb
  have ha4 : a ≠ 4 := by
    intro he; subst a; simpa using ha
  have hb4 : b ≠ 4 := by
    intro he; subst b; simpa using hb
  have hgains : ∀ i, value w i (X i) ≤ price w base low i (e i) (K i) := by
    intro i; fin_cases i
    · simpa [e,K] using h.S_veto.le
    · have hh := h.nh.disjoint.T_gain.trans hbad
      simpa [e,K,h.receipt,threeOneTails] using hh.le
    · simp [h.receipt,e,K,threeOneTails]
    · simp [h.receipt,e,K,threeOneTails]
  refine h.old.no_layout e (by decide) K ?_ ?_ ?_ hgains ?_
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [e,K,Finset.disjoint_left,ha4.symm,hb4.symm]
  · have hk : ({3,a,b} : Finset (Fin 5)).card = 3 := by
      simp [Finset.card_insert_of_notMem,ha3.symm,hb3.symm,hab]
    simpa [K,Fin.sum_univ_four,hk]
  · apply layout_efx h.old.inventory w h.old.nonnegative h.old.premium e K
    intro i j hij k hk
    apply le_trans ?_ (hgains i)
    fin_cases j
    · have hk4 : k = 4 := by simpa [K] using hk
      subst k
      simpa [K,e,price] using h.old.core_budget i 1 (Or.inr rfl)
    · have hk' : k ∈ ({3,a,b} : Finset (Fin 5)) := by simpa [K] using hk
      change price w base low i 0 (({3,a,b} : Finset (Fin 5)).erase k) ≤ value w i (X i)
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk'
      rcases hk' with he|he|he
      · subst k
        rw [Finset.erase_insert (by simp [ha3.symm,hb3.symm] :
          (3 : Fin 5) ∉ ({a,b} : Finset (Fin 5)))]
        exact h.old.source_subpacket i 0 (Or.inl rfl) {a,b} (by
          simp [threeOneTails,Finset.insert_subset_iff,ha,hb])
      · subst k
        rw [Finset.erase_insert_of_ne ha3.symm,
          Finset.erase_insert (by simpa using hab : a ∉ ({b} : Finset (Fin 5)))]
        rw [h.receipt]
        exact g.small b hb i
      · subst k
        rw [Finset.erase_insert_of_ne hb3.symm,Finset.erase_insert_of_ne hab,
          Finset.erase_singleton,Finset.insert_empty,h.receipt]
        exact g.small a ha i
    · simp [K] at hk
    · simp [K] at hk
  · refine ⟨0,?_⟩
    simpa [e,K] using h.S_veto


end
end Pro22TwoClans
