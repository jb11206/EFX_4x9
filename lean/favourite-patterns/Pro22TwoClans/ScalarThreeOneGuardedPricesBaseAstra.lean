import Pro22TwoClans.ScalarThreeOneHardCrossBudgets

/-!
# Both small guards in a crossed 3+1 scalar market

These are the actual scalar budgets shared by the hard and minimum-depth
no-hard chapters.  I need only buy raw D from the old C whole.  Only one
physical original D+z budget at J is assumed; its cheapest original
then supplies the required D+r budget.  No hard-I shortcut is used.

                                         
-/

set_option maxHeartbeats 8000000
set_option maxRecDepth 4000

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird ScalarTwoTwo

def crossedQuadHead (w : Valuation) (low : Fin 5 → Good) (X : Agent → Finset Good)
    (i : Agent) (r : Fin 5) : ℝ :=
  value w i (X 0) + w i (low 3) - w i (low r)

structure GuardedCrossPrices (w : Valuation) (B : Finset Good)
    (base : Agent → Good) (low : Fin 5 → Good) (lower : Agent → ℝ)
    (X : Agent → Finset Good) : Prop where
  old : ScalarThreeOneContext w B base low lower X
  S_gain : price w base low 0 0 {0,1,2} < w 0 (base 3)
  T_gain : price w base low 1 1 {3} < w 1 (base 2)
  T_buys_G : w 1 (base 3) ≤ price w base low 1 1 {3}
  D_whole_I : w 2 (base 1) ≤ value w 2 (X 0)
  hardD : value w 3 (X 3) < price w base low 3 1 {4}
  freeT : w 1 (low 4) ≤ w 1 (low 3)
  smallS : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), price w base low 0 0 {3,a} ≤ w 0 (base 3)
  smallJ : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), price w base low 3 0 {3,a} ≤ w 3 (base 3)
  smallT : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), price w base low 1 0 {3,a} ≤ value w 1 (X 1)
  smallI : ∀ a ∈ ({0,1,2} : Finset (Fin 5)), price w base low 2 0 {3,a} ≤ value w 2 (X 2)
  some_D_J : ∃ a ∈ ({0,1,2} : Finset (Fin 5)), price w base low 3 1 {a} ≤ w 3 (base 3)

theorem exists_first_original_min (w : Valuation) (low : Fin 5 → Good) (i : Agent) :
    ∃ a ∈ ({0,1,2} : Finset (Fin 5)),
      (∀ b ∈ ({0,1,2} : Finset (Fin 5)), w i (low a) ≤ w i (low b)) ∧
      (∀ b ∈ ({0,1,2} : Finset (Fin 5)), w i (low b) = w i (low a) → low a ≤ low b) := by
  classical
  let A : Finset (Fin 5) := {0,1,2}
  obtain ⟨m,hm,hmin⟩ := Finset.exists_min_image A (fun k => w i (low k)) (by simp [A])
  let T := A.filter (fun k => w i (low k) = w i (low m))
  have hT : T.Nonempty := ⟨m,by simp [T,hm]⟩
  obtain ⟨a,ha,hphys⟩ := Finset.exists_min_image T low hT
  have haA := (Finset.mem_filter.mp ha).1
  have hae := (Finset.mem_filter.mp ha).2
  refine ⟨a,haA,?_,?_⟩
  · intro b hb
    rw [hae]
    exact hmin b hb
  · intro b hb he
    exact hphys b (Finset.mem_filter.mpr ⟨hb,he.trans hae⟩)

private theorem astraTableRows (i : Agent) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide

private theorem astraTableLows (a : Fin 5) :
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by fin_cases a <;> decide

section

variable {w : Valuation} {B : Finset Good} {base : Agent → Good} {low : Fin 5 → Good}
  {lower : Agent → ℝ} {X : Agent → Finset Good}
variable (h : GuardedCrossPrices w B base low lower X)

include h

theorem GuardedCrossPrices.permute_originals
    (e : Equiv.Perm (Fin 5)) (he3 : e 3 = 3) (he4 : e 4 = 4) :
    GuardedCrossPrices w B base (fun k => low (e k)) lower X := by
  have hn := h.old.permute_originals e he3 he4
  have hp (i : Agent) : price w base (fun k => low (e k)) i 0 {0,1,2} =
      price w base low i 0 {0,1,2} := by
    have hh := (hn.old_price i 0).symm.trans (h.old.old_price i 0)
    simpa only [threeOneTails,Matrix.cons_val_zero] using hh
  have hmem (a : Fin 5) (ha : a ∈ ({0,1,2} : Finset (Fin 5))) :
      e a ∈ ({0,1,2} : Finset (Fin 5)) := by
    have ha3 : a ≠ 3 := by fin_cases a <;> simp_all
    have ha4 : a ≠ 4 := by fin_cases a <;> simp_all
    have h3 : e a ≠ 3 := fun hh => ha3 (e.injective (hh.trans he3.symm))
    have h4 : e a ≠ 4 := fun hh => ha4 (e.injective (hh.trans he4.symm))
    have hh : e a = 0 ∨ e a = 1 ∨ e a = 2 := by omega
    simpa using hh
  have hprice (i : Agent) (a : Fin 5) (ha : a ∈ ({0,1,2} : Finset (Fin 5))) :
      price w base (fun k => low (e k)) i 0 {3,a} = price w base low i 0 {3,e a} := by
    have ha3 : a ≠ 3 := by fin_cases a <;> simp_all
    have hea3 : e a ≠ 3 := by
      intro hh
      exact ha3 (e.injective (hh.trans he3.symm))
    simp [price,ha3,ha3.symm,hea3,hea3.symm,he3]
  refine {
    old := hn
    S_gain := by simpa only [hp] using h.S_gain
    T_gain := by simpa [price,he3] using h.T_gain
    T_buys_G := by simpa [price,he3] using h.T_buys_G
    D_whole_I := h.D_whole_I
    hardD := by simpa [price,he4] using h.hardD
    freeT := by simpa only [he3,he4] using h.freeT
    smallS := fun a ha => by rw [hprice 0 a ha]; exact h.smallS (e a) (hmem a ha)
    smallJ := fun a ha => by rw [hprice 3 a ha]; exact h.smallJ (e a) (hmem a ha)
    smallT := fun a ha => by rw [hprice 1 a ha]; exact h.smallT (e a) (hmem a ha)
    smallI := fun a ha => by rw [hprice 2 a ha]; exact h.smallI (e a) (hmem a ha)
    some_D_J := ?_ }
  obtain ⟨a,ha,hpaid⟩ := h.some_D_J
  have h3 : e.symm a ≠ 3 := by
    intro hh
    have he : a = 3 := by simpa only [Equiv.apply_symm_apply,he3] using congrArg e hh
    fin_cases a <;> simp_all
  have h4 : e.symm a ≠ 4 := by
    intro hh
    have he : a = 4 := by simpa only [Equiv.apply_symm_apply,he4] using congrArg e hh
    fin_cases a <;> simp_all
  have hamem : e.symm a ∈ ({0,1,2} : Finset (Fin 5)) := by
    have hh : e.symm a = 0 ∨ e.symm a = 1 ∨ e.symm a = 2 := by omega
    simpa using hh
  exact ⟨e.symm a,hamem,by simpa [price] using hpaid⟩

theorem GuardedCrossPrices.finish_layout
    (e : Agent → Agent) (he : Function.Bijective e) (K : Agent → Finset (Fin 5))
    (hdis : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hsize : (∑ i : Agent, (K i).card) = 5)
    (hpaid : ∀ i j, i ≠ j → ∀ a ∈ K j,
      price w base low i (e j) ((K j).erase a) ≤ price w base low i (e i) (K i)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore B Y := by
  have hY := h.old.inventory.layoutBy e he K hdis
  exact ⟨scalarLayoutBy base low e K,h.old.inventory.layoutBy_complete e he K hdis hsize,
    layout_efx h.old.inventory w h.old.nonnegative h.old.premium e K hpaid,hY.cores⟩



end

end Pro22TwoClans
