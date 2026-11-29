import Pro22TwoClans.ScalarReindex

/-!
# Physical low peaks and a preselected peak-first row order

A genuine peak strictly exceeds the sum of every two other physical
low goods.  The predicate is therefore valid at ties and uses the same
physical labels as the scalar market.  The row order is selected before
the finite lexicographic maximum.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

def PhysicalLowPeak (w : Valuation) (L : Finset Good) (i : Agent) : Prop :=
  ∃ m ∈ L, ∀ U : Finset Good, U ⊆ L.erase m → U.card = 2 → value w i U < w i m

def PeakFirst (w : Valuation) (L : Finset Good) (priority : Equiv.Perm Agent) : Prop :=
  ∀ i j : Agent, i < j → PhysicalLowPeak w L (priority j) → PhysicalLowPeak w L (priority i)

theorem PeakFirst.earlier_peak
    {w : Valuation} {L : Finset Good} {priority : Equiv.Perm Agent}
    (h : PeakFirst w L priority) (i j : Agent)
    (hij : priority.symm i < priority.symm j) (hj : PhysicalLowPeak w L j) :
    PhysicalLowPeak w L i := by
  simpa using h (priority.symm i) (priority.symm j) hij (by simpa using hj)

theorem PeakFirst.reindex
    {w : Valuation} {L : Finset Good} {priority : Equiv.Perm Agent}
    (h : PeakFirst w L priority) (e : Equiv.Perm Agent) :
    PeakFirst (fun i g => w (e i) g) L (priority.trans e.symm) := by
  intro i j hij hj
  have hj' : PhysicalLowPeak w L (priority j) := by
    simpa only [PhysicalLowPeak,Equiv.trans_apply,Equiv.apply_symm_apply,value] using hj
  have hi := h i j hij hj'
  simpa only [PhysicalLowPeak,Equiv.trans_apply,Equiv.apply_symm_apply,value] using hi

/-- Finite construction of a row order with all satisfying rows first.
Within each class the physical row order is retained. -/
theorem exists_predicate_first_priority (P : Agent → Prop) :
    ∃ e : Equiv.Perm Agent, ∀ i j : Agent, i < j → P (e j) → P (e i) := by
  classical
  by_cases h0 : P 0 <;> by_cases h1 : P 1 <;> by_cases h2 : P 2 <;> by_cases h3 : P 3
  · let p : Agent → Agent := ![0,1,2,3]
    refine ⟨Equiv.ofBijective p (by decide),?_⟩
    change ∀ i j : Agent, i < j → P (p j) → P (p i)
    intro i j hij hj
    fin_cases i <;> fin_cases j <;> simp_all [p]
  · let p : Agent → Agent := ![0,1,2,3]
    refine ⟨Equiv.ofBijective p (by decide),?_⟩
    change ∀ i j : Agent, i < j → P (p j) → P (p i)
    intro i j hij hj
    fin_cases i <;> fin_cases j <;> simp_all [p]
  · let p : Agent → Agent := ![0,1,3,2]
    refine ⟨Equiv.ofBijective p (by decide),?_⟩
    change ∀ i j : Agent, i < j → P (p j) → P (p i)
    intro i j hij hj
    fin_cases i <;> fin_cases j <;> simp_all [p]
  · let p : Agent → Agent := ![0,1,2,3]
    refine ⟨Equiv.ofBijective p (by decide),?_⟩
    change ∀ i j : Agent, i < j → P (p j) → P (p i)
    intro i j hij hj
    fin_cases i <;> fin_cases j <;> simp_all [p]
  · let p : Agent → Agent := ![0,2,3,1]
    refine ⟨Equiv.ofBijective p (by decide),?_⟩
    change ∀ i j : Agent, i < j → P (p j) → P (p i)
    intro i j hij hj
    fin_cases i <;> fin_cases j <;> simp_all [p]
  · let p : Agent → Agent := ![0,2,1,3]
    refine ⟨Equiv.ofBijective p (by decide),?_⟩
    change ∀ i j : Agent, i < j → P (p j) → P (p i)
    intro i j hij hj
    fin_cases i <;> fin_cases j <;> simp_all [p]
  · let p : Agent → Agent := ![0,3,1,2]
    refine ⟨Equiv.ofBijective p (by decide),?_⟩
    change ∀ i j : Agent, i < j → P (p j) → P (p i)
    intro i j hij hj
    fin_cases i <;> fin_cases j <;> simp_all [p]
  · let p : Agent → Agent := ![0,1,2,3]
    refine ⟨Equiv.ofBijective p (by decide),?_⟩
    change ∀ i j : Agent, i < j → P (p j) → P (p i)
    intro i j hij hj
    fin_cases i <;> fin_cases j <;> simp_all [p]
  · let p : Agent → Agent := ![1,2,3,0]
    refine ⟨Equiv.ofBijective p (by decide),?_⟩
    change ∀ i j : Agent, i < j → P (p j) → P (p i)
    intro i j hij hj
    fin_cases i <;> fin_cases j <;> simp_all [p]
  · let p : Agent → Agent := ![1,2,0,3]
    refine ⟨Equiv.ofBijective p (by decide),?_⟩
    change ∀ i j : Agent, i < j → P (p j) → P (p i)
    intro i j hij hj
    fin_cases i <;> fin_cases j <;> simp_all [p]
  · let p : Agent → Agent := ![1,3,0,2]
    refine ⟨Equiv.ofBijective p (by decide),?_⟩
    change ∀ i j : Agent, i < j → P (p j) → P (p i)
    intro i j hij hj
    fin_cases i <;> fin_cases j <;> simp_all [p]
  · let p : Agent → Agent := ![1,0,2,3]
    refine ⟨Equiv.ofBijective p (by decide),?_⟩
    change ∀ i j : Agent, i < j → P (p j) → P (p i)
    intro i j hij hj
    fin_cases i <;> fin_cases j <;> simp_all [p]
  · let p : Agent → Agent := ![2,3,0,1]
    refine ⟨Equiv.ofBijective p (by decide),?_⟩
    change ∀ i j : Agent, i < j → P (p j) → P (p i)
    intro i j hij hj
    fin_cases i <;> fin_cases j <;> simp_all [p]
  · let p : Agent → Agent := ![2,0,1,3]
    refine ⟨Equiv.ofBijective p (by decide),?_⟩
    change ∀ i j : Agent, i < j → P (p j) → P (p i)
    intro i j hij hj
    fin_cases i <;> fin_cases j <;> simp_all [p]
  · let p : Agent → Agent := ![3,0,1,2]
    refine ⟨Equiv.ofBijective p (by decide),?_⟩
    change ∀ i j : Agent, i < j → P (p j) → P (p i)
    intro i j hij hj
    fin_cases i <;> fin_cases j <;> simp_all [p]
  · let p : Agent → Agent := ![0,1,2,3]
    refine ⟨Equiv.ofBijective p (by decide),?_⟩
    change ∀ i j : Agent, i < j → P (p j) → P (p i)
    intro i j hij hj
    fin_cases i <;> fin_cases j <;> simp_all [p]

/-- This order is available before choosing any scalar maximum. -/
theorem exists_peak_first_priority (w : Valuation) (L : Finset Good) :
    ∃ priority : Equiv.Perm Agent, PeakFirst w L priority :=
  exists_predicate_first_priority (PhysicalLowPeak w L)

end Pro22TwoClans
