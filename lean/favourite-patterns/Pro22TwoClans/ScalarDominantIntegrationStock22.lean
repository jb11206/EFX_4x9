import Pro22TwoClans.ScalarLayouts

/-!
# Exact physical (3,3,1,1) stock at the scalar maximum

This adapts the router's normalized width data to the immutable Pro
2+2 scalar endpoint. It extracts actual labels from the packets and
their actual unassigned ninth object. It is only stock bookkeeping and
does not assume the Pro recut is kernel-checked.
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem dominant_extract_physical_22_stock
    {w : Valuation} {B : Finset Good} {priority : Equiv.Perm Agent}
    {X : Agent → Finset Good} (hM : ScalarLexMaximum w B priority X)
    (h0 : (X 0).card = 3) (h1 : (X 1).card = 3)
    (h2 : (X 2).card = 1) (h3 : (X 3).card = 1) :
    ∃ (base : Agent → Good) (low : Fin 5 → Good),
      ScalarInventory B base low ∧
        X = ![{base 0,low 0,low 1},{base 1,low 2,low 3},{base 2},{base 3}] ∧
        ∀ i, low 4 ∉ X i := by
  classical
  have getCore (i : Agent) : ∃ c, c ∈ B ∧ c ∈ X i := (hM.state.cores i).exists
  choose core hcore using getCore
  have hcB (i : Agent) : core i ∈ B := (hcore i).1
  have hcX (i : Agent) : core i ∈ X i := (hcore i).2
  have hLc (i : Agent) (g : Good) (hg : g ∈ (X i).erase (core i)) : g ∉ B := by
    intro hgB
    exact (Finset.mem_erase.mp hg).1
      ((hM.state.cores i).unique ⟨hgB,Finset.mem_of_mem_erase hg⟩ (hcore i))
  have h0' : ((X 0).erase (core 0)).card = 2 := by
    rw [Finset.card_erase_of_mem (hcX 0),h0]
  have h1' : ((X 1).erase (core 1)).card = 2 := by
    rw [Finset.card_erase_of_mem (hcX 1),h1]
  obtain ⟨a,b,hab,hAB⟩ := Finset.card_eq_two.mp h0'
  obtain ⟨c,d,hcd,hCD⟩ := Finset.card_eq_two.mp h1'
  have hX0 : X 0 = {core 0,a,b} := by
    have hx := Finset.insert_erase (hcX 0)
    rw [hAB] at hx
    exact hx.symm
  have hX1 : X 1 = {core 1,c,d} := by
    have hx := Finset.insert_erase (hcX 1)
    rw [hCD] at hx
    exact hx.symm
  have bare (i : Agent) (hi : (X i).card = 1) : X i = {core i} := by
    obtain ⟨g,hg⟩ := Finset.card_eq_one.mp hi
    have hg' := hcX i
    rw [hg] at hg'
    have hcg := Finset.mem_singleton.mp hg'
    rw [hcg]
    exact hg
  have hX2 := bare 2 h2
  have hX3 := bare 3 h3
  have hlt : physicalLoad X < 9 := by rw [hM.load]; decide
  obtain ⟨q,hq⟩ := hM.state.exists_free hlt
  let low : Fin 5 → Good := ![a,b,c,d,q]
  have hqB := hM.state.free_not_core hq
  have hdifferent (u v : Good) (hu : u ∈ X 0) (hv : v ∈ X 1) : u ≠ v := by
    intro hEq
    exact Finset.disjoint_left.mp (hM.state.disjoint 0 1 (by decide)) hu (hEq.symm ▸ hv)
  have ha0 : a ∈ X 0 := by rw [hX0]; simp
  have hb0 : b ∈ X 0 := by rw [hX0]; simp
  have hc1 : c ∈ X 1 := by rw [hX1]; simp
  have hd1 : d ∈ X 1 := by rw [hX1]; simp
  have hac := hdifferent a c ha0 hc1
  have had := hdifferent a d ha0 hd1
  have hbc := hdifferent b c hb0 hc1
  have hbd := hdifferent b d hb0 hd1
  have fresh (i : Agent) (g : Good) (hg : g ∈ X i) : g ≠ q :=
    fun he => hq i (he ▸ hg)
  have haq := fresh 0 a ha0
  have hbq := fresh 0 b hb0
  have hcq := fresh 1 c hc1
  have hdq := fresh 1 d hd1
  have hLow (k : Fin 5) : low k ∉ B := by
    fin_cases k
    · exact hLc 0 a (by rw [hAB]; simp)
    · exact hLc 0 b (by rw [hAB]; simp)
    · exact hLc 1 c (by rw [hCD]; simp)
    · exact hLc 1 d (by rw [hCD]; simp)
    · exact hqB
  have hInj : Function.Injective low := by
    intro i j he
    fin_cases i <;> fin_cases j
    all_goals
      first
      | exact rfl
      | exact False.elim (hab he)
      | exact False.elim (hab he.symm)
      | exact False.elim (hac he)
      | exact False.elim (hac he.symm)
      | exact False.elim (had he)
      | exact False.elim (had he.symm)
      | exact False.elim (haq he)
      | exact False.elim (haq he.symm)
      | exact False.elim (hbc he)
      | exact False.elim (hbc he.symm)
      | exact False.elim (hbd he)
      | exact False.elim (hbd he.symm)
      | exact False.elim (hbq he)
      | exact False.elim (hbq he.symm)
      | exact False.elim (hcd he)
      | exact False.elim (hcd he.symm)
      | exact False.elim (hcq he)
      | exact False.elim (hcq he.symm)
      | exact False.elim (hdq he)
      | exact False.elim (hdq he.symm)
  refine ⟨core,low,⟨hcB,hM.state.cores_injective core hcX,
    hM.state.cores_cover core hcB hcX,hLow,hInj⟩,?_,hq⟩
  funext i
  fin_cases i
  · exact hX0
  · exact hX1
  · exact hX2
  · exact hX3

end Pro22TwoClans

#print axioms Pro22TwoClans.dominant_extract_physical_22_stock
