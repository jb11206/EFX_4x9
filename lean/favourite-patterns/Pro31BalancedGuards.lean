import Pro31Minority

/-!
# Original-price guards for the balanced custody witness
All observations come from the actual modified allocation.
STATUS: UNCHECKED for Lean 4.36.0 and the pinned Mathlib.
-/
namespace Pro31ThreeAgainstOne
open EFXThirdMethod.Foundation EFXFourThird

theorem max_head_of_cheapest31 (v : Valuation) (i : Agent)
    {S : Finset Good} {t : Good} (ht : t ∈ S)
    (hmin : ∀ g ∈ S, v i t ≤ v i g) :
    ∀ g ∈ S, value v i (S.erase g) ≤ value v i (S.erase t) := by
  intro g hg
  have htval := value_erase v i t S ht
  have hgval := value_erase v i g S hg
  have hprice := hmin g hg
  linarith

/-- Each atom in a packet of width at least two is exposed by an actual
physical deletion. The price of that deletion is unrestricted. -/
theorem atom_le_headBound31 {v : Valuation} (hn : Nonnegative v)
    (i : Agent) {S : Finset Good} {b : ℝ} (hsize : 2 ≤ S.card)
    (hhead : HeadBound v i S b) : ∀ g ∈ S, v i g ≤ b := by
  intro g hg
  have htwo : 1 < S.card := by omega
  obtain ⟨a,ha,c,hc,hac⟩ := Finset.one_lt_card.mp htwo
  have hex : ∃ t ∈ S, g ≠ t := by
    by_cases hga : g = a
    · exact ⟨c,hc,by simpa [hga] using hac⟩
    · exact ⟨a,ha,hga⟩
  obtain ⟨t,ht,hgt⟩ := hex
  have hghead : g ∈ S.erase t := Finset.mem_erase.mpr ⟨hgt,hg⟩
  exact (value_atom_le31 hn i hghead).trans (hhead t ht)

namespace WidthWitness
variable {v w : Valuation} {x y : Good} {Y P Q : Finset Good}

theorem Y_strict_native (h : WidthWitness v w x y Y P Q) :
    v 0 x < value v 0 Y := by
  obtain ⟨r,hr,hpaid⟩ := h.nativeHeadA
  have hguard : value v 0 (Q.erase r) ≤ value v 0 Y := by
    simpa using h.head_Q 0 r hr
  exact hpaid.trans_le hguard

theorem native_head_cheapest_A (h : WidthWitness v w x y Y P Q)
    {r : Good} (hr : r ∈ Q) (hmin : ∀ g ∈ Q, v 0 r ≤ v 0 g) :
    v 0 x < value v 0 (Q.erase r) := by
  obtain ⟨g,hg,hpaid⟩ := h.nativeHeadA
  exact hpaid.trans_le (max_head_of_cheapest31 v 0 hr hmin g hg)

theorem native_head_cheapest_C (h : WidthWitness v w x y Y P Q)
    {q : Good} (hq : q ∈ Q) (hmin : ∀ g ∈ Q, v 2 q ≤ v 2 g) :
    v 2 x < value v 2 (Q.erase q) := by
  obtain ⟨g,hg,hpaid⟩ := h.nativeHeadC
  exact hpaid.trans_le (max_head_of_cheapest31 v 2 hq hmin g hg)

theorem B_atom_guards (h : WidthWitness v w x y Y P Q)
    (hQ : Q.card = 3) :
    ∀ g ∈ Y ∪ Q, v 1 g ≤ value v 1 P := by
  have hYhead : HeadBound v 1 Y (value v 1 P) := by
    intro t ht
    have hh := h.efx 1 0 t ht
    change value w 1 (Y.erase t) ≤ value w 1 P at hh
    rw [h.value_majority 1 (by decide),h.value_majority 1 (by decide)] at hh
    exact hh
  have hQhead : HeadBound v 1 Q (value v 1 P) := by
    intro t ht
    simpa using h.head_Q 1 t ht
  intro g hg
  rcases Finset.mem_union.mp hg with hY | hQg
  · exact atom_le_headBound31 h.nonnegative 1 (by simp [h.y_card]) hYhead g hY
  · exact atom_le_headBound31 h.nonnegative 1 (by omega) hQhead g hQg

theorem exists_y_pad (h : WidthWitness v w x y Y P Q) :
    ∃ s : Good, y ≠ s ∧ Y = {y,s} := by
  obtain ⟨a,b,hab,hY⟩ := Finset.card_eq_two.mp h.y_card
  have hy := h.y_mem
  rw [hY,Finset.mem_insert,Finset.mem_singleton] at hy
  rcases hy with rfl | rfl
  · exact ⟨b,hab,hY⟩
  · refine ⟨a,hab.symm,?_⟩
    rw [hY]
    ext g
    simp only [Finset.mem_insert,Finset.mem_singleton]
    exact or_comm

end WidthWitness
end Pro31ThreeAgainstOne
