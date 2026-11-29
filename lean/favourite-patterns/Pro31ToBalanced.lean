import Pro31BareRoles
import Pro31BalancedComplete

/-!
# Exact width descent and completion of every positive bare-custody witness

Each width transfer is followed by the actual bare normalization theorem.
Its row permutation preserves the multiset of physical packet widths.
After 5/1 -> 4/2 all packets have at most four atoms; after 4/2 -> 3/3
all packets have at most three. The normalized source has width 3, 4, or 5,
so these bounds force strict descent. No extra custody callback is assumed.

STATUS: UNCHECKED against Lean 4.36.0 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
-/
namespace Pro31ThreeAgainstOne
open EFXThirdMethod.Foundation EFXFourThird
set_option maxHeartbeats 4000000

private theorem normalized_source_width_le
    {X : Agent → Finset Good} {e : Equiv.Perm Agent}
    {x : Good} {Y P Q : Finset Good} {k : ℕ}
    (heq : (fun i => X (e i)) =
      (![Y,P,Q,({x} : Finset Good)] : Agent → Finset Good))
    (hcard : ∀ i, (X i).card ≤ k) : Q.card ≤ k := by
  have hQ := congrFun heq (2 : Agent)
  change X (e 2) = Q at hQ
  have hh := hcard (e 2)
  rwa [hQ] at hh

/-- The entire normalized 4/2 shape closes. The only nonreturning width
transfer gives actual 3/3 after rerunning bare normalization. -/
theorem width_four_two_complete
    {v : Valuation} {x y : Good} {Y P Q : Finset Good}
    (h : WidthWitness v (inflate v x y) x y Y P Q)
    (hxy : x ≠ y) (hpos : ∀ i g, 0 < v i g)
    (hP : P.card = 2) (hQ : Q.card = 4) :
    HasCompleteEFX v := by
  classical
  by_contra hno
  rcases width_four_two_return_or_balanced h hP hQ with hdone |
    ⟨t,ht,hnewP,hnewQ,hc,he⟩
  · exact hno hdone
  · obtain ⟨e,Y',P',Q',he3,heq,hW,hwidth⟩ :=
      bare_roles_normalize hxy hpos h.favorite hc he (by rfl) hno
    have hle : Q'.card ≤ 3 := by
      apply normalized_source_width_le heq
      intro i
      fin_cases i <;> simp [h.y_card,hnewP,hnewQ]
    have hno' := row_relabel_noComplete hno e
    rcases hwidth with h15 | h24 | h33
    · omega
    · omega
    · exact hno' (balanced_widthWitness_complete hW h33.1 h33.2)

/-- The entire normalized 5/1 shape closes. Renormalization cannot
restore width five because every transferred physical packet has width
at most four. -/
theorem width_five_one_complete
    {v : Valuation} {x y : Good} {Y P Q : Finset Good}
    (h : WidthWitness v (inflate v x y) x y Y P Q)
    (hxy : x ≠ y) (hpos : ∀ i g, 0 < v i g)
    (hP : P.card = 1) (hQ : Q.card = 5) :
    HasCompleteEFX v := by
  classical
  by_contra hno
  obtain ⟨t,ht,hnewP,hnewQ,hc,he⟩ := width_five_one_transfer h hP hQ
  obtain ⟨e,Y',P',Q',he3,heq,hW,hwidth⟩ :=
    bare_roles_normalize hxy hpos h.favorite hc he (by rfl) hno
  have hle : Q'.card ≤ 4 := by
    apply normalized_source_width_le heq
    intro i
    fin_cases i <;> simp [h.y_card,hnewP,hnewQ]
  have hno' := row_relabel_noComplete hno e
  have hpos' : ∀ i g, 0 < (fun i g => v (e i) g) i g :=
    fun i g => hpos (e i) g
  rcases hwidth with h15 | h24 | h33
  · omega
  · exact hno' (width_four_two_complete hW hxy hpos' h24.1 h24.2)
  · exact hno' (balanced_widthWitness_complete hW h33.1 h33.2)

/-- Every positive modified complete EFX witness with bare minority x
returns through the pinned custody and width route. No all-shared
assumption is needed once that actual modified allocation is supplied. -/
theorem bare_modified_complete
    {v : Valuation} {x y : Good} {X : Agent → Finset Good}
    (hxy : x ≠ y) (hpos : ∀ i g, 0 < v i g) (hp : Peaks31 v x y)
    (hc : Complete X) (he : LiteralEFX (inflate v x y) X)
    (hxd : X 3 = {x}) : HasCompleteEFX v := by
  classical
  by_contra hno
  obtain ⟨e,Y,P,Q,he3,heq,hW,hwidth⟩ :=
    bare_roles_normalize hxy hpos hp hc he hxd hno
  have hno' := row_relabel_noComplete hno e
  have hpos' : ∀ i g, 0 < (fun i g => v (e i) g) i g :=
    fun i g => hpos (e i) g
  rcases hwidth with h15 | h24 | h33
  · exact hno' (width_five_one_complete hW hxy hpos' h15.1 h15.2)
  · exact hno' (width_four_two_complete hW hxy hpos' h24.1 h24.2)
  · exact hno' (balanced_widthWitness_complete hW h33.1 h33.2)

end Pro31ThreeAgainstOne
