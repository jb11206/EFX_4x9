import Pro31Bare
import EFXFourThird.RoleNormal

/-!
# Majority-row orientation of a bare-minority witness

The minority remains row 3 throughout. First the existing physical owner
of y becomes row 0. The two remaining majority roles are then ordered by
their actual greatest row-0 deletion heads. Only whole packet labels and
observer indices are renamed; the physical tie order is untouched.

STATUS: UNCHECKED, Lean 4.36.0 with Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
-/

namespace Pro31ThreeAgainstOne
open EFXThirdMethod.Foundation EFXFourThird

theorem row_relabel_eq_three (e : Equiv.Perm Agent) (he3 : e 3 = 3)
    (i : Agent) : e i = 3 ↔ i = 3 := by
  constructor
  · intro hi
    apply e.injective
    rw [hi, he3]
  · rintro rfl
    exact he3

theorem row_relabel_peaks31 {v : Valuation} {x y : Good}
    (hp : Peaks31 v x y) (e : Equiv.Perm Agent) (he3 : e 3 = 3) :
    Peaks31 (fun i g => v (e i) g) x y := by
  intro i g
  by_cases hi : i = 3
  · subst i
    simpa [he3] using peaks31_minority hp g
  · have hei : e i ≠ 3 := fun h => hi ((row_relabel_eq_three e he3 i).mp h)
    have hpeak : ((![x,x,x,y] : Agent → Good) i) = x := by
      fin_cases i <;> simp_all
    change v (e i) g ≤ v (e i) ((![x,x,x,y] : Agent → Good) i)
    rw [hpeak]
    exact peaks31_majority hp (e i) hei g

/-- The one-sided quote change commutes with a row permutation fixing D. -/
theorem row_relabel_inflate
    (v : Valuation) (x y : Good) (e : Equiv.Perm Agent) (he3 : e 3 = 3) :
    inflate (fun i g => v (e i) g) x y =
      (fun i g => inflate v x y (e i) g) := by
  funext i g
  by_cases hi : i = 3
  · subst i
    simp [inflate, he3]
  · have hei : e i ≠ 3 := fun h => hi ((row_relabel_eq_three e he3 i).mp h)
    simp [inflate, hi, hei]

theorem row_relabel_literalEFX
    {v : Valuation} {X : Agent → Finset Good}
    (he : LiteralEFX v X) (e : Equiv.Perm Agent) :
    LiteralEFX (fun i g => v (e i) g) (fun i => X (e i)) := by
  intro i j g hg
  exact he (e i) (e j) g hg

theorem row_relabel_noComplete
    {v : Valuation} (hno : ¬ HasCompleteEFX v) (e : Equiv.Perm Agent) :
    ¬ HasCompleteEFX (fun i g => v (e i) g) :=
  fun h => hno (unpermute_rows_complete_efx e h)

/-- Every positive bare-minority counterexample has an actual physical
orientation of the exact normalized width witness. Equality of the whole
packet allocation is retained for subsequent width-reduction reruns. -/
theorem bare_roles_normalize
    {v : Valuation} {x y : Good} {X : Agent → Finset Good}
    (hxy : x ≠ y) (hpos : ∀ i g, 0 < v i g) (hp : Peaks31 v x y)
    (hc : Complete X) (he : LiteralEFX (inflate v x y) X)
    (hxd : X 3 = {x}) (hno : ¬ HasCompleteEFX v) :
    ∃ (e : Equiv.Perm Agent) (Y P Q : Finset Good),
      e 3 = 3 ∧ (fun i => X (e i)) = (![Y,P,Q,{x}] : Agent → Finset Good) ∧
      WidthWitness (fun i g => v (e i) g)
        (inflate (fun i g => v (e i) g) x y) x y Y P Q ∧
      ((P.card = 1 ∧ Q.card = 5) ∨ (P.card = 2 ∧ Q.card = 4) ∨
        (P.card = 3 ∧ Q.card = 3)) := by
  classical
  obtain ⟨a, hy, _⟩ := hc y
  have ha : a ≠ 3 := by
    intro h
    subst a
    have hyx : y = x := by simpa [hxd] using hy
    exact hxy hyx.symm
  have hycard := bare_minority_y_width_eq_two hxy hpos hp hc he hxd hy hno
  let e₀ : Equiv.Perm Agent := Equiv.swap 0 a
  have he₀3 : e₀ 3 = 3 := by
    exact Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Agent) ≠ 0) ha.symm
  let v₀ : Valuation := fun i g => v (e₀ i) g
  let X₀ : Agent → Finset Good := fun i => X (e₀ i)
  have hc₀ : Complete X₀ := custodyPermute_complete hc e₀
  have he₀ : LiteralEFX (inflate v₀ x y) X₀ := by
    change LiteralEFX (inflate (fun i g => v (e₀ i) g) x y)
      (fun i => X (e₀ i))
    rw [row_relabel_inflate v x y e₀ he₀3]
    exact row_relabel_literalEFX he e₀
  have hp₀ : Peaks31 v₀ x y := row_relabel_peaks31 hp e₀ he₀3
  have hpos₀ : ∀ i g, 0 < v₀ i g := fun i g => hpos (e₀ i) g
  have hno₀ : ¬ HasCompleteEFX v₀ := row_relabel_noComplete hno e₀
  have hD₀ : X₀ 3 = {x} := by simpa [X₀, he₀3] using hxd
  have hy₀ : y ∈ X₀ 0 := by simpa [X₀, e₀] using hy
  have hcard₀ : (X₀ 0).card = 2 := by simpa [X₀, e₀] using hycard
  have hshape₀ : X₀ = (![X₀ 0,X₀ 1,X₀ 2,{x}] : Agent → Finset Good) := by
    funext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · exact hD₀
  have hb : BareState v₀ x y (X₀ 0) (X₀ 1) (X₀ 2) := by
    refine {
      nonnegative := fun i g => (hpos₀ i g).le
      favorite := hp₀
      complete := ?_
      efx := ?_
      y_mem := hy₀
      y_card := hcard₀ }
    · rw [← hshape₀]
      exact hc₀
    · rw [← hshape₀]
      exact he₀
  have hPne : (X₀ 1).Nonempty :=
    positive_efx_nonempty31 (inflate_positive hpos₀) hc₀ he₀ 1
  have hQne : (X₀ 2).Nonempty :=
    positive_efx_nonempty31 (inflate_positive hpos₀) hc₀ he₀ 2
  obtain ⟨p, hpP, hmaxP⟩ := Finset.exists_max_image (X₀ 1)
    (fun g => value v₀ 0 ((X₀ 1).erase g)) hPne
  obtain ⟨q, hqQ, hmaxQ⟩ := Finset.exists_max_image (X₀ 2)
    (fun g => value v₀ 0 ((X₀ 2).erase g)) hQne
  by_cases horder : value v₀ 0 ((X₀ 1).erase p) ≤
      value v₀ 0 ((X₀ 2).erase q)
  · have hcapsP : HeadBound v₀ 0 (X₀ 1) (value v₀ 0 ((X₀ 2).erase q)) :=
      fun g hg => (hmaxP g hg).trans horder
    have hcapsQ : HeadBound v₀ 0 (X₀ 2) (value v₀ 0 ((X₀ 2).erase q)) :=
      fun g hg => hmaxQ g hg
    obtain ⟨hw, hwidth⟩ :=
      bare_oriented_widthWitness hb hxy hpos₀ hno₀ hqQ hcapsP hcapsQ
    exact ⟨e₀, X₀ 0, X₀ 1, X₀ 2, he₀3, hshape₀, hw, hwidth⟩
  · let τ : Equiv.Perm Agent := Equiv.swap 1 2
    have ht3 : τ 3 = 3 := by
      exact Equiv.swap_apply_of_ne_of_ne (by decide : (3 : Agent) ≠ 1)
        (by decide : (3 : Agent) ≠ 2)
    let e : Equiv.Perm Agent := τ.trans e₀
    let w : Valuation := fun i g => v (e i) g
    have he3 : e 3 = 3 := by
      change e₀ (τ 3) = 3
      rw [ht3, he₀3]
    have hswap :
        (fun i => (![X₀ 0,X₀ 1,X₀ 2,{x}] : Agent → Finset Good) (τ i)) =
          (![X₀ 0,X₀ 2,X₀ 1,{x}] : Agent → Finset Good) := by
      funext i
      fin_cases i <;> simp [τ, Equiv.swap_apply_def]
    have hshape :
        (fun i => X (e i)) = (![X₀ 0,X₀ 2,X₀ 1,{x}] : Agent → Finset Good) := by
      change (fun i => X₀ (τ i)) = _
      rw [hshape₀]
      exact hswap
    have hcw : Complete (![X₀ 0,X₀ 2,X₀ 1,{x}] : Agent → Finset Good) := by
      rw [← hshape]
      exact custodyPermute_complete hc e
    have hew : LiteralEFX (inflate w x y)
        (![X₀ 0,X₀ 2,X₀ 1,{x}] : Agent → Finset Good) := by
      rw [← hshape]
      change LiteralEFX (inflate (fun i g => v (e i) g) x y) (fun i => X (e i))
      rw [row_relabel_inflate v x y e he3]
      exact row_relabel_literalEFX he e
    have hposw : ∀ i g, 0 < w i g := fun i g => hpos (e i) g
    have hbw : BareState w x y (X₀ 0) (X₀ 2) (X₀ 1) := {
      nonnegative := fun i g => (hposw i g).le
      favorite := row_relabel_peaks31 hp e he3
      complete := hcw
      efx := hew
      y_mem := hy₀
      y_card := hcard₀ }
    have hvalue0 (S : Finset Good) : value w 0 S = value v₀ 0 S := by
      simp [value, w, v₀, e, τ, Equiv.swap_apply_def]
    have hreverse : value v₀ 0 ((X₀ 2).erase q) ≤
        value v₀ 0 ((X₀ 1).erase p) := (lt_of_not_ge horder).le
    have hcapsP : HeadBound w 0 (X₀ 2) (value w 0 ((X₀ 1).erase p)) := by
      intro g hg
      rw [hvalue0, hvalue0]
      exact (hmaxQ g hg).trans hreverse
    have hcapsQ : HeadBound w 0 (X₀ 1) (value w 0 ((X₀ 1).erase p)) := by
      intro g hg
      rw [hvalue0, hvalue0]
      exact hmaxP g hg
    obtain ⟨hw, hwidth⟩ :=
      bare_oriented_widthWitness hbw hxy hposw (row_relabel_noComplete hno e)
        hpP hcapsP hcapsQ
    exact ⟨e, X₀ 0, X₀ 2, X₀ 1, he3, hshape, hw, hwidth⟩

end Pro31ThreeAgainstOne
