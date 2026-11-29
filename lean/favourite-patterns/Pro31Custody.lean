import Pro31Basic

/-!
# Whole-packet custody permutations

These are local proof tools for the bare-minority normalization. Reassignment
moves complete physical packets; no good is dropped or duplicated. A row
whose new receipt dominates its old modified receipt inherits every literal
head comparison. Exceptional rows provide exact local head bounds.

STATUS: UNCHECKED against Lean 4.36.0 and the pinned Mathlib.
-/

namespace Pro31ThreeAgainstOne
open EFXThirdMethod.Foundation EFXFourThird

def custodyPermute (X : Agent → Finset Good) (e : Equiv.Perm Agent) :
    Agent → Finset Good := fun i => X (e i)

theorem custodyPermute_complete {X : Agent → Finset Good}
    (hc : Complete X) (e : Equiv.Perm Agent) :
    Complete (custodyPermute X e) := by
  intro g
  obtain ⟨j,hj,hu⟩ := hc g
  refine ⟨e.symm j, by simpa [custodyPermute] using hj, ?_⟩
  intro i hi
  apply e.injective
  simpa [custodyPermute] using hu (e i) hi

/-- All heads get cheaper when the sole raised quote is restored. The
receipt comparison is the only extra condition for a whole-packet move. -/
theorem custody_permute_return
    {v : Valuation} {x y : Good} (hp : Favorite v 3 y)
    {X : Agent → Finset Good}
    (hc : Complete X) (he : LiteralEFX (inflate v x y) X)
    (e : Equiv.Perm Agent)
    (hbudget : ∀ i, value (inflate v x y) i (X i) ≤
      value v i (X (e i))) : HasCompleteEFX v := by
  refine ⟨custodyPermute X e, custodyPermute_complete hc e, ?_⟩
  intro i j g hg
  exact (inflate_value_mono hp i ((X (e j)).erase g)).trans
    ((he i (e j) g hg).trans (hbudget i))

/-- Rows in exceptional are checked against their exact new receipts.
All other rows inherit the modified allocation's actual physical guards. -/
theorem custody_permute_return_except
    {v : Valuation} {x y : Good} (hp : Favorite v 3 y)
    {X : Agent → Finset Good}
    (hc : Complete X) (he : LiteralEFX (inflate v x y) X)
    (e : Equiv.Perm Agent) (exceptional : Finset Agent)
    (hbudget : ∀ i, i ∉ exceptional →
      value (inflate v x y) i (X i) ≤ value v i (X (e i)))
    (hguard : ∀ i, i ∈ exceptional → ∀ j,
      HeadBound v i (X j) (value v i (X (e i)))) :
    HasCompleteEFX v := by
  refine ⟨custodyPermute X e, custodyPermute_complete hc e, ?_⟩
  intro i j g hg
  by_cases hi : i ∈ exceptional
  · exact hguard i hi (e j) g hg
  · exact (inflate_value_mono hp i ((X (e j)).erase g)).trans
      ((he i (e j) g hg).trans (hbudget i hi))

/-- Swapping the two bare anchors returns immediately. It works for every
physical majority owner of y and tests all deletion heads of other packets. -/
theorem return_two_bare_anchors
    {v : Valuation} {x y : Good} (hp : Peaks31 v x y)
    {X : Agent → Finset Good}
    (hc : Complete X) (he : LiteralEFX (inflate v x y) X)
    {a : Agent} (ha : a ≠ 3)
    (hxa : X a = {y}) (hxd : X 3 = {x}) : HasCompleteEFX v := by
  apply custody_permute_return (peaks31_minority hp) hc he (Equiv.swap a 3)
  intro i
  by_cases hi : i = a
  · subst i
    rw [inflate_value_majority v x y a ha]
    simp only [Equiv.swap_apply_left, hxa, hxd, value, Finset.sum_singleton]
    exact peaks31_majority hp a ha y
  by_cases hid : i = 3
  · subst i
    simp [Equiv.swap_apply_right, hxa, hxd, value, inflate]
  · rw [Equiv.swap_apply_of_ne_of_ne hi hid,
      inflate_value_majority v x y i hid]

/-- Strictly positive atoms give a positive receipt on every nonempty set. -/
theorem positive_value31 {v : Valuation} (hpos : ∀ i g, 0 < v i g)
    (i : Agent) (S : Finset Good) (hS : S.Nonempty) : 0 < value v i S := by
  exact Finset.sum_pos (fun g _ => hpos i g) hS

/-- In a positive complete nine-good EFX allocation no row is empty.
This is a physical counting lemma and does not use any favorite theorem. -/
theorem positive_efx_nonempty31
    {v : Valuation} (hpos : ∀ i g, 0 < v i g)
    {X : Agent → Finset Good} (hc : Complete X) (he : LiteralEFX v X)
    (i : Agent) : (X i).Nonempty := by
  classical
  by_contra hne
  have hempty : X i = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
  have hsmall : ∀ j, (X j).card ≤ 1 := by
    intro j
    by_contra! hj
    obtain ⟨g,hg,a,ha,hga⟩ := Finset.one_lt_card.mp hj
    have hhead : ((X j).erase g).Nonempty :=
      ⟨a,Finset.mem_erase.mpr ⟨hga.symm,ha⟩⟩
    have hz := positive_value31 hpos i ((X j).erase g) hhead
    have hpay := he i j g hg
    rw [hempty,value_empty] at hpay
    exact (not_lt_of_ge hpay) hz
  have htotal := complete_card31 hc
  have h0 := hsmall 0
  have h1 := hsmall 1
  have h2 := hsmall 2
  have h3 := hsmall 3
  omega

/-- A positive bare-x modified allocation cannot put y into a packet
wider than two: a physical deletion would leave y plus a positive atom. -/
theorem bare_minority_y_width_le_two
    {v : Valuation} {x y : Good} (hxy : x ≠ y)
    (hpos : ∀ i g, 0 < v i g)
    {X : Agent → Finset Good}
    (hc : Complete X) (he : LiteralEFX (inflate v x y) X)
    (hxd : X 3 = {x}) {a : Agent} (hy : y ∈ X a) :
    (X a).card ≤ 2 := by
  classical
  have ha : a ≠ 3 := by
    intro hh
    subst a
    rw [hxd,Finset.mem_singleton] at hy
    exact hxy hy.symm
  have hx : x ∉ X a := by
    intro hx
    have hxa : x ∈ X 3 := by simp [hxd]
    exact ha (complete_unique31 hc hx hxa)
  by_contra! hcard
  have hmany : 1 < ((X a).erase y).card := by
    rw [Finset.card_erase_of_mem hy]
    omega
  obtain ⟨g,hg,z,hz,hgz⟩ := Finset.one_lt_card.mp hmany
  have hgy := (Finset.mem_erase.mp hg).1
  have hzy := (Finset.mem_erase.mp hz).1
  have hgX := Finset.mem_of_mem_erase hg
  have hzX := Finset.mem_of_mem_erase hz
  have hpair : ({y,z} : Finset Good) ⊆ (X a).erase g := by
    intro b hb
    rcases Finset.mem_insert.mp hb with hh | hh
    · subst b
      exact Finset.mem_erase.mpr ⟨hgy.symm,hy⟩
    · have hh' := Finset.mem_singleton.mp hh
      subst b
      exact Finset.mem_erase.mpr ⟨hgz.symm,hzX⟩
  have hn : Nonnegative v := fun i g => (hpos i g).le
  have hbound := value_mono31 hn 3 hpair
  have hpay := he 3 a g hgX
  have hxhead : x ∉ (X a).erase g :=
    fun hh => hx (Finset.mem_of_mem_erase hh)
  rw [inflate_value_off v x y 3 _ hxhead] at hpay
  have hold : value (inflate v x y) 3 (X 3) = v 3 y := by
    simp [hxd,value,inflate]
  rw [hold] at hpay
  have hpz := hpos 3 z
  have hsum : value v 3 ({y,z} : Finset Good) = v 3 y + v 3 z := by
    simp [value,hzy.symm]
  rw [hsum] at hbound
  linarith

/-- Failure of the original profile forces the y packet to be exactly a
pair. The strict-favorite assumption is unnecessary for this local fact. -/
theorem bare_minority_y_width_eq_two
    {v : Valuation} {x y : Good} (hxy : x ≠ y)
    (hpos : ∀ i g, 0 < v i g) (hp : Peaks31 v x y)
    {X : Agent → Finset Good}
    (hc : Complete X) (he : LiteralEFX (inflate v x y) X)
    (hxd : X 3 = {x}) {a : Agent} (hy : y ∈ X a)
    (hno : ¬ HasCompleteEFX v) : (X a).card = 2 := by
  have hle := bare_minority_y_width_le_two hxy hpos hc he hxd hy
  have hposcard : 0 < (X a).card := Finset.card_pos.mpr ⟨y,hy⟩
  have hnotone : (X a).card ≠ 1 := by
    intro hone
    obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hone
    have hyz : y = z := by simpa [hz] using hy
    have hya : X a = {y} := by simpa [← hyz] using hz
    have ha : a ≠ 3 := by
      intro hh
      subst a
      rw [hxd,Finset.mem_singleton] at hy
      exact hxy hy.symm
    exact hno (return_two_bare_anchors hp hc he ha hya hxd)
  omega

end Pro31ThreeAgainstOne
