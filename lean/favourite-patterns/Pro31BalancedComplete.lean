import Pro31BalancedGuards
import Pro31PadOrder
import Pro31Physical

/-!
# Complete return of the balanced 3/3 bare-custody witness

This composes the actual same-route native-pair exclusion, omitted-atom
exchange, native source triple caps, minority pad choices, reverse cut,
and final physical recut. No all-shared or 3x8 theorem is used here.
The temporary all-shared theorem belongs only to the preceding lift.

STATUS: UNCHECKED source checkpoint, Lean 4.36.0 and pinned Mathlib.
-/

namespace Pro31ThreeAgainstOne
open EFXThirdMethod.Foundation EFXFourThird
set_option maxHeartbeats 8000000
set_option maxRecDepth 3000

/-- Every normalized balanced 3/3 modified-price witness has a complete
literal-EFX return at the original prices. The proof allows all ties and
zero prices admitted by WidthWitness; every deletion remains physical. -/
theorem balanced_widthWitness_complete
    {v w : Valuation} {x y : Good} {Y P Q : Finset Good}
    (h : WidthWitness v w x y Y P Q)
    (hP : P.card = 3) (hQ : Q.card = 3) :
    HasCompleteEFX v := by
  classical
  by_contra hno
  have hyErase : (Y.erase y).card = 1 := by
    rw [Finset.card_erase_of_mem h.y_mem,h.y_card]
  obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hyErase
  have hsMem : s ∈ Y.erase y := by rw [hs]; simp
  have hys : y ≠ s := (Finset.mem_erase.mp hsMem).1.symm
  have hYeq : Y = ({y,s} : Finset Good) := by
    calc
      Y = insert y (Y.erase y) := (Finset.insert_erase h.y_mem).symm
      _ = {y,s} := by rw [hs]
  subst Y
  have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r,hr,hminR⟩ := Finset.exists_min_image Q (v 0) hne
  obtain ⟨q,hq,hminQ⟩ := Finset.exists_min_image Q (v 2) hne
  have hRA : v 0 x < value v 0 (Q.erase r) :=
    h.native_head_cheapest_A hr hminR
  have hRC : v 2 x < value v 2 (Q.erase q) :=
    h.native_head_cheapest_C hq hminQ
  have hYA : v 0 x < value v 0 ({y,s} : Finset Good) :=
    h.Y_strict_native
  have hPD : value v 3 P < v 3 y :=
    h.minority_P_strictly_deficient hno
  have hB : ∀ g ∈ ({y,s} : Finset Good) ∪ Q, v 1 g ≤ value v 1 P :=
    h.B_atom_guards hQ
  have hf : ∀ i : Agent, Favorite v i (if i = 3 then y else x) := by
    intro i
    have hh := h.favorite i
    fin_cases i <;> simpa using hh
  have hxy : x ≠ y := by
    intro he
    exact h.x_not_Y (he.symm ▸ h.y_mem)
  have hyP : y ∉ P := fun hy => Finset.disjoint_left.mp h.disjoint_YP h.y_mem hy
  have hyQ : y ∉ Q := fun hy => Finset.disjoint_left.mp h.disjoint_YQ h.y_mem hy
  have hsP : s ∉ P := fun hs => Finset.disjoint_left.mp h.disjoint_YP (by simp) hs
  have hsQ : s ∉ Q := fun hs => Finset.disjoint_left.mp h.disjoint_YQ (by simp) hs
  have hxPQ : x ∉ P ∪ Q := by simp [h.x_not_P,h.x_not_Q]
  have hyPQ : y ∉ P ∪ Q := by simp [hyP,hyQ]
  have hxs : x ≠ s := by
    intro he
    exact h.x_not_Y (by simp [he])
  have hxSPQ : x ∉ insert s P ∪ Q := by simp [hxs,h.x_not_P,h.x_not_Q]
  have hySPQ : y ∉ insert s P ∪ Q := by simp [hys,hyP,hyQ]
  have hqP : q ∉ P := fun hm => Finset.disjoint_left.mp h.disjoint_PQ hm hq
  have hxq : x ≠ q := by intro he; exact h.x_not_Q (he.symm ▸ hq)
  have hxT : x ∉ insert q P := by simp [hxq,h.x_not_P]
  have hpairQ : ∀ i : Agent, i ≠ 3 → ∀ U : Finset Good,
      U ⊆ insert q P → U.card = 2 → value v i U ≤ v i x :=
    pair_caps_after_cheapest_omission h.nonnegative x y hxy hf hno
      0 2 (by decide) (by decide) (by decide) P Q h.disjoint_PQ hxPQ hyPQ
      hQ r q hr hq hminQ hRA.le hRC.le
  have hpairR : ∀ i : Agent, i ≠ 3 → ∀ U : Finset Good,
      U ⊆ insert r P → U.card = 2 → value v i U ≤ v i x :=
    pair_caps_after_cheapest_omission h.nonnegative x y hxy hf hno
      2 0 (by decide) (by decide) (by decide) P Q h.disjoint_PQ hxPQ hyPQ
      hQ q r hq hr hminR hRC.le hRA.le
  have hpairS : ∀ i : Agent, i ≠ 3 → ∀ U : Finset Good,
      U ⊆ insert s P → U.card = 2 → value v i U ≤ v i x :=
    old_pad_pair_caps h.nonnegative x y s hxy hf hno P Q h.disjoint_PQ hsQ
      hxSPQ hySPQ hQ r q hr hq hRA.le hRC.le
  have htriple := source_triple_caps h.nonnegative x y hf hno
    ({y,s} : Finset Good) P Q h.complete h.y_card h.y_mem hP hQ
    h.y_native q hq hqP hxT hRC.le hpairQ
  have hcapA : ∀ t ∈ insert q P,
      value v 0 ((insert q P).erase t) ≤ v 0 x :=
    fun t ht => (htriple 0 (Or.inl rfl) t ht).le
  have hcapB : ∀ t ∈ insert q P,
      value v 1 ((insert q P).erase t) ≤ v 1 x :=
    fun t ht => (htriple 1 (Or.inr rfl) t ht).le
  obtain ⟨hqsD, hsrD, hqsA⟩ := minority_pad_order h.nonnegative x y s hf hno
    P Q h.complete hys hP hQ r q hr hq (hminR q hq)
    hRA hRC hPD hB hpairR hpairS hcapA
  have hrq : r ≠ q := by
    intro he
    have hh := hqsD.trans hsrD
    simpa [he] using hh
  have hqEr : q ∈ Q.erase r := Finset.mem_erase.mpr ⟨hrq.symm,hq⟩
  have hlastCard : ((Q.erase r).erase q).card = 1 := by
    rw [Finset.card_erase_of_mem hqEr,Finset.card_erase_of_mem hr,hQ]
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hlastCard
  have hzMem : z ∈ (Q.erase r).erase q := by rw [hz]; simp
  have hzq : z ≠ q := (Finset.mem_erase.mp hzMem).1
  have hzr : z ≠ r := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hzMem)).1
  have hQeq : Q = ({r,q,z} : Finset Good) := by
    calc
      Q = insert r (Q.erase r) := (Finset.insert_erase hr).symm
      _ = insert r (insert q ((Q.erase r).erase q)) := by
        rw [Finset.insert_erase hqEr]
      _ = {r,q,z} := by rw [hz]
  have hRAeq : Q.erase r = ({q,z} : Finset Good) := by
    rw [hQeq]
    simp [hrq,hrq.symm,hzr,hzr.symm]
  have hRCeq : Q.erase q = ({r,z} : Finset Good) := by
    rw [hQeq, Finset.erase_insert_of_ne hrq,
      Finset.erase_insert (Finset.notMem_singleton.mpr (Ne.symm hzq))]
  have hreceipts : PhysicalReceipts v x y s r q z P := {
    complete := by simpa [hQeq] using h.complete
    cardP := hP
    nonnegative := h.nonnegative
    favorite := h.favorite
    nativeY := hYA
    nativeRA := by simpa [hRAeq] using hRA
    nativeRC := by simpa [hRCeq] using hRC
    minorityP := hPD
    minorityOmissions := ⟨hqsD,hsrD⟩
    padAtA := hqsA
    majorityPairs := hpairQ
    triplesAtA := hcapA
    triplesAtB := hcapB
    oldBAtoms := by simpa [hQeq] using hB
  }
  exact hno (complete_of_actual_receipts hreceipts)

end Pro31ThreeAgainstOne
