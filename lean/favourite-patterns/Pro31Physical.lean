import Pro31Balanced

/-!
# Physical-label adapter for the balanced custody recut

Nine numerical coordinates enumerate the existing physical allocation.
The original fixed-order favorite selection is not rerun after enumeration.
Every numerical receipt premise is pulled back along the resulting bijection,
and every literal physical deletion is transported by Balanced.transport_complete.

STATUS: UNCHECKED against Lean 4.36.0 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842.
-/

namespace Pro31ThreeAgainstOne
open EFXThirdMethod.Foundation EFXFourThird

/-- Enumerate the nine actual goods in a balanced custody witness.
Completeness forces all nine coordinates to be distinct. In particular,
no additional price-based or physical tie order is chosen here. -/
theorem balanced_physical_coordinates
    (x y s r q z : Good) (P Q : Finset Good)
    (hc : Complete (![({y,s} : Finset Good), P, Q, {x}] : Agent → Finset Good))
    (hP : P.card = 3) (hQ : Q = {r,q,z}) :
    ∃ e : Equiv.Perm Good,
      e 0 = x ∧ e 1 = y ∧ e 2 = s ∧ e 3 = r ∧ e 4 = q ∧ e 5 = z ∧
      Balanced.P.map e.toEmbedding = P := by
  classical
  obtain ⟨p₀,p₁,p₂,h01,h02,h12,hPP⟩ := Finset.card_eq_three.mp hP
  let f : Good → Good := ![x,y,s,r,q,z,p₀,p₁,p₂]
  have hsurj : Function.Surjective f := by
    intro g
    obtain ⟨i, hi, _⟩ := hc g
    fin_cases i
    · change g ∈ ({y,s} : Finset Good) at hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact ⟨1, by simp [f]⟩
      · exact ⟨2, by simp [f]⟩
    · change g ∈ P at hi
      rw [hPP] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact ⟨6, by simp [f]⟩
      · exact ⟨7, by simp [f]⟩
      · exact ⟨8, by simp [f]⟩
    · change g ∈ Q at hi
      rw [hQ] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact ⟨3, by simp [f]⟩
      · exact ⟨4, by simp [f]⟩
      · exact ⟨5, by simp [f]⟩
    · change g ∈ ({x} : Finset Good) at hi
      have hg : g = x := Finset.mem_singleton.mp hi
      subst g
      exact ⟨0, by simp [f]⟩
  have himage : (Finset.univ : Finset Good).image f = Finset.univ := by
    ext g
    simp only [Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact hsurj g
  have hcard : ((Finset.univ : Finset Good).image f).card =
      (Finset.univ : Finset Good).card := by rw [himage]
  have hi := Finset.card_image_iff.mp hcard
  have hinj : Function.Injective f :=
    fun _ _ h => hi (Finset.mem_univ _) (Finset.mem_univ _) h
  let e : Equiv.Perm Good := Equiv.ofBijective f ⟨hinj, hsurj⟩
  have he : ∀ g, e g = f g := fun _ => rfl
  refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [he, f]
  · simp [he, f]
  · simp [he, f]
  · simp [he, f]
  · simp [he, f]
  · simp [he, f]
  · simp [Balanced.P, he, f, hPP]

/-- Exact physical facts required by the final custody recuts.
These are ordinary inequalities and partition facts, with no hidden
existence theorem or unproved completion callback. -/
structure PhysicalReceipts (v : Valuation)
    (x y s r q z : Good) (P : Finset Good) : Prop where
  complete : Complete (![({y,s} : Finset Good), P, {r,q,z}, {x}] : Agent → Finset Good)
  cardP : P.card = 3
  nonnegative : Nonnegative v
  favorite : ∀ i, Favorite v i ((![x,x,x,y] : Agent → Good) i)
  nativeY : v 0 x < value v 0 {y,s}
  nativeRA : v 0 x < value v 0 {q,z}
  nativeRC : v 2 x < value v 2 {r,z}
  minorityP : value v 3 P < v 3 y
  minorityOmissions : v 3 q < v 3 s ∧ v 3 s < v 3 r
  padAtA : v 0 q < v 0 s
  majorityPairs : ∀ i : Agent, i ≠ 3 → ∀ U : Finset Good,
    U ⊆ insert q P → U.card = 2 → value v i U ≤ v i x
  triplesAtA : ∀ g ∈ insert q P, value v 0 ((insert q P).erase g) ≤ v 0 x
  triplesAtB : ∀ g ∈ insert q P, value v 1 ((insert q P).erase g) ≤ v 1 x
  oldBAtoms : ∀ g ∈ ({y,s} : Finset Good) ∪ {r,q,z}, v 1 g ≤ value v 1 P

/-- The generic physical record supplies the numerical receipt record
without changing a physical favorite or omitting any deletion. -/
theorem physical_receipts_to_coordinates
    {v : Valuation} {x y s r q z : Good} {P : Finset Good}
    (h : PhysicalReceipts v x y s r q z P) :
    ∃ e : Equiv.Perm Good, Balanced.Receipts (fun i g => v i (e g)) := by
  classical
  obtain ⟨e,h0,h1,h2,h3,h4,h5,hP⟩ :=
    balanced_physical_coordinates x y s r q z P {r,q,z} h.complete h.cardP rfl
  let w : Valuation := fun i g => v i (e g)
  have hY : Balanced.Y.map e.toEmbedding = ({y,s} : Finset Good) := by
    simp [Balanced.Y, h1, h2]
  have hQ : Balanced.Q.map e.toEmbedding = ({r,q,z} : Finset Good) := by
    simp [Balanced.Q, h3, h4, h5]
  have hRA : Balanced.RA.map e.toEmbedding = ({q,z} : Finset Good) := by
    simp [Balanced.RA, h4, h5]
  have hRC : Balanced.RC.map e.toEmbedding = ({r,z} : Finset Good) := by
    simp [Balanced.RC, h3, h5]
  have hT : Balanced.T.map e.toEmbedding = insert q P := by
    change (insert (4 : Good) Balanced.P).map e.toEmbedding = insert q P
    rw [Finset.map_insert, hP]
    change insert (e 4) P = insert q P
    rw [h4]
  have hv (i : Agent) (S : Finset Good) :
      value w i S = value v i (S.map e.toEmbedding) :=
    (value_map v i e.toEmbedding S).symm
  have hfav (i : Agent) :
      e (Balanced.nativeFavorite i) = ((![x,x,x,y] : Agent → Good) i) := by
    fin_cases i <;> simp [Balanced.nativeFavorite, h0, h1]
  refine ⟨e, ?_⟩
  change Balanced.Receipts w
  constructor
  · intro i g
    exact h.nonnegative i (e g)
  · intro i g
    change v i (e g) ≤ v i (e (Balanced.nativeFavorite i))
    rw [hfav]
    exact h.favorite i (e g)
  · change v 0 (e 0) < value w 0 Balanced.Y
    rw [h0, hv, hY]
    exact h.nativeY
  · change v 0 (e 0) < value w 0 Balanced.RA
    rw [h0, hv, hRA]
    exact h.nativeRA
  · change v 2 (e 0) < value w 2 Balanced.RC
    rw [h0, hv, hRC]
    exact h.nativeRC
  · change value w 3 Balanced.P < v 3 (e 1)
    rw [hv, hP, h1]
    exact h.minorityP
  · change v 3 (e 4) < v 3 (e 2) ∧ v 3 (e 2) < v 3 (e 3)
    simpa only [h4, h2, h3] using h.minorityOmissions
  · change v 0 (e 4) < v 0 (e 2)
    simpa only [h4, h2] using h.padAtA
  · intro i hi U hU hcU
    have hsub : U.map e.toEmbedding ⊆ insert q P := by
      intro t ht
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ht
      rw [← hT]
      exact Finset.mem_map.mpr ⟨a, hU ha, rfl⟩
    have hcard : (U.map e.toEmbedding).card = 2 := by simpa using hcU
    change value w i U ≤ v i (e 0)
    rw [hv, h0]
    exact h.majorityPairs i hi _ hsub hcard
  · intro g hg
    have hmem : e g ∈ insert q P := by
      rw [← hT]
      exact Finset.mem_map.mpr ⟨g, hg, rfl⟩
    change value w 0 (Balanced.T.erase g) ≤ v 0 (e 0)
    rw [hv, h0, ← erase_map, hT]
    exact h.triplesAtA (e g) hmem
  · intro g hg
    have hmem : e g ∈ insert q P := by
      rw [← hT]
      exact Finset.mem_map.mpr ⟨g, hg, rfl⟩
    change value w 1 (Balanced.T.erase g) ≤ v 1 (e 0)
    rw [hv, h0, ← erase_map, hT]
    exact h.triplesAtB (e g) hmem
  · intro g hg
    have hmem : e g ∈ ({y,s} : Finset Good) ∪ {r,q,z} := by
      rcases Finset.mem_union.mp hg with hgY | hgQ
      · apply Finset.mem_union_left
        rw [← hY]
        exact Finset.mem_map.mpr ⟨g, hgY, rfl⟩
      · apply Finset.mem_union_right
        rw [← hQ]
        exact Finset.mem_map.mpr ⟨g, hgQ, rfl⟩
    change v 1 (e g) ≤ value w 1 Balanced.P
    rw [hv, hP]
    exact h.oldBAtoms (e g) hmem

/-- Complete original-label EFX from the final balanced custody facts. -/
theorem complete_of_actual_receipts
    {v : Valuation} {x y s r q z : Good} {P : Finset Good}
    (h : PhysicalReceipts v x y s r q z P) : HasCompleteEFX v := by
  obtain ⟨e, he⟩ := physical_receipts_to_coordinates h
  exact Balanced.complete_of_physical_receipts e he

end Pro31ThreeAgainstOne
