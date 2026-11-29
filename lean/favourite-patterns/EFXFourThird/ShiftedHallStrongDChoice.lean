import EFXFourThird.ShiftedHallStrongPure

/-! Physical full-stock and fixed-spectator literal choices for the
final strong-gap D refusal. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem shifted_hall_strong_D_permute
    {X Y : Agent → Finset Good} (h : Complete X) (perm : Equiv.Perm Agent)
    (eq : ∀ i, Y i = X (perm i)) : Complete Y := by
  intro g
  obtain ⟨i,hi,hu⟩ := h g
  refine ⟨perm.symm i,by change g ∈ Y (perm.symm i); rw [eq,perm.apply_symm_apply]; exact hi,?_⟩
  intro j hj
  apply perm.injective
  rw [perm.apply_symm_apply]
  change g ∈ Y j at hj
  rw [eq] at hj
  exact hu (perm j) hj

set_option maxHeartbeats 2000000 in
/-- B whole-chooses between U and Z, while D has both literal scalar
inequalities. A:x and the fixed small C receipt have their actual guards. -/
theorem shifted_hall_strong_D_fixed_choice
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    (U Y Z : Finset Good)
    (stock0 : Complete (![{x},Y,U,Z] : Agent → Finset Good))
    (yCard : Y.card ≤ 2)
    (cFloor : v 2 y ≤ value v 2 Y)
    (cAtomsB : ∀ t ∈ Y, v 1 t ≤ v 1 y)
    (aU : ∀ t ∈ U, value v 0 (U.erase t) ≤ v 0 x)
    (aZ : ∀ t ∈ Z, value v 0 (Z.erase t) ≤ v 0 x)
    (cU : ∀ t ∈ U, value v 2 (U.erase t) ≤ value v 2 Y)
    (cZ : ∀ t ∈ Z, value v 2 (Z.erase t) ≤ value v 2 Y)
    (dPaysU : ∀ t ∈ U, value v 3 (U.erase t) ≤ value v 3 Z)
    (dPaysZ : ∀ t ∈ Z, value v 3 (Z.erase t) ≤ value v 3 U)
    (dUF : v 3 z ≤ value v 3 U) (dZF : v 3 z ≤ value v 3 Z)
    (floorB : v 1 y ≤ value v 1 U ∨ v 1 y ≤ value v 1 Z) :
    HasCompleteEFX v := by
  have finish (B D : Finset Good)
      (side : (B = U ∧ D = Z) ∨ (B = Z ∧ D = U))
      (bf : v 1 y ≤ value v 1 B) (pref : value v 1 D ≤ value v 1 B) : HasCompleteEFX v := by
    let X : Agent → Finset Good := ![{x},B,Y,D]
    have permute (perm : Equiv.Perm Agent)
        (eq : ∀ j, X j = (![({x} : Finset Good),Y,U,Z] : Agent → Finset Good) (perm j)) :
        Complete X := by
      intro g
      obtain ⟨i,hi,hu⟩ := stock0 g
      refine ⟨perm.symm i,by change g ∈ X (perm.symm i); rw [eq,perm.apply_symm_apply]; exact hi,?_⟩
      intro j hj
      apply perm.injective
      rw [perm.apply_symm_apply]
      change g ∈ X j at hj
      rw [eq] at hj
      exact hu (perm j) hj
    have complete : Complete X := by
      rcases side with e | e
      · let perm := Equiv.swap (1 : Agent) 2
        refine permute perm ?_
        intro j
        fin_cases j
        · rfl
        · change B = U; exact e.1
        · rfl
        · change D = Z; exact e.2
      · let perm := (Equiv.swap (1 : Agent) 2).trans (Equiv.swap (2 : Agent) 3)
        refine permute perm ?_
        intro j
        fin_cases j
        · rfl
        · change B = Z; exact e.1
        · rfl
        · change D = U; exact e.2
    have aBudget (S : Finset Good) (ss : S = B ∨ S = D) :
        ∀ t ∈ S, value v 0 (S.erase t) ≤ v 0 x := by
      rcases side with e | e <;> rcases ss with ss | ss
      · rw [ss,e.1]; exact aU
      · rw [ss,e.2]; exact aZ
      · rw [ss,e.1]; exact aZ
      · rw [ss,e.2]; exact aU
    have cBudget (S : Finset Good) (ss : S = B ∨ S = D) :
        ∀ t ∈ S, value v 2 (S.erase t) ≤ value v 2 Y := by
      rcases side with e | e <;> rcases ss with ss | ss
      · rw [ss,e.1]; exact cU
      · rw [ss,e.2]; exact cZ
      · rw [ss,e.1]; exact cZ
      · rw [ss,e.2]; exact cU
    have dPay : ∀ t ∈ B, value v 3 (B.erase t) ≤ value v 3 D := by
      rcases side with e | e
      · rw [e.1,e.2]; exact dPaysU
      · rw [e.1,e.2]; exact dPaysZ
    have dFloor : v 3 z ≤ value v 3 D := by
      rcases side with e | e
      · rw [e.2]; exact dZF
      · rw [e.2]; exact dUF
    refine ⟨X,complete,?_⟩
    intro i j g hg
    fin_cases j
    · have he : g = x := by simpa [X] using hg
      subst g
      simpa [X,value] using value_nonnegative v ctx.nonnegative i (X i)
    · change g ∈ B at hg
      fin_cases i
      · simpa [X,value] using aBudget B (Or.inl rfl) g hg
      · exact value_erase_le v ctx.nonnegative 1 B g hg
      · exact cBudget B (Or.inl rfl) g hg
      · exact dPay g hg
    · change g ∈ Y at hg
      fin_cases i
      · simpa [X,value] using small_bundle_head_le_favorite v ctx.nonnegative 0 x (ctx.favorites 0) Y yCard g hg
      · refine literal_small_packet_head_from_atom_caps ctx.nonnegative 1 Y _ yCard
          (value_nonnegative v ctx.nonnegative 1 B) ?_ g hg
        exact fun t ht => (cAtomsB t ht).trans bf
      · exact value_erase_le v ctx.nonnegative 2 Y g hg
      · exact (small_bundle_head_le_favorite v ctx.nonnegative 3 z (ctx.favorites 3) Y yCard g hg).trans dFloor
    · change g ∈ D at hg
      fin_cases i
      · simpa [X,value] using aBudget D (Or.inr rfl) g hg
      · exact (value_erase_le v ctx.nonnegative 1 D g hg).trans pref
      · exact cBudget D (Or.inr rfl) g hg
      · exact value_erase_le v ctx.nonnegative 3 D g hg
  rcases le_total (value v 1 U) (value v 1 Z) with eq | eq
  · apply finish Z U (Or.inr ⟨rfl,rfl⟩) _ eq
    rcases floorB with f | f
    · exact f.trans eq
    · exact f
  · apply finish U Z (Or.inl ⟨rfl,rfl⟩) _ eq
    rcases floorB with f | f
    · exact f
    · exact f.trans eq

/-- Three fixed small receipts and a checked wide D receipt. -/
theorem shifted_hall_strong_D_finish_one_wide
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    (A B C D : Finset Good)
    (stock : Complete (![A,B,C,D] : Agent → Finset Good))
    (as : A.card ≤ 2) (bs : B.card ≤ 2) (cs : C.card ≤ 2)
    (af : v 0 x ≤ value v 0 A) (bf : v 1 x ≤ value v 1 B)
    (cf : v 2 y ≤ value v 2 C) (df : v 3 z ≤ value v 3 D)
    (ad : ∀ t ∈ D, value v 0 (D.erase t) ≤ value v 0 A)
    (bd : ∀ t ∈ D, value v 1 (D.erase t) ≤ value v 1 B)
    (cd : ∀ t ∈ D, value v 2 (D.erase t) ≤ value v 2 C) :
    HasCompleteEFX v := by
  let X : Agent → Finset Good := ![A,B,C,D]
  have floor (i : Agent) : v i (threeAnchors x y z i) ≤ value v i (X i) := by
    fin_cases i
    · exact af
    · exact bf
    · exact cf
    · exact df
  refine ⟨X,stock,?_⟩
  intro i j t ht
  fin_cases j
  · exact (small_bundle_head_le_favorite v ctx.nonnegative i _ (ctx.favorites i) A as t ht).trans (floor i)
  · exact (small_bundle_head_le_favorite v ctx.nonnegative i _ (ctx.favorites i) B bs t ht).trans (floor i)
  · exact (small_bundle_head_le_favorite v ctx.nonnegative i _ (ctx.favorites i) C cs t ht).trans (floor i)
  · change t ∈ D at ht
    fin_cases i
    · exact ad t ht
    · exact bd t ht
    · exact cd t ht
    · exact value_erase_le v ctx.nonnegative 3 D t ht

/-- A and C frozen on checked guards; the active B and D roles stay in
this specified ownership, with their actual cross-head comparisons. -/
theorem shifted_hall_strong_D_fixed_owners
    {v : Valuation} {x y z : Good} (ctx : OrientedThreeAnchors v x y z)
    (U Y Z : Finset Good)
    (stock : Complete (![{x},U,Y,Z] : Agent → Finset Good))
    (yc : Y.card ≤ 2) (bf : v 1 y ≤ value v 1 U)
    (cf : v 2 y ≤ value v 2 Y) (df : v 3 z ≤ value v 3 Z)
    (atomB : ∀ g ∈ Y, v 1 g ≤ v 1 y)
    (aU : ∀ t ∈ U, value v 0 (U.erase t) ≤ v 0 x)
    (aZ : ∀ t ∈ Z, value v 0 (Z.erase t) ≤ v 0 x)
    (cU : ∀ t ∈ U, value v 2 (U.erase t) ≤ value v 2 Y)
    (cZ : ∀ t ∈ Z, value v 2 (Z.erase t) ≤ value v 2 Y)
    (dU : ∀ t ∈ U, value v 3 (U.erase t) ≤ value v 3 Z)
    (bZ : ∀ t ∈ Z, value v 1 (Z.erase t) ≤ value v 1 U) :
    HasCompleteEFX v := by
  let X : Agent → Finset Good := ![{x},U,Y,Z]
  refine ⟨X,stock,?_⟩
  intro i j t ht
  fin_cases j
  · have he : t = x := by simpa [X] using ht
    subst t
    simpa [X,value] using value_nonnegative v ctx.nonnegative i (X i)
  · change t ∈ U at ht
    fin_cases i
    · simpa [X,value] using aU t ht
    · exact value_erase_le v ctx.nonnegative 1 U t ht
    · exact cU t ht
    · exact dU t ht
  · change t ∈ Y at ht
    fin_cases i
    · simpa [X,value] using small_bundle_head_le_favorite v ctx.nonnegative 0 x (ctx.favorites 0) Y yc t ht
    · exact literal_small_packet_head_from_atom_caps ctx.nonnegative 1 Y _ yc
        (value_nonnegative v ctx.nonnegative 1 U) (fun g hg => (atomB g hg).trans bf) t ht
    · exact value_erase_le v ctx.nonnegative 2 Y t ht
    · exact (small_bundle_head_le_favorite v ctx.nonnegative 3 z (ctx.favorites 3) Y yc t ht).trans df
  · change t ∈ Z at ht
    fin_cases i
    · simpa [X,value] using aZ t ht
    · exact bZ t ht
    · exact cZ t ht
    · exact value_erase_le v ctx.nonnegative 3 Z t ht

end EFXFourThird
