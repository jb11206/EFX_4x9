import Pro22TwoClans.ScalarMaximum

/-!
# Actual native labels on paths into a bare scalar packet

These are original-price consequences of the pinned two-clan source
arguments.  Strictness is used only for the selected physical native
labels, as supplied after the checkpoint's native-only perturbation.

                                                
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

/-- With rows 0 and 1 unenvied sources, an actual old path from 0 to 3
can only be direct or pass through row 2.  This is a four-row physical
graph fact, with no assertion about a hypothetical infinite walk. -/
theorem two_source_reach_three
    (E : Agent → Agent → Prop)
    (hzero : ∀ i, ¬ E i 0) (hone : ∀ i, ¬ E i 1)
    (htwo : ¬ E 2 2) (hreach : Relation.ReflTransGen E 0 3) :
    E 0 3 ∨ (E 0 2 ∧ E 2 3) := by
  have invariant (i : Agent) (hr : Relation.ReflTransGen E 0 i) :
      (E 0 3 ∨ (E 0 2 ∧ E 2 3)) ∨ i = 0 ∨ (i = 2 ∧ E 0 2) := by
    induction hr with
    | refl => exact Or.inr (Or.inl rfl)
    | @tail j k _ hjk ih =>
      rcases ih with hdone | hj | ⟨hj,h02⟩
      · exact Or.inl hdone
      · subst j
        fin_cases k
        · exact False.elim (hzero 0 hjk)
        · exact False.elim (hone 0 hjk)
        · exact Or.inr (Or.inr ⟨rfl,hjk⟩)
        · exact Or.inl (Or.inl hjk)
      · subst j
        fin_cases k
        · exact False.elim (hzero 2 hjk)
        · exact False.elim (hone 2 hjk)
        · exact False.elim (htwo hjk)
        · exact Or.inl (Or.inr ⟨h02,hjk⟩)
  rcases invariant 3 hreach with h | h | ⟨h,_⟩
  · exact h
  · exact False.elim (by simpa using h)
  · exact False.elim (by simpa using h)

theorem two_source_reach_two
    (E : Agent → Agent → Prop)
    (hzero : ∀ i, ¬ E i 0) (hone : ∀ i, ¬ E i 1)
    (hthree : ¬ E 3 3) (hreach : Relation.ReflTransGen E 0 2) :
    E 0 2 ∨ (E 0 3 ∧ E 3 2) := by
  have invariant (i : Agent) (hr : Relation.ReflTransGen E 0 i) :
      (E 0 2 ∨ (E 0 3 ∧ E 3 2)) ∨ i = 0 ∨ (i = 3 ∧ E 0 3) := by
    induction hr with
    | refl => exact Or.inr (Or.inl rfl)
    | @tail j k _ hjk ih =>
      rcases ih with hdone | hj | ⟨hj,h03⟩
      · exact Or.inl hdone
      · subst j
        fin_cases k
        · exact False.elim (hzero 0 hjk)
        · exact False.elim (hone 0 hjk)
        · exact Or.inl (Or.inl hjk)
        · exact Or.inr (Or.inr ⟨rfl,hjk⟩)
      · subst j
        fin_cases k
        · exact False.elim (hzero 3 hjk)
        · exact False.elim (hone 3 hjk)
        · exact Or.inl (Or.inr ⟨h03,hjk⟩)
        · exact False.elim (hthree hjk)
  rcases invariant 2 hreach with h | h | ⟨h,_⟩
  · exact h
  · exact False.elim (by simpa using h)
  · exact False.elim (by simpa using h)

theorem no_three_rows_of_two_member_native
    (native : Agent → Good) (G : Good)
    (hcard : ((Finset.univ : Finset Agent).filter (fun i => native i = G)).card = 2)
    (i j k : Agent) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : native i = G) (hj : native j = G) (hk : native k = G) : False := by
  let T : Finset Agent := {i,j,k}
  have hT : T.card = 3 := by simp [T,hij,hik,hjk]
  have hsub : T ⊆ (Finset.univ : Finset Agent).filter (fun a => native a = G) := by
    intro a ha
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl <;> simp [hi,hj,hk]
  have hle := Finset.card_le_card hsub
  rw [hT,hcard] at hle
  omega

theorem two_clan_equal_away_from_native
    (native : Agent → Good) (a b G : Good)
    (hchoice : ∀ i, native i = a ∨ native i = b)
    (hG : G = a ∨ G = b) (i j : Agent)
    (hi : native i ≠ G) (hj : native j ≠ G) : native i = native j := by
  rcases hG with rfl | rfl
  · have hib : native i = b := (hchoice i).resolve_left hi
    have hjb : native j = b := (hchoice j).resolve_left hj
    exact hib.trans hjb.symm
  · have hia : native i = a := (hchoice i).resolve_right hi
    have hja : native j = a := (hchoice j).resolve_right hj
    exact hia.trans hja.symm

/-- A row whose old receipt buys all active raw cores and is no larger
than bare G must have physical strict native G. -/
theorem native_eq_bare_of_active_budgets
    (v : Valuation) (native : Agent → Good) (C D F G : Good)
    (X : Agent → Finset Good) (i : Agent)
    (hstrict : ∀ g, g ≠ native i → v i g < v i (native i))
    (hcore : native i ∈ ({C,D,F,G} : Finset Good))
    (hbudget : ∀ c ∈ ({C,D,F} : Finset Good), v i c ≤ value v i (X i))
    (hbare : value v i (X i) ≤ v i G) : native i = G := by
  by_contra hne
  have hm : native i ∈ ({C,D,F} : Finset Good) := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hcore ⊢
    rcases hcore with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact False.elim (hne h)
  have hh := hstrict G (fun he => hne he.symm)
  exact (not_lt_of_ge ((hbudget (native i) hm).trans hbare)) hh

/-- The three padded old physical cores expose their actual raw prices
after cash cancellation.  No source assumption is needed for this fact. -/
theorem opposite_old_active_budgets
    (v : Valuation) (hn : Nonnegative v) (z : Agent → ℝ)
    (C D F G x y t p : Good) (X : Agent → Finset Good)
    (hXshape : X = ![{C,x,y},{D,t},{F,p},{G}])
    (hX : oneCore {C,D,F,G} X)
    (hE : LiteralEFX (coreShift v {C,D,F,G} z) X)
    (hx : x ∉ ({C,D,F,G} : Finset Good))
    (ht : t ∉ ({C,D,F,G} : Finset Good))
    (hp : p ∉ ({C,D,F,G} : Finset Good)) :
    ∀ i c, c ∈ ({C,D,F} : Finset Good) → v i c ≤ value v i (X i) := by
  have hCx : C ≠ x := fun he => hx (by simp [← he])
  have hDt : D ≠ t := fun he => ht (by simp [← he])
  have hFp : F ≠ p := fun he => hp (by simp [← he])
  have hCpad : X 0 ≠ {C} := by
    intro he
    have hxX : x ∈ X 0 := by simp [hXshape]
    rw [he] at hxX
    exact hCx (Finset.mem_singleton.mp hxX).symm
  have hDpad : X 1 ≠ {D} := by
    intro he
    have htX : t ∈ X 1 := by simp [hXshape]
    rw [he] at htX
    exact hDt (Finset.mem_singleton.mp htX).symm
  have hFpad : X 2 ≠ {F} := by
    intro he
    have hpX : p ∈ X 2 := by simp [hXshape]
    rw [he] at hpX
    exact hFp (Finset.mem_singleton.mp hpX).symm
  intro i c hc
  simp only [Finset.mem_insert,Finset.mem_singleton] at hc
  rcases hc with hc | hc | hc
  · subst c
    exact coreShift_padded_core_paid v hn {C,D,F,G} z X hX hE i 0 C
      (by simp) (by simp [hXshape]) hCpad
  · subst c
    exact coreShift_padded_core_paid v hn {C,D,F,G} z X hX hE i 1 D
      (by simp) (by simp [hXshape]) hDpad
  · subst c
    exact coreShift_padded_core_paid v hn {C,D,F,G} z X hX hE i 2 F
      (by simp) (by simp [hXshape]) hFpad

/-- Exact two-clan classification in the bare-hard-debtor geometry.

For a direct S-to-J old path, S and J are the G clan and the frozen I
pair reaches the other native k.  For S-to-I-to-J, I and J are the G
clan and S receives that same physical F+p pair above its k floor.
This proves the native-price data used by the bare opposite-root trial.
-/
theorem bare_opposite_path_native_geometry
    (v : Valuation) (native : Agent → Good) (a b : Good) (hab : a ≠ b)
    (hchoice : ∀ i, native i = a ∨ native i = b)
    (hcardA : ((Finset.univ : Finset Agent).filter (fun i => native i = a)).card = 2)
    (hcardB : ((Finset.univ : Finset Agent).filter (fun i => native i = b)).card = 2)
    (hstrict : ∀ i g, g ≠ native i → v i g < v i (native i))
    (C D F G x y t p : Good) (X : Agent → Finset Good)
    (hXshape : X = ![{C,x,y},{D,t},{F,p},{G}])
    (hcore : ∀ i, native i ∈ ({C,D,F,G} : Finset Good))
    (hbudget : ∀ i c, c ∈ ({C,D,F} : Finset Good) → v i c ≤ value v i (X i))
    (hpath : value v 0 (X 0) < v 0 G ∨
      (value v 0 (X 0) < value v 0 ({F,p} : Finset Good) ∧ value v 2 (X 2) < v 2 G)) :
    ∃ k, (k = C ∨ k = D ∨ k = F) ∧ native 1 = k ∧ native 3 = G ∧
      ((value v 0 (X 0) < v 0 G ∧ native 0 = G ∧ native 2 = k ∧
          v 2 k ≤ value v 2 ({F,p} : Finset Good)) ∨
       (value v 0 (X 0) < value v 0 ({F,p} : Finset Good) ∧ value v 2 (X 2) < v 2 G ∧
          native 0 = k ∧ native 2 = G ∧ v 0 k ≤ value v 0 ({F,p} : Finset Good))) := by
  have hJ : native 3 = G := native_eq_bare_of_active_budgets v native C D F G X 3
    (hstrict 3) (hcore 3) (hbudget 3) (by simp [hXshape,value])
  have hG : G = a ∨ G = b := by simpa [hJ] using hchoice 3
  have hcardG : ((Finset.univ : Finset Agent).filter (fun i => native i = G)).card = 2 := by
    rcases hG with rfl | rfl
    · exact hcardA
    · exact hcardB
  have active (i : Agent) (hi : native i ≠ G) : native i = C ∨ native i = D ∨ native i = F := by
    have hh := hcore i
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with hh | hh | hh | hh
    · exact Or.inl hh
    · exact Or.inr (Or.inl hh)
    · exact Or.inr (Or.inr hh)
    · exact False.elim (hi hh)
  have activeMem (i : Agent) (hi : native i ≠ G) : native i ∈ ({C,D,F} : Finset Good) := by
    simpa only [Finset.mem_insert,Finset.mem_singleton] using active i hi
  rcases hpath with hdirect | hchain
  · have hS : native 0 = G := native_eq_bare_of_active_budgets v native C D F G X 0
      (hstrict 0) (hcore 0) (hbudget 0) hdirect.le
    have hT : native 1 ≠ G := by
      intro he
      exact no_three_rows_of_two_member_native native G hcardG 0 1 3
        (by decide) (by decide) (by decide) hS he hJ
    have hI : native 2 ≠ G := by
      intro he
      exact no_three_rows_of_two_member_native native G hcardG 0 2 3
        (by decide) (by decide) (by decide) hS he hJ
    have hTI := two_clan_equal_away_from_native native a b G hchoice hG 1 2 hT hI
    refine ⟨native 1,active 1 hT,rfl,hJ,Or.inl ⟨hdirect,hS,hTI.symm,?_⟩⟩
    have hh := hbudget 2 (native 2) (activeMem 2 hI)
    simpa [hXshape,← hTI] using hh
  · have hI : native 2 = G := native_eq_bare_of_active_budgets v native C D F G X 2
      (hstrict 2) (hcore 2) (hbudget 2) hchain.2.le
    have hT : native 1 ≠ G := by
      intro he
      exact no_three_rows_of_two_member_native native G hcardG 1 2 3
        (by decide) (by decide) (by decide) he hI hJ
    have hS : native 0 ≠ G := by
      intro he
      exact no_three_rows_of_two_member_native native G hcardG 0 2 3
        (by decide) (by decide) (by decide) he hI hJ
    have hST := two_clan_equal_away_from_native native a b G hchoice hG 0 1 hS hT
    refine ⟨native 1,active 1 hT,rfl,hJ,Or.inr ⟨hchain.1,hchain.2,hST,hI,?_⟩⟩
    have hh := (hbudget 0 (native 0) (activeMem 0 hS)).trans hchain.1.le
    simpa [hST] using hh

/-- In the marked hard-debtor residual, the actual T-to-bare-J arrow
identifies T and J as the G clan.  S and I share the other actual native
k, and I's old physical F+p pair already reaches k. -/
theorem marked_direct_native_geometry
    (v : Valuation) (native : Agent → Good) (a b : Good)
    (hchoice : ∀ i, native i = a ∨ native i = b)
    (hcardA : ((Finset.univ : Finset Agent).filter (fun i => native i = a)).card = 2)
    (hcardB : ((Finset.univ : Finset Agent).filter (fun i => native i = b)).card = 2)
    (hstrict : ∀ i g, g ≠ native i → v i g < v i (native i))
    (C D F G x y t p : Good) (X : Agent → Finset Good)
    (hXshape : X = ![{C,x,y},{D,t},{F,p},{G}])
    (hcore : ∀ i, native i ∈ ({C,D,F,G} : Finset Good))
    (hbudget : ∀ i c, c ∈ ({C,D,F} : Finset Good) → v i c ≤ value v i (X i))
    (hTarrow : value v 1 (X 1) < v 1 G) :
    ∃ k, (k = C ∨ k = D ∨ k = F) ∧ k ≠ G ∧ native 0 = k ∧ native 2 = k ∧
      native 1 = G ∧ native 3 = G ∧ v 2 k ≤ value v 2 ({F,p} : Finset Good) := by
  have hJ : native 3 = G := native_eq_bare_of_active_budgets v native C D F G X 3
    (hstrict 3) (hcore 3) (hbudget 3) (by simp [hXshape,value])
  have hT : native 1 = G := native_eq_bare_of_active_budgets v native C D F G X 1
    (hstrict 1) (hcore 1) (hbudget 1) hTarrow.le
  have hG : G = a ∨ G = b := by simpa [hJ] using hchoice 3
  have hcardG : ((Finset.univ : Finset Agent).filter (fun i => native i = G)).card = 2 := by
    rcases hG with rfl | rfl
    · exact hcardA
    · exact hcardB
  have hS : native 0 ≠ G := by
    intro he
    exact no_three_rows_of_two_member_native native G hcardG 0 1 3
      (by decide) (by decide) (by decide) he hT hJ
  have hI : native 2 ≠ G := by
    intro he
    exact no_three_rows_of_two_member_native native G hcardG 1 2 3
      (by decide) (by decide) (by decide) hT he hJ
  have hSI := two_clan_equal_away_from_native native a b G hchoice hG 0 2 hS hI
  have hk : native 0 = C ∨ native 0 = D ∨ native 0 = F := by
    have hh := hcore 0
    simp only [Finset.mem_insert,Finset.mem_singleton] at hh
    rcases hh with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact False.elim (hS h)
  refine ⟨native 0,hk,hS,rfl,hSI.symm,hT,hJ,?_⟩
  have hm : native 2 ∈ ({C,D,F} : Finset Good) := by
    rw [← hSI]
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hk
  simpa [hXshape,← hSI] using hbudget 2 (native 2) hm

end Pro22TwoClans
