import Pro22TwoClans.PureRecuts

/-!
Scalar cuts with two fixed physical bases kept apart.
The finite selector maximizes the poorer whole, then its physical cardinality;
this handles an outside label of value zero without a positivity assumption.
UNCHECKED pending replay with the pinned Lean 4.36.0 and Mathlib.
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

def SeparatedBases (h e : Good) (A B : Finset Good) : Prop :=
  (h ∈ A ∧ e ∈ B) ∨ (e ∈ A ∧ h ∈ B)

theorem SeparatedBases.symm {h e : Good} {A B : Finset Good}
    (hs : SeparatedBases h e A B) : SeparatedBases h e B A := by
  rcases hs with ⟨hh,he⟩ | ⟨he,hh⟩
  · exact Or.inr ⟨he,hh⟩
  · exact Or.inl ⟨hh,he⟩

theorem SeparatedBases.transfer {h e t : Good} {A B : Finset Good}
    (hs : SeparatedBases h e A B) (hth : t ≠ h) (hte : t ≠ e) :
    SeparatedBases h e (insert t A) (B.erase t) := by
  rcases hs with ⟨hh,he⟩ | ⟨he,hh⟩
  · exact Or.inl ⟨Finset.mem_insert_of_mem hh,
      Finset.mem_erase.mpr ⟨hte.symm,he⟩⟩
  · exact Or.inr ⟨Finset.mem_insert_of_mem he,
      Finset.mem_erase.mpr ⟨hth.symm,hh⟩⟩

/-- The pinned max-min / cardinality scalar selector with the sole additional
constraint that the two physical bases stay in different packets.
The base-deletion premise is an explicit price cap, not a completion oracle. -/
theorem exists_scalar_cut_with_separated_bases
    {v : Valuation} (hn : Nonnegative v) (i : Agent)
    (S : Finset Good) (h e : Good) (k : ℕ) (q : ℝ)
    (capSmall : ∀ T : Finset Good, T ⊆ S → T.card ≤ k →
      ∀ t ∈ T, value v i (T.erase t) ≤ q)
    (capBase : ∀ A B : Finset Good, ScalarStock S A B →
      SeparatedBases h e A B → k ≤ A.card → k ≤ B.card →
      ∀ b ∈ B, (b = h ∨ b = e) → value v i (B.erase b) ≤ q)
    (starting : ∃ A B : Finset Good, ScalarStock S A B ∧
      SeparatedBases h e A B ∧ k ≤ A.card ∧ k ≤ B.card ∧
      q ≤ value v i A ∧ q ≤ value v i B) :
    ∃ A B : Finset Good, ScalarStock S A B ∧ SeparatedBases h e A B ∧
      k ≤ A.card ∧ k ≤ B.card ∧ q ≤ value v i A ∧ q ≤ value v i B ∧
      ScalarIsEFX v i A B := by
  classical
  let D := Finset Good × Finset Good
  let : Fintype D := Fintype.ofFinite D
  let eligible (P : D) := ScalarStock S P.1 P.2 ∧
    SeparatedBases h e P.1 P.2 ∧ k ≤ P.1.card ∧ k ≤ P.2.card ∧
    q ≤ value v i P.1 ∧ value v i P.1 ≤ value v i P.2
  let E := (Finset.univ : Finset D).filter eligible
  have hE : ∀ P : D, P ∈ E ↔ eligible P := by
    intro P
    simp [E]
  have hEn : E.Nonempty := by
    obtain ⟨A,B,hAB,hsep,hA,hB,hfloorA,hfloorB⟩ := starting
    rcases le_total (value v i A) (value v i B) with hle | hle
    · exact ⟨(A,B),(hE _).mpr ⟨hAB,hsep,hA,hB,hfloorA,hle⟩⟩
    · exact ⟨(B,A),(hE _).mpr ⟨hAB.symm,hsep.symm,hB,hA,hfloorB,hle⟩⟩
  obtain ⟨P0,hP0,hfirst⟩ := Finset.exists_max_image E
    (fun P => value v i P.1) hEn
  let E1 := E.filter (fun P => value v i P.1 = value v i P0.1)
  have hE1 : E1.Nonempty := ⟨P0,by simp [E1,hP0]⟩
  obtain ⟨P,hP,hcard⟩ := Finset.exists_max_image E1 (fun Q => Q.1.card) hE1
  have hPm : P ∈ E ∧ value v i P.1 = value v i P0.1 := Finset.mem_filter.mp hP
  let A := P.1
  let B := P.2
  obtain ⟨hab,hsep,ha,hb,hfa,hle⟩ := (hE P).mp hPm.1
  have value_max (X Y : Finset Good) (hel : eligible (X,Y)) :
      value v i X ≤ value v i A := by
    calc
      value v i X ≤ value v i P0.1 := hfirst (X,Y) ((hE _).mpr hel)
      _ = value v i A := hPm.2.symm
  have card_max (X Y : Finset Good) (hel : eligible (X,Y))
      (heq : value v i X = value v i A) : X.card ≤ A.card := by
    have hhit : (X,Y) ∈ E1 :=
      Finset.mem_filter.mpr ⟨(hE _).mpr hel,heq.trans hPm.2⟩
    exact hcard (X,Y) hhit
  refine ⟨A,B,hab,hsep,ha,hb,hfa,hfa.trans hle,?_,?_⟩
  · intro a haA
    exact (value_erase_le v hn i A a haA).trans hle
  · intro b hbB
    by_contra! hdebt
    have b_absent : b ∉ A := Finset.disjoint_left.mp hab.disjoint.symm hbB
    have bh : b ≠ h := by
      intro heq
      exact (not_lt_of_ge ((capBase A B hab hsep ha hb b hbB (Or.inl heq)).trans hfa)) hdebt
    have be : b ≠ e := by
      intro heq
      exact (not_lt_of_ge ((capBase A B hab hsep ha hb b hbB (Or.inr heq)).trans hfa)) hdebt
    have hdonor : k ≤ (B.erase b).card := by
      rw [Finset.card_erase_of_mem hbB]
      by_contra! hl
      have hsmall : B.card ≤ k := by omega
      exact (not_lt_of_ge ((capSmall B hab.right_subset hsmall b hbB).trans hfa)) hdebt
    let X := insert b A
    let Y := B.erase b
    have hxy : ScalarStock S X Y := hab.transfer hbB
    have hsxy : SeparatedBases h e X Y := hsep.transfer bh be
    have hXcard : X.card = A.card + 1 := Finset.card_insert_of_notMem b_absent
    have hXbig : k ≤ X.card := by
      have hAcard : k ≤ A.card := ha
      omega
    have hXvalue : value v i X = v i b + value v i A := value_insert v i b A b_absent
    have hAweak : value v i A ≤ value v i X := by linarith [hn i b]
    rcases le_total (value v i X) (value v i Y) with ht | ht
    · have hel : eligible (X,Y) := ⟨hxy,hsxy,hXbig,hdonor,hfa.trans hAweak,ht⟩
      have hv : value v i X = value v i A := le_antisymm (value_max X Y hel) hAweak
      have hj := card_max X Y hel hv
      omega
    · have hel : eligible (Y,X) := ⟨hxy.symm,hsxy.symm,hdonor,hXbig,hfa.trans hdebt.le,ht⟩
      exact (not_lt_of_ge (value_max Y X hel)) hdebt

/-- Exact six-good cut used by the wrong-clan triangle's paid-three branch.
Both bases are physically retained, each side has at least one outsider,
and both receipts reach the cutter's native favorite. -/
theorem anchored_six_scalar_from_paid_three
    {v : Valuation} (hn : Nonnegative v) (i : Agent) (h e : Good)
    (O F : Finset Good) (hhe : h ≠ e) (hhO : h ∉ O) (heO : e ∉ O)
    (hO : O.card = 4) (hFO : F ⊆ O) (hF : F.card = 2)
    (hf : Favorite v i h)
    (capO : ∀ T : Finset Good, T ⊆ O → T.card ≤ 3 → value v i T ≤ v i h)
    (hpaid : v i h ≤ v i e + value v i F) :
    ∃ N W : Finset Good,
      ScalarStock (insert h (insert e O)) N W ∧
      h ∈ N ∧ e ∈ W ∧
      2 ≤ N.card ∧ N.card ≤ 4 ∧ 2 ≤ W.card ∧ W.card ≤ 4 ∧
      v i h ≤ value v i N ∧ v i h ≤ value v i W ∧
      ScalarIsEFX v i N W := by
  classical
  let S := insert h (insert e O)
  have hS : S.card = 6 := by
    simp [S,Finset.card_insert_of_notMem,hhe,hhO,heO,hO]
  have hrest : (O \ F).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_sdiff_of_subset hFO,hO,hF]
    decide
  obtain ⟨u,hu⟩ := hrest
  have huO := (Finset.mem_sdiff.mp hu).1
  have huF := (Finset.mem_sdiff.mp hu).2
  have huh : u ≠ h := by intro heq; exact hhO (heq ▸ huO)
  have hue : u ≠ e := by intro heq; exact heO (heq ▸ huO)
  let A := insert h ({u} : Finset Good)
  let B := insert e (O.erase u)
  have hAB : ScalarStock S A B := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro g hgA hgB
      rcases Finset.mem_insert.mp hgA with rfl | hg
      · rcases Finset.mem_insert.mp hgB with heq | hh
        · exact hhe heq
        · exact hhO (Finset.mem_of_mem_erase hh)
      · have heq : g = u := Finset.mem_singleton.mp hg
        subst g
        rcases Finset.mem_insert.mp hgB with heq | hh
        · exact hue heq
        · exact (Finset.mem_erase.mp hh).1 rfl
    · ext g
      by_cases hgu : g = u
      · subst g
        simp [A,B,S,huO]
      · simp [A,B,S,hgu,or_comm,or_left_comm]
  have hAcard : A.card = 2 := by simp [A,huh.symm]
  have hBcard : B.card = 4 := by
    rw [Finset.card_insert_of_notMem
      (fun ht => heO (Finset.mem_of_mem_erase ht)),Finset.card_erase_of_mem huO,hO]
  have hAprice : v i h ≤ value v i A := by
    rw [value_insert v i h {u} (by simpa using huh.symm)]
    have hu0 := hn i u
    simpa [value] using (le_add_of_nonneg_right hu0 : v i h ≤ v i h + v i u)
  have hBprice : v i h ≤ value v i B := by
    have hsub : F ⊆ O.erase u := by
      intro g hg
      refine Finset.mem_erase.mpr ⟨?_,hFO hg⟩
      intro heq
      exact huF (heq ▸ hg)
    have hmono := value_subset_monotone hn i hsub
    rw [value_insert v i e (O.erase u)
      (fun ht => heO (Finset.mem_of_mem_erase ht))]
    linarith
  have capBase (U V : Finset Good) (hs : ScalarStock S U V)
      (hsep : SeparatedBases h e U V) (hU : 2 ≤ U.card) (hV : 2 ≤ V.card)
      (b : Good) (hb : b ∈ V) (hbase : b = h ∨ b = e) :
      value v i (V.erase b) ≤ v i h := by
    have hsum : U.card + V.card = 6 := by
      rw [← Finset.card_union_of_disjoint hs.disjoint,hs.union_eq,hS]
    have hout : V.erase b ⊆ O := by
      have hnotboth : ¬ (h ∈ V ∧ e ∈ V) := by
        rintro ⟨hh,he⟩
        rcases hsep with ⟨hhU,_⟩ | ⟨heU,_⟩
        · exact Finset.disjoint_left.mp hs.disjoint hhU hh
        · exact Finset.disjoint_left.mp hs.disjoint heU he
      intro g hg
      have hgV := Finset.mem_of_mem_erase hg
      have hgS := hs.right_subset hgV
      simp only [S,Finset.mem_insert] at hgS
      rcases hgS with hgh | hge | hgO
      · subst g
        rcases hbase with rfl | rfl
        · exact False.elim ((Finset.mem_erase.mp hg).1 rfl)
        · exact False.elim (hnotboth ⟨hgV,hb⟩)
      · subst g
        rcases hbase with rfl | rfl
        · exact False.elim (hnotboth ⟨hb,hgV⟩)
        · exact False.elim ((Finset.mem_erase.mp hg).1 rfl)
      · exact hgO
    exact capO (V.erase b) hout (by rw [Finset.card_erase_of_mem hb]; omega)
  obtain ⟨N,W,hs,hsep,hN,hW,hpayN,hpayW,hscalar⟩ :=
    exists_scalar_cut_with_separated_bases hn i S h e 2 (v i h)
      (fun T _ hT => small_bundle_head_le_favorite v hn i h hf T hT)
      capBase
      ⟨A,B,hAB,Or.inl ⟨Finset.mem_insert_self _ _,Finset.mem_insert_self _ _⟩,
        by omega,by omega,hAprice,hBprice⟩
  have hsum : N.card + W.card = 6 := by
    rw [← Finset.card_union_of_disjoint hs.disjoint,hs.union_eq,hS]
  rcases hsep with ⟨hh,he⟩ | ⟨he,hh⟩
  · exact ⟨N,W,hs,hh,he,hN,by omega,hW,by omega,hpayN,hpayW,hscalar⟩
  · exact ⟨W,N,hs.symm,hh,he,hW,by omega,hN,by omega,hpayW,hpayN,hscalar.symm⟩

end Pro22TwoClans

