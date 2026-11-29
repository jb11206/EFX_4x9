import Pro22TwoClans.PureRecuts

/-!
Physical assembly and literal verification for two funded banks.
The unused physical goods are assigned to the two remaining native anchors.
This is shared local infrastructure for the pinned common-edge and paid-triple
recuts; it does not assert a missing completion theorem.
UNCHECKED: pinned Lean 4.36.0 replay is unavailable.
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

private theorem split_small_remainder (R : Finset Good) (hc : R.card ≤ 2) :
    ∃ V W : Finset Good, ScalarStock R V W ∧ V.card ≤ 1 ∧ W.card ≤ 1 := by
  classical
  by_cases hn : R.Nonempty
  · obtain ⟨e,he⟩ := hn
    refine ⟨{e},R.erase e,?_,by simp,?_⟩
    · constructor
      · simp
      · ext g
        by_cases hg : g = e
        · subst g
          simp [he]
        · simp [hg]
    · rw [Finset.card_erase_of_mem he]
      omega
  · have he : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    exact ⟨∅,∅,⟨by simp,by simp [he]⟩,by simp,by simp⟩

/-- Physical stock, including the exact bare-anchor conclusion when the
two banks already contain seven of the nine goods. -/
structure BankStock (p : Agent → Good) (a b : Agent)
    (T U : Finset Good) (X : Agent → Finset Good) : Prop where
  complete : Complete X
  left : X a = T
  right : X b = U
  rest : ∀ i, i ≠ a → i ≠ b → (X i).card ≤ 2 ∧ p i ∈ X i
  bare : T.card + U.card = 7 → ∀ i, i ≠ a → i ≠ b → X i = {p i}

/-- Assemble two disjoint banks containing at least five actual goods.
The two other rows have distinct free physical anchors. At most two goods
remain, and each is physically assigned to one of these anchor holders. -/
theorem assemble_two_banks
    (p : Agent → Good) {a b c d : Agent}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (T U : Finset Good) (hwidth : 5 ≤ T.card + U.card)
    (hTU : Disjoint T U)
    (hpc : p c ∉ T ∪ U) (hpd : p d ∉ T ∪ U) (hpdiff : p c ≠ p d) :
    ∃ X : Agent → Finset Good, BankStock p a b T U X := by
  classical
  let N : Finset Good := {p c,p d}
  let S := (T ∪ U) ∪ N
  let R := (Finset.univ : Finset Good) \ S
  have hN : N.card = 2 := by
    simp [N,Finset.card_insert_of_notMem,hpdiff]
  have hOldN : Disjoint (T ∪ U) N := by
    apply Finset.disjoint_left.mpr
    intro g hg hgn
    rcases Finset.mem_insert.mp hgn with he | he
    · exact hpc (he ▸ hg)
    · exact hpd ((Finset.mem_singleton.mp he) ▸ hg)
  have hSc : S.card = T.card + U.card + 2 := by
    rw [Finset.card_union_of_disjoint hOldN,Finset.card_union_of_disjoint hTU,hN]
  have hRc : R.card = 9 - (T.card + U.card + 2) := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),hSc]
    rfl
  have hRsmall : R.card ≤ 2 := by rw [hRc]; omega
  obtain ⟨V,W,hVW,hV,hW⟩ := split_small_remainder R hRsmall
  have noOld (g : Good) (hg : g ∈ R) : g ∉ T ∪ U :=
    fun hh => (Finset.mem_sdiff.mp hg).2 (Finset.mem_union_left N hh)
  have noC (g : Good) (hg : g ∈ R) : g ≠ p c := by
    intro he
    apply (Finset.mem_sdiff.mp hg).2
    simp [S,N,he]
  have noD (g : Good) (hg : g ∈ R) : g ≠ p d := by
    intro he
    apply (Finset.mem_sdiff.mp hg).2
    simp [S,N,he]
  have pcV : p c ∉ V := fun hg => noC _ (hVW.left_subset hg) rfl
  have pdW : p d ∉ W := fun hg => noD _ (hVW.right_subset hg) rfl
  let C := insert (p c) V
  let D := insert (p d) W
  have hC : C.card ≤ 2 := by
    rw [Finset.card_insert_of_notMem pcV]
    omega
  have hD : D.card ≤ 2 := by
    rw [Finset.card_insert_of_notMem pdW]
    omega
  have disC : Disjoint (T ∪ U) C := by
    apply Finset.disjoint_left.mpr
    intro g hg hg'
    rcases Finset.mem_insert.mp hg' with he | he
    · exact hpc (he ▸ hg)
    · exact noOld g (hVW.left_subset he) hg
  have disD : Disjoint (T ∪ U) D := by
    apply Finset.disjoint_left.mpr
    intro g hg hg'
    rcases Finset.mem_insert.mp hg' with he | he
    · exact hpd (he ▸ hg)
    · exact noOld g (hVW.right_subset he) hg
  have disCD : Disjoint C D := by
    apply Finset.disjoint_left.mpr
    intro g hg hg'
    rcases Finset.mem_insert.mp hg with he | he <;>
      rcases Finset.mem_insert.mp hg' with hf | hf
    · exact hpdiff (he.symm.trans hf)
    · exact noC g (hVW.right_subset hf) he
    · exact noD g (hVW.left_subset he) hf
    · exact Finset.disjoint_left.mp hVW.disjoint he hf
  have dTC : Disjoint T C := disC.mono_left Finset.subset_union_left
  have dUC : Disjoint U C := disC.mono_left Finset.subset_union_right
  have dTD : Disjoint T D := disD.mono_left Finset.subset_union_left
  have dUD : Disjoint U D := disD.mono_left Finset.subset_union_right
  let X : Agent → Finset Good := fun i =>
    if i = a then T else if i = b then U else if i = c then C else D
  have XA : X a = T := by simp [X]
  have XB : X b = U := by simp [X,hab.symm]
  have XC : X c = C := by simp [X,hac.symm,hbc.symm]
  have XD : X d = D := by simp [X,had.symm,hbd.symm,hcd.symm]
  have cov := four_rows_cover a b c d hab hac had hbc hbd hcd
  have hdis : ∀ i j, i ≠ j → Disjoint (X i) (X j) := by
    intro i j hij
    rcases cov i with hi | hi | hi | hi <;> subst i <;>
      rcases cov j with hj | hj | hj | hj <;> subst j
    all_goals first
      | contradiction
      | simpa only [XA,XB,XC,XD] using hTU
      | simpa only [XA,XB,XC,XD] using hTU.symm
      | simpa only [XA,XB,XC,XD] using dTC
      | simpa only [XA,XB,XC,XD] using dTC.symm
      | simpa only [XA,XB,XC,XD] using dTD
      | simpa only [XA,XB,XC,XD] using dTD.symm
      | simpa only [XA,XB,XC,XD] using dUC
      | simpa only [XA,XB,XC,XD] using dUC.symm
      | simpa only [XA,XB,XC,XD] using dUD
      | simpa only [XA,XB,XC,XD] using dUD.symm
      | simpa only [XA,XB,XC,XD] using disCD
      | simpa only [XA,XB,XC,XD] using disCD.symm
  have hcover (g : Good) : g ∈ T ∨ g ∈ U ∨ g ∈ C ∨ g ∈ D := by
    by_cases hgS : g ∈ S
    · rcases Finset.mem_union.mp hgS with hg | hg
      · rcases Finset.mem_union.mp hg with ht | hu
        · exact Or.inl ht
        · exact Or.inr (Or.inl hu)
      · rcases Finset.mem_insert.mp hg with he | he
        · exact Or.inr (Or.inr (Or.inl (by simp [C,he])))
        · exact Or.inr (Or.inr (Or.inr (by
            simp [D,Finset.mem_singleton.mp he])))
    · have hgR : g ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ g,hgS⟩
      rw [← hVW.union_eq] at hgR
      rcases Finset.mem_union.mp hgR with hv | hw
      · exact Or.inr (Or.inr (Or.inl (Finset.mem_insert_of_mem hv)))
      · exact Or.inr (Or.inr (Or.inr (Finset.mem_insert_of_mem hw)))
  have hc : Complete X := by
    intro g
    have ex : ∃ i, g ∈ X i := by
      rcases hcover g with ht | hu | hc | hd
      · exact ⟨a,by simpa only [XA] using ht⟩
      · exact ⟨b,by simpa only [XB] using hu⟩
      · exact ⟨c,by simpa only [XC] using hc⟩
      · exact ⟨d,by simpa only [XD] using hd⟩
    obtain ⟨i,hi⟩ := ex
    refine ⟨i,hi,?_⟩
    intro j hj
    by_contra hji
    exact Finset.disjoint_left.mp (hdis j i hji) hj hi
  refine ⟨X,⟨hc,XA,XB,?_,?_⟩⟩
  · intro i hia hib
    rcases cov i with hi | hi | hi | hi
    · exact False.elim (hia hi)
    · exact False.elim (hib hi)
    · subst i
      rw [XC]
      exact ⟨hC,Finset.mem_insert_self _ _⟩
    · subst i
      rw [XD]
      exact ⟨hD,Finset.mem_insert_self _ _⟩
  · intro hseven
    have hRzero : R = ∅ := by
      apply Finset.card_eq_zero.mp
      rw [hRc,hseven]
    have hVe : V = ∅ := Finset.subset_empty.mp (hRzero ▸ hVW.left_subset)
    have hWe : W = ∅ := Finset.subset_empty.mp (hRzero ▸ hVW.right_subset)
    intro i hia hib
    rcases cov i with hi | hi | hi | hi
    · exact False.elim (hia hi)
    · exact False.elim (hib hi)
    · subst i
      simp [XC,C,hVe]
    · subst i
      simp [XD,D,hWe]

/-- Complete two funded banks with all their actual heads natively capped.
It includes the common-edge triple/quartet crops and opposite paid triples. -/
theorem complete_two_funded_banks
    {v : Valuation} {p : Agent → Good} (hn : Nonnegative v)
    (hp : ∀ i, Favorite v i (p i)) {a b c d : Agent}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (T U : Finset Good) (hwidth : 5 ≤ T.card + U.card)
    (hTU : Disjoint T U)
    (ha : v a (p a) ≤ value v a T) (hb : v b (p b) ≤ value v b U)
    (hpc : p c ∉ T ∪ U) (hpd : p d ∉ T ∪ U) (hpdiff : p c ≠ p d)
    (hTcap : ∀ i g, g ∈ T → value v i (T.erase g) ≤ v i (p i))
    (hUcap : ∀ i g, g ∈ U → value v i (U.erase g) ≤ v i (p i)) :
    HasCompleteEFX v := by
  obtain ⟨X,hX⟩ := assemble_two_banks p hab hac had hbc hbd hcd T U hwidth
    hTU hpc hpd hpdiff
  have floors (i : Agent) : v i (p i) ≤ value v i (X i) := by
    by_cases hi : i = a
    · subst i
      simpa only [hX.left] using ha
    by_cases hi' : i = b
    · subst i
      simpa only [hX.right] using hb
    exact Finset.single_le_sum (fun g _ => hn i g) (hX.rest i hi hi').2
  refine ⟨X,hX.complete,?_⟩
  intro i j g hg
  by_cases hj : j = a
  · subst j
    rw [hX.left] at hg ⊢
    exact (hTcap i g hg).trans (floors i)
  by_cases hj' : j = b
  · subst j
    rw [hX.right] at hg ⊢
    exact (hUcap i g hg).trans (floors i)
  exact (small_bundle_head_le_favorite v hn i (p i) (hp i) (X j)
    (hX.rest j hj hj').1 g hg).trans (floors i)

/-- Two bare anchors, a possibly unfunded wide bank, and a funded rival.
The wide bank itself need only cover the actual rival heads. -/
theorem complete_two_bare_banks
    {v : Valuation} {p : Agent → Good} (hn : Nonnegative v)
    (hp : ∀ i, Favorite v i (p i)) {a b c d : Agent}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (T U : Finset Good) (hwidth : T.card + U.card = 7)
    (hTU : Disjoint T U)
    (hb : v b (p b) ≤ value v b U)
    (hpc : p c ∉ T ∪ U) (hpd : p d ∉ T ∪ U) (hpdiff : p c ≠ p d)
    (hTcap : ∀ i g, g ∈ T → value v i (T.erase g) ≤ v i (p i))
    (hUcap : ∀ i g, g ∈ U → value v i (U.erase g) ≤ v i (p i))
    (hAguard : ∀ g ∈ U, value v a (U.erase g) ≤ value v a T) :
    HasCompleteEFX v := by
  obtain ⟨X,hX⟩ := assemble_two_banks p hab hac had hbc hbd hcd T U (by omega)
    hTU hpc hpd hpdiff
  have floors (i : Agent) (hi : i ≠ a) : v i (p i) ≤ value v i (X i) := by
    by_cases hib : i = b
    · subst i
      simpa only [hX.right] using hb
    rw [hX.bare hwidth i hi hib]
    simp [value]
  refine ⟨X,hX.complete,?_⟩
  intro i j g hg
  by_cases hj : j = a
  · subst j
    rw [hX.left] at hg ⊢
    by_cases hi : i = a
    · subst i
      rw [hX.left]
      exact value_erase_le v hn a T g hg
    · exact (hTcap i g hg).trans (floors i hi)
  by_cases hj' : j = b
  · subst j
    rw [hX.right] at hg ⊢
    by_cases hi : i = a
    · subst i
      rw [hX.left]
      exact hAguard g hg
    · exact (hUcap i g hg).trans (floors i hi)
  rw [hX.bare hwidth j hj hj'] at hg ⊢
  have he : g = p j := Finset.mem_singleton.mp hg
  subst g
  simpa using value_nonnegative v hn i (X i)


/-- Two complementary banks with bare native spectators. Each active
owner explicitly buys the other bank's heads; neither active receipt is
required to reach its native price. This is the failed-atom-gate exchange
used at the end of the five-good clean-pool arguments. -/
theorem complete_two_bare_banks_guarded
    {v : Valuation} {p : Agent → Good} (hn : Nonnegative v)
    {a b c d : Agent}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (T U : Finset Good) (hseven : T.card + U.card = 7) (hTU : Disjoint T U)
    (hpc : p c ∉ T ∪ U) (hpd : p d ∉ T ∪ U) (hpdiff : p c ≠ p d)
    (hTcap : ∀ i g, g ∈ T → value v i (T.erase g) ≤ v i (p i))
    (hUcap : ∀ i g, g ∈ U → value v i (U.erase g) ≤ v i (p i))
    (hAguard : ∀ g ∈ U, value v a (U.erase g) ≤ value v a T)
    (hBguard : ∀ g ∈ T, value v b (T.erase g) ≤ value v b U) :
    HasCompleteEFX v := by
  obtain ⟨X,hX⟩ := assemble_two_banks p hab hac had hbc hbd hcd T U
    (by omega) hTU hpc hpd hpdiff
  have headT (i : Agent) (g : Good) (hg : g ∈ T) :
      value v i (T.erase g) ≤ value v i (X i) := by
    by_cases hia : i = a
    · subst i
      rw [hX.left]
      exact value_erase_le v hn a T g hg
    by_cases hib : i = b
    · subst i
      rw [hX.right]
      exact hBguard g hg
    rw [hX.bare hseven i hia hib]
    simpa [value] using hTcap i g hg
  have headU (i : Agent) (g : Good) (hg : g ∈ U) :
      value v i (U.erase g) ≤ value v i (X i) := by
    by_cases hia : i = a
    · subst i
      rw [hX.left]
      exact hAguard g hg
    by_cases hib : i = b
    · subst i
      rw [hX.right]
      exact value_erase_le v hn b U g hg
    rw [hX.bare hseven i hia hib]
    simpa [value] using hUcap i g hg
  refine ⟨X,hX.complete,?_⟩
  intro i j g hg
  by_cases hja : j = a
  · subst j
    rw [hX.left] at hg ⊢
    exact headT i g hg
  by_cases hjb : j = b
  · subst j
    rw [hX.right] at hg ⊢
    exact headU i g hg
  rw [hX.bare hseven j hja hjb] at hg ⊢
  have heq : g = p j := Finset.mem_singleton.mp hg
  subst g
  simpa [value] using value_nonnegative v hn i (X i)

end Pro22TwoClans

