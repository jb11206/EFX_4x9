import Pro22TwoClans.HardRootDirect

/-!
# Reduction of simultaneous hard quotes to the bare-root path

A C quote at T crosses the opposite D quote using the distinct physical
pads t and q.  Both-nonsource quotes and the marked root geometry are
then discharged by their proved literal recuts.  The only remaining
normalized topology is the T-to-I-to-bare-J hard root chain.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

variable {w : Valuation} {priority : Equiv.Perm Agent}
  {C D F G x y t p q : Good} {X : Agent → Finset Good}

theorem DoubleSingleConfig.no_C_quote_at_T
    (h : DoubleSingleConfig w priority C D F G x y t p q X)
    (hC : value w 1 (X 1) < w 1 C + w 1 q)
    (i : Agent) (hD : value w i (X i) < w i D + w i q) : False := by
  classical
  have hreach := h.S_reaches_D_quote i hD
  obtain ⟨L,hnd,hchain,hlast⟩ := scalar_simple_path_of_reach hreach
  have hone : (1 : Agent) ∉ 0 :: L := by
    intro hm
    have hr := (scalar_path_reaches_member (StrictWholeEnvy w X) 0 L hchain 1 hm).1
    exact (by decide : (0 : Agent) ≠ 1) (source_reachable_only_itself w X 0 1 h.sourceT hr)
  have hi1 : i ≠ 1 := by
    intro he
    exact hone (he ▸ hlast ▸ scalar_path_last_mem 0 L)
  have hdis : ∀ k, k ∈ 0 :: L → k ∉ (1 :: ([] : List Agent)) := by
    intro k hk hm
    have he : k = 1 := by simpa using hm
    exact hone (he ▸ hk)
  obtain ⟨e,hei,he1,hother⟩ := crossed_scalar_path_permutation w X 0 1 L []
    hnd (by simp) hchain (by simp) hdis
  have hei' : e i = 1 := by rw [← hlast]; exact hei
  have he1' : e 1 = 0 := by simpa using he1
  have hpad := h.bounded.single_pad_ge_free h.premium 1 D t q
    (by simp) (h.inventory.low 2) (by simp [h.shape]) h.free
  have hCt : C ≠ t := h.inventory.base_ne_low 0 2
  have hDq : D ≠ q := h.inventory.base_ne_low 1 4
  have hCq : C ≠ q := h.inventory.base_ne_low 0 4
  have hDt : D ≠ t := h.inventory.base_ne_low 1 2
  have htq : t ≠ q := h.inventory.low_ne 2 4 (by decide)
  have hCD : C ≠ D := h.inventory.core_ne 0 1 (by decide)
  let Q : Finset Good := {C,t}
  let R : Finset Good := {D,q}
  have hstock : Q ∪ R ⊆ insert q (X 0 ∪ X 1) := by
    intro g hg
    have hm : g = C ∨ g = t ∨ g = D ∨ g = q := by simpa [Q,R,or_assoc,or_left_comm,or_comm] using hg
    rcases hm with rfl | rfl | rfl | rfl <;> simp [h.shape]
  have hQR : Disjoint Q R := by
    apply Finset.disjoint_left.mpr
    intro g hg hr
    simp only [Q,R,Finset.mem_insert,Finset.mem_singleton] at hg hr
    rcases hg with hc|ht
    · subst g
      exact hr.elim hCD hCq
    · subst g
      exact hr.elim hDt.symm htq
  have one (c l : Good) (hc : c ∈ ({C,D,F,G} : Finset Good))
      (hl : l ∉ ({C,D,F,G} : Finset Good)) :
      ∃! d, d ∈ ({C,D,F,G} : Finset Good) ∧ d ∈ ({c,l} : Finset Good) := by
    refine ⟨c,⟨hc,by simp⟩,?_⟩
    intro d hd
    have hm : d = c ∨ d = l := by simpa using hd.2
    rcases hm with he | he
    · exact he
    · exact False.elim (hl (he ▸ hd.1))
  have hkeep : ∀ c ∈ ({C,D,F,G} : Finset Good), c ∈ X 0 ∪ X 1 → c ∈ Q ∪ R := by
    intro c hc hm
    rcases Finset.mem_union.mp hm with hm | hm
    · have he : c = C := (h.maximum.state.cores 0).unique
        ⟨hc,hm⟩ ⟨by simp,by simp [h.shape]⟩
      simp [Q,R,he]
    · have he : c = D := (h.maximum.state.cores 1).unique
        ⟨hc,hm⟩ ⟨by simp,by simp [h.shape]⟩
      simp [Q,R,he]
  have hQsize : Q.card ≤ (X 0).card := by
    simp [Q,hCt,h.shape,(show C≠x from h.inventory.base_ne_low 0 0),(show C≠y from h.inventory.base_ne_low 0 1),
      (show x≠y from h.inventory.low_ne 0 1 (by decide))]
  have hRsize : R.card ≤ (X 1).card := by simp [R,hDq,h.shape,hDt]
  let Y := pooledTurnover X e 1 i Q R
  have hs : PartialCoreState {C,D,F,G} Y := pooled_turnover_state h.maximum.state
    0 1 1 i hi1.symm e he1' hei' Q R q h.free hstock hQR
    (one C t (by simp) (h.inventory.low 2)) (one D q (by simp) (h.inventory.low 4)) hkeep
  have hQgain : value w 1 (X 1) < value w 1 Q := by
    rw [value_physical_pair w 1 hCt]
    linarith
  have hRgain : value w i (X i) < value w i R := by
    simpa [R,value,hDq] using hD
  have hgains (k : Agent) : value w k (X k) ≤ value w k (Y k) := by
    by_cases hk1 : k = 1
    · subst k
      simpa [Y,pooledTurnover] using hQgain.le
    by_cases hki : k = i
    · subst k
      simpa [Y,pooledTurnover,hi1] using hRgain.le
    · have hh := hother k (by rw [hlast]; exact hki) (by simpa using hk1)
      simpa [Y,pooledTurnover,hk1,hki] using hh
  have hE := pooled_turnover_literalEFX w X h.maximum.efx e 1 i Q R
    (h.raw_pair_heads C (Or.inl rfl) 2) (h.raw_pair_heads D (Or.inr (Or.inl rfl)) 4) hgains
  have hl : physicalLoad Y ≤ 8 :=
    (pooled_turnover_load X 0 1 1 i hi1.symm e he1' hei' Q R hQsize hRsize).trans h.bounded.eligible.2.2.1
  exact h.bounded.no_strict_receipt hs hE hl hgains
    ⟨1,by simpa [Y,pooledTurnover] using hQgain⟩

/-- Every simultaneous hard-quote state has the remaining root/bare
quotes; all other positions are excluded by actual physical recuts. -/
theorem DoubleSingleConfig.hard_quotes_force_root_bare
    (h : DoubleSingleConfig w priority C D F G x y t p q X)
    (hC : ∃ i, value w i (X i) < w i C + w i q)
    (hD : ∃ i, value w i (X i) < w i D + w i q) :
    (value w 0 (X 0) < w 0 D + w 0 q) ∧
      (value w 3 (X 3) < w 3 C + w 3 q) := by
  obtain ⟨c,hc⟩ := hC
  obtain ⟨d,hd⟩ := hD
  have cnot0 : c ≠ 0 := by
    intro he
    subst c
    exact h.no_S_reaches_C_quote 0 hc Relation.ReflTransGen.refl
  have cnot1 : c ≠ 1 := by
    intro he
    subst c
    exact h.no_C_quote_at_T hc d hd
  have dnot1 : d ≠ 1 := by
    intro he
    subst d
    exact h.no_T_reaches_D_quote 1 hd Relation.ReflTransGen.refl
  have hcd : c ≠ d := by
    intro he
    subst d
    exact h.no_T_reaches_D_quote c hd (h.T_reaches_C_quote c hc)
  fin_cases c
  · exact False.elim (cnot0 rfl)
  · exact False.elim (cnot1 rfl)
  · fin_cases d
    · exact False.elim (no_hard_D_root_C_marked h hd hc)
    · exact False.elim (dnot1 rfl)
    · exact False.elim (hcd rfl)
    · exact False.elim (no_simultaneous_hard_nonsources
        (show HardNonsourceConfig w priority C D F G x y t p q X true from ⟨h,hc,hd⟩))
  · fin_cases d
    · exact ⟨hd,hc⟩
    · exact False.elim (dnot1 rfl)
    · exact False.elim (no_simultaneous_hard_nonsources
        (show HardNonsourceConfig w priority C D F G x y t p q X false from ⟨h,hd,hc⟩))
    · exact False.elim (hcd rfl)

end Pro22TwoClans
