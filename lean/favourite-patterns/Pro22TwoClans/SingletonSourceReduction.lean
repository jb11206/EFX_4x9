import Pro22TwoClans.SingletonHardComplete

/-!
# Source-root exclusions and row transport for singleton sources

The source's actual own old pad funds the opposite core on a crossed
path, so a hard root veto cannot persist.  Swapping the two source rows
transports the preselected priority and preserves every physical good.

                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

variable {w : Valuation} {priority : Equiv.Perm Agent}
  {C D F G x y t p q : Good} {X : Agent → Finset Good}

theorem SingletonSourcesConfig.swap_sources
    (h : SingletonSourcesConfig w priority C D F G x y t p q X) :
    SingletonSourcesConfig (fun i g => w (Equiv.swap 0 1 i) g)
      (priority.trans (Equiv.swap 0 1).symm) D C F G y x t p q
      (fun i => X (Equiv.swap 0 1 i)) := by
  classical
  let e : Equiv.Perm Agent := Equiv.swap 0 1
  let f : Equiv.Perm (Fin 5) := Equiv.swap 0 1
  have hB : ({D,C,F,G} : Finset Good) = {C,D,F,G} := by
    ext g
    simp [or_comm,or_left_comm,or_assoc]
  have hbase : (fun i => (![C,D,F,G] : Agent → Good) (e i)) =
      (![D,C,F,G] : Agent → Good) := by funext i; fin_cases i <;> simp [e,Equiv.swap_apply_def]
  have hlow : (fun k => (![x,y,t,p,q] : Fin 5 → Good) (f k)) =
      (![y,x,t,p,q] : Fin 5 → Good) := by funext k; fin_cases k <;> simp [f,Equiv.swap_apply_def]
  have hinv := (h.inventory.permute_cores e).permute_lows f
  rw [hbase,hlow] at hinv
  refine {
    nonnegative := fun i g => h.nonnegative (e i) g
    inventory := by rw [hB]; exact hinv
    maximum := by rw [hB]; exact h.maximum.reindex e
    shape := by
      funext i
      fin_cases i <;> simp [e,h.shape,Equiv.swap_apply_def]
    premium := ?_
    sourceS := ?_
    sourceT := ?_
    onlySources := ?_
    free := fun i => h.free (e i) }
  · intro i c hc l hl
    rw [hB] at hc hl
    exact h.premium (e i) c hc l hl
  · intro i
    simpa [e,StrictWholeEnvy,value,Equiv.swap_apply_def] using h.sourceT (e i)
  · intro i
    simpa [e,StrictWholeEnvy,value,Equiv.swap_apply_def] using h.sourceS (e i)
  · intro s hs
    have hs' : SeedSource w X (e s) := by
      intro i
      have hh := hs (e.symm i)
      change ¬ StrictWholeEnvy (fun k a => w (e k) a) (fun k=>X (e k)) (e.symm i) s at hh
      simpa only [value,StrictWholeEnvy,Equiv.apply_symm_apply] using hh
    rcases h.onlySources (e s) hs' with he | he
    · right
      have hh := congrArg e.symm he
      have es : e.symm 0=1 := by decide
      simpa only [Equiv.symm_apply_apply,es] using hh
    · left
      have hh := congrArg e.symm he
      have es : e.symm 1=0 := by decide
      simpa only [Equiv.symm_apply_apply,es] using hh

/-- A hard D quote at source S would use its actual old x on D, while
C+q is delivered along the actual opposite T path. -/
theorem SingletonSourcesConfig.root_D_paid
    (h : SingletonSourcesConfig w priority C D F G x y t p q X)
    (i : Agent) (hC : value w i (X i) < w i C + w i q) :
    w 0 D + w 0 q ≤ value w 0 (X 0) := by
  classical
  by_contra! hbad
  have hD : value w 0 (X 0) < w 0 D + w 0 x := by linarith [h.source_x_ge_free]
  have hr := h.T_reaches_C_quote i hC
  obtain ⟨M,hnd,hchain,hlast⟩ := scalar_simple_path_of_reach hr
  have hzero : (0 : Agent) ∉ 1 :: M := by
    intro hz
    have hh := (scalar_path_reaches_member (StrictWholeEnvy w X) 1 M hchain 0 hz).1
    exact (by decide : (1 : Agent) ≠ 0) (source_reachable_only_itself w X 1 0 h.sourceS hh)
  have hi0 : i ≠ 0 := by
    intro he
    exact hzero (he ▸ hlast ▸ scalar_path_last_mem 1 M)
  have hdis : ∀ a, a ∈ (0 :: ([] : List Agent)) → a ∉ 1 :: M := by
    intro a ha
    have he : a = 0 := by simpa using ha
    simpa [he] using hzero
  obtain ⟨e,he0,hei,hother⟩ := crossed_scalar_path_permutation w X 0 1 [] M
    (by simp) hnd (by simp) hchain hdis
  have he0' : e 0 = 1 := by simpa using he0
  have hei' : e i = 0 := by rw [← hlast]; exact hei
  let Q : Finset Good := {C,q}
  let R : Finset Good := {D,x}
  have hCD : C≠D := h.inventory.core_ne 0 1 (by decide)
  have hCx : C≠x := h.inventory.base_ne_low 0 0
  have hCq : C≠q := h.inventory.base_ne_low 0 4
  have hDx : D≠x := h.inventory.base_ne_low 1 0
  have hDq : D≠q := h.inventory.base_ne_low 1 4
  have hxq : x≠q := h.inventory.low_ne 0 4 (by decide)
  have hstock : Q ∪ R ⊆ insert q (X 0 ∪ X 1) := by
    intro g hg
    have hm : g = C ∨ g = q ∨ g = D ∨ g = x := by simpa [Q,R,or_assoc,or_left_comm,or_comm] using hg
    rcases hm with rfl | rfl | rfl | rfl <;> simp [h.shape]
  have hd : Disjoint Q R := by
    apply Finset.disjoint_left.mpr
    intro g gh gh'
    simp only [Q,R,Finset.mem_insert,Finset.mem_singleton] at gh gh'
    rcases gh with hc|hq
    · subst g
      exact gh'.elim hCD hCx
    · subst g
      exact gh'.elim hDq.symm hxq.symm
  have one (c l : Good) (hc : c ∈ ({C,D,F,G} : Finset Good))
      (hl : l ∉ ({C,D,F,G} : Finset Good)) :
      ∃! d, d ∈ ({C,D,F,G} : Finset Good) ∧ d ∈ ({c,l} : Finset Good) := by
    refine ⟨c,⟨hc,by simp⟩,?_⟩
    intro d hd'
    have hm : d = c ∨ d = l := by simpa using hd'.2
    rcases hm with he | he
    · exact he
    · exact False.elim (hl (he ▸ hd'.1))
  have hkeep : ∀ c ∈ ({C,D,F,G} : Finset Good), c ∈ X 0 ∪ X 1 → c ∈ Q ∪ R := by
    intro c hc hm
    rcases Finset.mem_union.mp hm with hm | hm
    · have he : c = C := (h.maximum.state.cores 0).unique
        ⟨hc,hm⟩ ⟨by simp,by simp [h.shape]⟩
      simp [Q,R,he]
    · have he : c = D := (h.maximum.state.cores 1).unique
        ⟨hc,hm⟩ ⟨by simp,by simp [h.shape]⟩
      simp [Q,R,he]
  have hQsize : Q.card ≤ (X 0).card := by simp [Q,h.shape,hCq,hCx]
  have hRsize : R.card ≤ (X 1).card := by simp [R,h.shape,hDx,(show D≠y from h.inventory.base_ne_low 1 1)]
  let Y := pooledTurnover X e i 0 Q R
  have hs : PartialCoreState {C,D,F,G} Y := pooled_turnover_state h.maximum.state
    0 1 i 0 hi0 e hei' he0' Q R q h.free hstock hd
    (one C q (by simp) (h.inventory.low 4)) (one D x (by simp) (h.inventory.low 0)) hkeep
  have hgains (a : Agent) : value w a (X a) ≤ value w a (Y a) := by
    by_cases hai : a = i
    · subst a
      simpa [Y,pooledTurnover,Q,value,hCq] using hC.le
    by_cases ha0 : a = 0
    · subst a
      simpa [Y,pooledTurnover,hi0.symm,R,value,hDx] using hD.le
    · have hh := hother a (by simpa using ha0) (by rw [hlast]; exact hai)
      simpa [Y,pooledTurnover,hai,ha0] using hh
  have hE := pooled_turnover_literalEFX w X h.maximum.efx e i 0 Q R
    (h.raw_pair_heads C (Or.inl rfl) 4) (h.raw_pair_heads D (Or.inr rfl) 0) hgains
  have hl : physicalLoad Y ≤ 8 :=
    (pooled_turnover_load X 0 1 i 0 hi0 e hei' he0' Q R hQsize hRsize).trans h.bounded.eligible.2.2.1
  exact h.bounded.no_strict_receipt hs hE hl hgains
    ⟨i,by simpa [Y,pooledTurnover,Q,value,hCq] using hC⟩

theorem SingletonSourcesConfig.root_C_paid
    (h : SingletonSourcesConfig w priority C D F G x y t p q X)
    (i : Agent) (hD : value w i (X i) < w i D + w i q) :
    w 1 C + w 1 q ≤ value w 1 (X 1) := by
  let e : Equiv.Perm Agent := Equiv.swap 0 1
  have hD' : value (fun j g => w (e j) g) (e.symm i) (X (e (e.symm i))) <
      w (e (e.symm i)) D + w (e (e.symm i)) q := by simpa only [value,Equiv.apply_symm_apply] using hD
  have hh := h.swap_sources.root_D_paid (e.symm i) hD'
  simpa [e,value,Equiv.swap_apply_def] using hh

/-- Complete recut after reversing the two source roles.  Only row and
slot positions move; every physical label and its tie order is retained. -/
theorem SingletonSourcesConfig.complete_reversed_hard
    (h : SingletonSourcesConfig w priority C D F G x y t p q X)
    (hC : value w 2 (X 2) < w 2 C + w 2 q)
    (hD : value w 3 (X 3) < w 3 D + w 3 q) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore {C,D,F,G} Y := by
  let e : Equiv.Perm Agent := Equiv.swap 0 1
  have hB : ({D,C,F,G} : Finset Good) = {C,D,F,G} := by
    ext g
    simp [or_comm,or_left_comm,or_assoc]
  have hh := complete_scalar_singleton_hard
    (show SingletonHardConfig (fun i g => w (e i) g) (priority.trans e.symm)
      D C F G y x t p q (fun i => X (e i)) from {
        old := h.swap_sources
        hardD := by simpa [e,value,Equiv.swap_apply_def] using hC
        hardC := by simpa [e,value,Equiv.swap_apply_def] using hD })
  apply unpermute_complete_scalar e
  simpa [hB] using hh

end Pro22TwoClans
