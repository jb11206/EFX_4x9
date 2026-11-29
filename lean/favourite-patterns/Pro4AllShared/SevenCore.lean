import Pro4AllShared.Entrances

/-! Exact finite optimization and physical seven-state moves for the pinned
seven-to-eight local insertion. Source is pending replay in Lean 4.36.0. -/

set_option maxRecDepth 4096

namespace Pro4AllShared.Seven
open EFXFourThird EFXThirdMethod.Foundation

structure Frame (e : Good) (X : Agent → Finset Good) (r : Agent)
    (F : Finset Good) : Prop where
  inventory : PartialInventory X F
  free_card : F.card = 2
  bare : X r = {e}
  pairs : ∀ i, i ≠ r → (X i).card = 2

def Frame.ofLocal {v e f X r F} (h : LocalSeven v e f X r F) : Frame e X r F :=
  ⟨h.inventory, h.free_card, h.bare, h.pairs⟩

theorem Frame.toLocal {v e f X r F} (h : Frame e X r F)
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hfloor : ∀ i, f i ≤ value v i (X i)) : LocalSeven v e f X r F :=
  local_seven_of_pairs hn hf h.inventory h.free_card h.bare h.pairs hfloor

theorem Frame.nonempty {e X r F} (h : Frame e X r F) (i : Agent) :
    (X i).Nonempty := by
  by_cases hi : i = r
  · subst i
    simp [h.bare]
  · exact Finset.card_pos.mp (by rw [h.pairs i hi]; omega)

theorem Frame.pure {e X r F} (h : Frame e X r F) {i : Agent} (hi : i ≠ r) :
    e ∉ X i := pure_of_bare_inventory h.inventory h.bare hi

theorem Frame.free_ne_e {e X r F} (h : Frame e X r F)
    {g : Good} (hg : g ∈ F) : g ≠ e := by
  intro he
  subst g
  exact h.inventory.free e hg r (by simp [h.bare])

theorem Frame.member_ne_free {e X r F} (h : Frame e X r F)
    {g a : Good} {i : Agent} (hg : g ∈ F) (ha : a ∈ X i) : a ≠ g := by
  intro he
  exact h.inventory.free g hg i (he ▸ ha)

theorem Frame.reindex {e X r F} (h : Frame e X r F) (σ : Equiv.Perm Agent) :
    Frame e (fun i => X (σ i)) (σ.symm r) F := by
  constructor
  · constructor
    · intro g hg i
      exact h.inventory.free g hg (σ i)
    · intro g hg
      obtain ⟨i, hi, hu⟩ := h.inventory.owned g hg
      refine ⟨σ.symm i, by simpa using hi, ?_⟩
      intro j hj
      apply σ.injective
      simpa using hu (σ j) hj
  · exact h.free_card
  · simpa using h.bare
  · intro i hi
    apply h.pairs (σ i)
    intro hh
    exact hi (by simpa using congrArg σ.symm hh)

theorem Frame.swapFree {e X r F} (h : Frame e X r F)
    {i : Agent} (hir : i ≠ r) {a g : Good} (ha : a ∈ X i) (hg : g ∈ F) :
    Frame e (EFXFourThird.swapFree X i a g) r (insert a (F.erase g)) := by
  have hag : a ≠ g := h.member_ne_free hg ha
  have haF : a ∉ F := h.inventory.not_free_of_mem ha
  have hgErase : g ∉ (X i).erase a :=
    fun hh => h.inventory.free g hg i (Finset.mem_of_mem_erase hh)
  constructor
  · constructor
    · intro x hx j
      rcases Finset.mem_insert.mp hx with hxa | hxF
      · subst x
        by_cases hji : j = i
        · subst j
          simp [EFXFourThird.swapFree, hag]
        · intro hx
          have hOld : a ∈ X j := by simpa [EFXFourThird.swapFree, hji] using hx
          exact hji (h.inventory.owner_unique hOld ha)
      · have hxg : x ≠ g := (Finset.mem_erase.mp hxF).1
        have hxF' : x ∈ F := (Finset.mem_erase.mp hxF).2
        by_cases hji : j = i
        · subst j
          intro hx
          have hx' : x ∈ insert g ((X i).erase a) := by simpa [EFXFourThird.swapFree] using hx
          rcases Finset.mem_insert.mp hx' with hh | hh
          · exact hxg hh
          · exact h.inventory.free x hxF' i (Finset.mem_of_mem_erase hh)
        · simpa [EFXFourThird.swapFree, hji] using h.inventory.free x hxF' j
    · intro x hx
      have hxa : x ≠ a := by intro hh; exact hx (by simp [hh])
      by_cases hxg : x = g
      · subst x
        refine ⟨i, by simp [EFXFourThird.swapFree], ?_⟩
        intro j hj
        by_contra hji
        exact h.inventory.free g hg j (by simpa [EFXFourThird.swapFree, hji] using hj)
      · have hxF : x ∉ F := by
          intro hh
          exact hx (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxg, hh⟩))
        have hmem : ∀ j, x ∈ EFXFourThird.swapFree X i a g j ↔ x ∈ X j := by
          intro j
          by_cases hji : j = i
          · subst j
            simp [EFXFourThird.swapFree, hxg, hxa]
          · simp [EFXFourThird.swapFree, hji]
        obtain ⟨j, hj, hu⟩ := h.inventory.owned x hxF
        exact ⟨j, (hmem j).mpr hj, fun k hk => hu k ((hmem k).mp hk)⟩
  · rw [Finset.card_insert_of_notMem (by
      intro hh; exact haF (Finset.mem_of_mem_erase hh)),
      Finset.card_erase_of_mem hg, h.free_card]
  · simpa [EFXFourThird.swapFree, hir.symm] using h.bare
  · intro j hjr
    by_cases hji : j = i
    · subst j
      simp only [EFXFourThird.swapFree, ite_true]
      rw [Finset.card_insert_of_notMem hgErase,
        Finset.card_erase_of_mem ha, h.pairs i hir]
    · simpa [EFXFourThird.swapFree, hji] using h.pairs j hjr

theorem Frame.mark_not_mate {e X r F} (h : Frame e X r F)
    (a : Agent → Good) (ha : ∀ i, a i ∈ X i) (i j : Agent) :
    a j ∉ (X i).erase (a i) := by
  intro hm
  have hji : j = i := h.inventory.owner_unique (ha j) (Finset.mem_of_mem_erase hm)
  subst j
  exact (Finset.mem_erase.mp hm).1 rfl

theorem Frame.markShift {e X r F} (h : Frame e X r F)
    (a : Agent → Good) (ha : ∀ i, a i ∈ X i)
    (σ : Equiv.Perm Agent) (hfix : σ r = r) :
    Frame e (EFXFourThird.markShift X a σ) r F := by
  have haInj : Function.Injective a := by
    intro i j hh
    exact h.inventory.owner_unique (ha i) (hh.symm ▸ ha j)
  constructor
  · constructor
    · intro g hg i hi
      rcases Finset.mem_insert.mp hi with hh | hm
      · exact h.inventory.free g hg (σ i) (hh.symm ▸ ha (σ i))
      · exact h.inventory.free g hg i (Finset.mem_of_mem_erase hm)
    · intro x hx
      by_cases hmark : ∃ j, x = a j
      · obtain ⟨j, rfl⟩ := hmark
        refine ⟨σ.symm j, by simp [EFXFourThird.markShift], ?_⟩
        intro i hi
        have he : a j = a (σ i) :=
          (Finset.mem_insert.mp hi).resolve_right (h.mark_not_mate a ha i j)
        apply σ.injective
        simpa using (haInj he).symm
      · have hnot : ∀ i, x ≠ a i := fun i he => hmark ⟨i, he⟩
        have hmem : ∀ i, x ∈ EFXFourThird.markShift X a σ i ↔ x ∈ X i := by
          intro i
          constructor
          · intro hm
            exact Finset.mem_of_mem_erase
              ((Finset.mem_insert.mp hm).resolve_left (hnot (σ i)))
          · intro hi
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hnot i, hi⟩)
        obtain ⟨i, hi, hu⟩ := h.inventory.owned x hx
        exact ⟨i, (hmem i).mpr hi, fun j hj => hu j ((hmem j).mp hj)⟩
  · exact h.free_card
  · change insert (a (σ r)) ((X r).erase (a r)) = {e}
    rw [hfix, Finset.insert_erase (ha r), h.bare]
  · intro i hir
    unfold EFXFourThird.markShift
    rw [Finset.card_insert_of_notMem (h.mark_not_mate a ha i (σ i)),
      Finset.card_erase_of_mem (ha i), h.pairs i hir]

theorem pair_repr (S : Finset Good) (hc : S.card = 2) {a : Good} (ha : a ∈ S) :
    ∃ b, a ≠ b ∧ S = {a,b} := by
  have hsize : (S.erase a).card = 1 := by rw [Finset.card_erase_of_mem ha, hc]
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hsize
  have hbm : b ∈ S.erase a := by simp [hb]
  exact ⟨b, (Finset.mem_erase.mp hbm).1.symm,
    by rw [← hb, Finset.insert_erase ha]⟩

structure Maximum (v : Valuation) (e : Good) (f : Agent → ℝ)
    (X0 X : Agent → Finset Good) (r : Agent) (F : Finset Good) : Prop where
  seed : LocalSeven v e f X r F
  above : ∀ i, value v i (X0 i) ≤ value v i (X i)
  maximal : ∀ Y s G, LocalSeven v e f Y s G →
    (∀ i, value v i (X0 i) ≤ value v i (Y i)) →
    totalReceipt v Y ≤ totalReceipt v X

theorem exists_maximum {v e f X0 r0 F0}
    (h0 : LocalSeven v e f X0 r0 F0) :
    ∃ X r F, Maximum v e f X0 X r F := by
  classical
  let T := (Agent → Finset Good) × Agent × Finset Good
  letI : Fintype T := Fintype.ofFinite _
  let valid (c : T) := LocalSeven v e f c.1 c.2.1 c.2.2 ∧
    ∀ i, value v i (X0 i) ≤ value v i (c.1 i)
  let C : Finset T := Finset.univ.filter valid
  have hC : C.Nonempty := ⟨(X0,r0,F0), by simp [C, valid, h0]⟩
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image C (fun c => totalReceipt v c.1) hC
  have hdata : valid c := (Finset.mem_filter.mp hc).2
  refine ⟨c.1, c.2.1, c.2.2, hdata.1, hdata.2, ?_⟩
  intro Y s G hY hAbove
  exact hmax (Y,s,G) (by simp [C, valid, hY, hAbove])

theorem no_strict_pareto {v e f X0 X r F}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : Maximum v e f X0 X r F)
    {Y : Agent → Finset Good} {s : Agent} {G : Finset Good}
    (hY : Frame e Y s G)
    (hweak : ∀ i, value v i (X i) ≤ value v i (Y i))
    (hstrict : ∃ i, value v i (X i) < value v i (Y i)) : False := by
  have hy := hY.toLocal hn hf (fun i => (hm.seed.floor i).trans (hweak i))
  have hbound := hm.maximal Y s G hy (fun i => (hm.above i).trans (hweak i))
  obtain ⟨i, hi⟩ := hstrict
  have hsum : totalReceipt v X < totalReceipt v Y := by
    unfold totalReceipt
    apply Finset.sum_lt_sum (fun j _ => hweak j)
    exact ⟨i, Finset.mem_univ i, hi⟩
  exact (not_lt_of_ge hbound) hsum

theorem free_price_le_own_atom {v e f X0 X r F}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : Maximum v e f X0 X r F)
    {i : Agent} (hir : i ≠ r) {a g : Good}
    (ha : a ∈ X i) (hg : g ∈ F) : v i g ≤ v i a := by
  by_contra! hgt
  let Y := EFXFourThird.swapFree X i a g
  have hframe := (Frame.ofLocal hm.seed).swapFree hir ha hg
  have hweak : ∀ j, value v j (X j) ≤ value v j (Y j) := by
    intro j
    by_cases hji : j = i
    · subst j
      simp only [Y, EFXFourThird.swapFree, ite_true]
      rw [value_insert _ _ _ _ (by
        intro hh; exact hm.seed.inventory.free g hg i (Finset.mem_of_mem_erase hh))]
      have hv := value_erase v i a (X i) ha
      linarith
    · simp [Y, EFXFourThird.swapFree, hji]
  apply no_strict_pareto hn hf hm hframe hweak
  refine ⟨i, ?_⟩
  simp only [EFXFourThird.swapFree, ite_true]
  rw [value_insert _ _ _ _ (by
    intro hh; exact hm.seed.inventory.free g hg i (Finset.mem_of_mem_erase hh))]
  have hv := value_erase v i a (X i) ha
  linarith

theorem mate_price_le {v e f X0 X r F}
    (hn : Nonnegative v) (hf : IsLocalFloor v e f)
    (hm : Maximum v e f X0 X r F) {i : Agent} (hir : i ≠ r)
    {a g : Good} (ha : a ∈ X i) (hg : g ∈ F) :
    v i g ≤ value v i ((X i).erase a) := by
  obtain ⟨b, hab, hpair⟩ := pair_repr (X i) (hm.seed.pairs i hir) ha
  have hb : b ∈ X i := by simp [hpair]
  simpa [hpair, hab, value] using free_price_le_own_atom hn hf hm hir hb hg

end Pro4AllShared.Seven
