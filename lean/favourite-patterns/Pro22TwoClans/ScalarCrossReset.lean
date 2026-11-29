import Pro22TwoClans.ScalarReset

/-!
# Crossed scalar resets with distinct free physical lows

Physical path and inventory arguments for the two-source part of the
pinned four-used restoration. No alternative existence theorem is imported.
                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem scalar_simple_path_of_reach
    {w : Valuation} {X : Agent → Finset Good} {s i : Agent}
    (hr : Relation.ReflTransGen (StrictWholeEnvy w X) s i) :
    ∃ L : List Agent, (s :: L).Nodup ∧
      List.IsChain (StrictWholeEnvy w X) (s :: L) ∧ L.getLastD s = i := by
  by_cases hsi : s = i
  · subst i
    exact ⟨[],by simp,by simp,by simp⟩
  · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hr with he | hp
    · exact False.elim (hsi he.symm)
    · exact simple_chain_of_transGen hp hsi

theorem scalar_path_last_mem (s : Agent) (L : List Agent) :
    L.getLastD s ∈ s :: L := by
  induction L generalizing s with
  | nil => simp
  | cons t L ih =>
    simp only [List.getLastD_cons]
    exact List.mem_cons.mpr (Or.inr (ih t))

theorem scalar_path_reaches_member
    (R : Agent → Agent → Prop) (s : Agent) (L : List Agent)
    (hc : List.IsChain R (s :: L)) (i : Agent) (hi : i ∈ s :: L) :
    Relation.ReflTransGen R s i ∧ Relation.ReflTransGen R i (L.getLastD s) := by
  induction L generalizing s i with
  | nil =>
    have his : i = s := by simpa using hi
    subst i
    exact ⟨Relation.ReflTransGen.refl,Relation.ReflTransGen.refl⟩
  | cons t L ih =>
    obtain ⟨hst,htail⟩ := List.isChain_cons_cons.mp hc
    rcases List.mem_cons.mp hi with his | hit
    · subst i
      have hr := (ih (s := t) (i := t) htail (List.mem_cons_self)).2
      exact ⟨Relation.ReflTransGen.refl,by
        simpa only [List.getLastD_cons] using (Relation.ReflTransGen.single hst).trans hr⟩
    · obtain ⟨hfirst,hlast⟩ := ih (s := t) (i := i) htail hit
      exact ⟨(Relation.ReflTransGen.single hst).trans hfirst,by
        simpa only [List.getLastD_cons] using hlast⟩

private theorem scalar_perm_maps_support
    (e : Equiv.Perm Agent) (P : List Agent)
    (hfix : ∀ i, i ∉ P → e i = i) (i : Agent) (hi : i ∈ P) : e i ∈ P := by
  by_contra hno
  have hh : e i = i := e.injective (hfix (e i) hno)
  exact hno (hh.symm ▸ hi)

/-- Two vertex-disjoint old paths can return the two opposite source
packets at their endpoints. Every other row receives its old successor. -/
theorem crossed_scalar_path_permutation
    (w : Valuation) (X : Agent → Finset Good)
    (s t : Agent) (L M : List Agent)
    (hL : (s :: L).Nodup) (hM : (t :: M).Nodup)
    (hcL : List.IsChain (StrictWholeEnvy w X) (s :: L))
    (hcM : List.IsChain (StrictWholeEnvy w X) (t :: M))
    (hdis : ∀ i, i ∈ s :: L → i ∉ t :: M) :
    ∃ e : Equiv.Perm Agent,
      e (L.getLastD s) = t ∧ e (M.getLastD t) = s ∧
      ∀ i, i ≠ L.getLastD s → i ≠ M.getLastD t →
        value w i (X i) ≤ value w i (X (e i)) := by
  classical
  let e1 := pathPerm s L
  let e2 := pathPerm t M
  let e := (e1.trans e2).trans (Equiv.swap s t)
  have hdis' (i : Agent) (hi : i ∈ t :: M) : i ∉ s :: L := by
    intro hh
    exact hdis i hh hi
  have hs : s ∉ t :: M := hdis s (List.mem_cons_self)
  have ht : t ∉ s :: L := hdis' t (List.mem_cons_self)
  have hlastL : e1 (L.getLastD s) = s := pathPerm_last s L
  have hlastM : e2 (M.getLastD t) = t := pathPerm_last t M
  have he1 (i : Agent) (hi : i ∈ s :: L) : e1 i ∈ s :: L :=
    scalar_perm_maps_support e1 (s :: L) (pathPerm_fix_outside s L) i hi
  have he2 (i : Agent) (hi : i ∈ t :: M) : e2 i ∈ t :: M :=
    scalar_perm_maps_support e2 (t :: M) (pathPerm_fix_outside t M) i hi
  refine ⟨e,?_,?_,?_⟩
  · simp only [e,Equiv.trans_apply]
    rw [hlastL]
    change Equiv.swap s t (pathPerm t M s) = t
    rw [pathPerm_fix_outside t M s hs,Equiv.swap_apply_left]
  · simp only [e,Equiv.trans_apply]
    have hno : M.getLastD t ∉ s :: L :=
      hdis' _ (scalar_path_last_mem t M)
    change Equiv.swap s t (e2 (pathPerm s L (M.getLastD t))) = s
    rw [pathPerm_fix_outside s L _ hno,hlastM,Equiv.swap_apply_right]
  · intro i hiL hiM
    by_cases hi : i ∈ s :: L
    · have hi2 : e1 i ∉ t :: M := hdis _ (he1 i hi)
      have hneS : e1 i ≠ s := fun hh => hiL (e1.injective (hh.trans hlastL.symm))
      have hneT : e1 i ≠ t := by
        intro hh
        exact ht (hh ▸ he1 i hi)
      have heq : e i = e1 i := by
        simp only [e,Equiv.trans_apply]
        change Equiv.swap s t (pathPerm t M (e1 i)) = e1 i
        rw [pathPerm_fix_outside t M _ hi2,
          Equiv.swap_apply_of_ne_of_ne hneS hneT]
      rw [heq]
      exact (pathPerm_strict_before_last w X s L hL hcL i hi hiL).le
    by_cases hj : i ∈ t :: M
    · have hj1 : e2 i ∉ s :: L := hdis' _ (he2 i hj)
      have hneS : e2 i ≠ s := by
        intro hh
        exact hs (hh ▸ he2 i hj)
      have hneT : e2 i ≠ t := fun hh => hiM (e2.injective (hh.trans hlastM.symm))
      have heq : e i = e2 i := by
        simp only [e,Equiv.trans_apply]
        change Equiv.swap s t (e2 (pathPerm s L i)) = e2 i
        rw [pathPerm_fix_outside s L i hi,Equiv.swap_apply_of_ne_of_ne hneS hneT]
      rw [heq]
      exact (pathPerm_strict_before_last w X t M hM hcM i hj hiM).le
    · have hneS : i ≠ s := fun hh => hi (List.mem_cons.mpr (Or.inl hh))
      have hneT : i ≠ t := fun hh => hj (List.mem_cons.mpr (Or.inl hh))
      have heq : e i = i := by
        simp only [e,Equiv.trans_apply]
        change Equiv.swap s t (pathPerm t M (pathPerm s L i)) = i
        rw [pathPerm_fix_outside s L i hi,pathPerm_fix_outside t M i hj,
          Equiv.swap_apply_of_ne_of_ne hneS hneT]
      rw [heq]

/-- Concrete two-packet turnover. Distinct free physical lows keep the
two proposed reset packets disjoint even when their reset depths differ. -/
theorem deliver_two_scalar_packets
    (w : Valuation) (B : Finset Good) (X : Agent → Finset Good)
    (hX : PartialCoreState B X) (hE : LiteralEFX w X)
    (s t i j : Agent) (hij : i ≠ j) (e : Equiv.Perm Agent)
    (hei : e i = s) (hej : e j = t)
    (Q R : Finset Good) (q r : Good) (hqr : q ≠ r)
    (hq : ∀ k, q ∉ X k) (hr : ∀ k, r ∉ X k)
    (hQ : Q ⊆ insert q (X s)) (hR : R ⊆ insert r (X t))
    (hQc : ∃! c, c ∈ B ∧ c ∈ Q) (hRc : ∃! c, c ∈ B ∧ c ∈ R)
    (hkeepQ : ∀ g ∈ B, g ∈ X s → g ∈ Q)
    (hkeepR : ∀ g ∈ B, g ∈ X t → g ∈ R)
    (hsizeQ : Q.card ≤ (X s).card) (hsizeR : R.card ≤ (X t).card)
    (hheadQ : OldPaidHeads w X Q) (hheadR : OldPaidHeads w X R)
    (hgainQ : value w i (X i) < value w i Q)
    (hgainR : value w j (X j) < value w j R)
    (hother : ∀ k, k ≠ i → k ≠ j → value w k (X k) ≤ value w k (X (e k))) :
    ∃ Y, PartialCoreState B Y ∧ LiteralEFX w Y ∧ physicalLoad Y ≤ physicalLoad X ∧
      (∀ k, value w k (X k) ≤ value w k (Y k)) ∧
      value w i (X i) < value w i (Y i) := by
  classical
  let Y0 := deliverPacket X e i Q
  let Y := deliverPacket Y0 (Equiv.refl Agent) j R
  have hY0 : PartialCoreState B Y0 :=
    deliverPacket_state hX s i e hei Q q hq hQ hQc hkeepQ
  have hj0 : Y0 j = X t := by simp [Y0,deliverPacket,hij.symm,hej]
  have hrQ : r ∉ Q := by
    intro hg
    rcases Finset.mem_insert.mp (hQ hg) with hh | hh
    · exact hqr hh.symm
    · exact hr s hh
  have hr0 (k : Agent) : r ∉ Y0 k := by
    by_cases hk : k = i
    · subst k
      simpa [Y0,deliverPacket] using hrQ
    · simpa [Y0,deliverPacket,hk] using hr (e k)
  have hR0 : R ⊆ insert r (Y0 j) := by simpa [hj0] using hR
  have hkeepR0 : ∀ g ∈ B, g ∈ Y0 j → g ∈ R := by
    simpa [hj0] using hkeepR
  have hY : PartialCoreState B Y :=
    deliverPacket_state hY0 j j (Equiv.refl Agent) rfl R r hr0 hR0 hRc hkeepR0
  have hload0 : physicalLoad Y0 ≤ physicalLoad X := deliverPacket_load X s i e hei Q hsizeQ
  have hload : physicalLoad Y ≤ physicalLoad Y0 :=
    deliverPacket_load Y0 j j (Equiv.refl Agent) rfl R (by simpa [hj0] using hsizeR)
  have hYi : Y i = Q := by simp [Y,Y0,deliverPacket,hij]
  have hYj : Y j = R := by simp [Y,deliverPacket]
  have hYother (k : Agent) (hki : k ≠ i) (hkj : k ≠ j) :
      Y k = X (e k) := by simp [Y,Y0,deliverPacket,hki,hkj]
  have hgains (k : Agent) : value w k (X k) ≤ value w k (Y k) := by
    by_cases hki : k = i
    · subst k
      simpa [hYi] using hgainQ.le
    by_cases hkj : k = j
    · subst k
      simpa [hYj] using hgainR.le
    · rw [hYother k hki hkj]
      exact hother k hki hkj
  refine ⟨Y,hY,?_,hload.trans hload0,hgains,by simpa [hYi] using hgainQ⟩
  intro k l g hg
  by_cases hli : l = i
  · subst l
    rw [hYi] at hg ⊢
    exact (hheadQ k g hg).trans (hgains k)
  by_cases hlj : l = j
  · subst l
    rw [hYj] at hg ⊢
    exact (hheadR k g hg).trans (hgains k)
  · rw [hYother l hli hlj] at hg ⊢
    exact (hE k (e l) g hg).trans (hgains k)

theorem scalar_reset_packet_geometry
    (B : Finset Good) (X : Agent → Finset Good) (hX : PartialCoreState B X)
    (s : Agent) (c q : Good) (A Z : Finset Good)
    (hpacket : X s = insert c A) (hcA : c ∉ A) (hqc : q ≠ c)
    (hcB : c ∈ B) (hq : ∀ j, q ∉ X j) (hqB : q ∉ B)
    (hZA : Z ⊆ A) (hsmall : Z.card < A.card) :
    (insert c (insert q Z) ⊆ insert q (X s)) ∧
      (∃! a, a ∈ B ∧ a ∈ insert c (insert q Z)) ∧
      (∀ g ∈ B, g ∈ X s → g ∈ insert c (insert q Z)) ∧
      (insert c (insert q Z)).card ≤ (X s).card := by
  classical
  have hqA : q ∉ A := by
    intro h
    exact hq s (by rw [hpacket]; exact Finset.mem_insert_of_mem h)
  have hcZ : c ∉ Z := fun h => hcA (hZA h)
  have hqZ : q ∉ Z := fun h => hqA (hZA h)
  have hstock : insert c (insert q Z) ⊆ insert q (X s) := by
    intro g hg
    rw [hpacket]
    simp only [Finset.mem_insert] at hg ⊢
    rcases hg with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (hZA h))
  refine ⟨hstock,?_,?_,?_⟩
  · refine ⟨c,⟨hcB,by simp⟩,?_⟩
    intro a ha
    have haOld : a ∈ X s := by
      rcases Finset.mem_insert.mp (hstock ha.2) with h | h
      · exact False.elim (hqB (h ▸ ha.1))
      · exact h
    exact (hX.cores s).unique ⟨ha.1,haOld⟩ ⟨hcB,by simp [hpacket]⟩
  · intro g hg hgX
    have heq : g = c := (hX.cores s).unique ⟨hg,hgX⟩ ⟨hcB,by simp [hpacket]⟩
    simp [heq]
  · rw [hpacket,Finset.card_insert_of_notMem hcA,
      Finset.card_insert_of_notMem (by simp [hqc.symm,hcZ]),
      Finset.card_insert_of_notMem hqZ]
    omega

/-- An unpaid source append supplies a concrete physically valid reset,
with its own-source reachability excluded by the receipt maximum. -/
theorem CoreBoundedMaximum.reset_of_unpaid_append
    {w : Valuation} {B : Finset Good} {lower : Agent → ℝ}
    {bound : ℕ} {X : Agent → Finset Good}
    (hm : CoreBoundedMaximum w B lower bound X) (hn : Nonnegative w)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c)
    (s : Agent) (hs : SeedSource w X s) (q : Good) (hq : ∀ i, q ∉ X i)
    (hbad : ¬ OldPaidHeads w X (insert q (X s))) :
    ∃ Q i, Q ⊆ insert q (X s) ∧
      (∃! c, c ∈ B ∧ c ∈ Q) ∧
      (∀ g ∈ B, g ∈ X s → g ∈ Q) ∧ Q.card ≤ (X s).card ∧
      OldPaidHeads w X Q ∧ value w i (X i) < value w i Q ∧
      ¬ Relation.ReflTransGen (StrictWholeEnvy w X) s i := by
  classical
  unfold OldPaidHeads at hbad
  push_neg at hbad
  obtain ⟨j,g,hg,hfail⟩ := hbad
  obtain ⟨c,hc,_⟩ := hm.eligible.1.cores s
  let A := (X s).erase c
  have hpacket : X s = insert c A := (Finset.insert_erase hc.2).symm
  have hcA : c ∉ A := Finset.notMem_erase _ _
  have hqA : q ∉ A := fun h => hq s (Finset.mem_of_mem_erase h)
  have hqc : q ≠ c := fun h => hq s (h.symm ▸ hc.2)
  have hqB : q ∉ B := hm.eligible.1.free_not_core hq
  have hsource (i : Agent) : value w i (X s) ≤ value w i (X i) :=
    le_of_not_gt (hs i)
  obtain ⟨Z,hZA,hsmall,hdesire,hheads⟩ := exists_literal_source_reset
    w hn X s c q A hpacket hcA hqA hqc (fun i => hpremium i c hc.1 q hqB)
    hsource ⟨j,g,hg,hfail⟩
  obtain ⟨i,hi⟩ := hdesire
  obtain ⟨hstock,hcores,hkeep,hsize⟩ := scalar_reset_packet_geometry B X hm.eligible.1
    s c q A Z hpacket hcA hqc hc.1 hq hqB hZA hsmall
  exact ⟨insert c (insert q Z),i,hstock,hcores,hkeep,hsize,hheads,hi,
    hm.no_reachable_reset s i c q A Z hpacket hcA hqc hc.1 hq hqB hZA hsmall hi hheads⟩

/-- The entire two-source restoration obstruction is eliminated: two
different free physical lows cannot both have an unpaid source append. -/
theorem CoreBoundedMaximum.two_sources_append_heads
    {w : Valuation} {B : Finset Good} {lower : Agent → ℝ}
    {bound : ℕ} {X : Agent → Finset Good}
    (hm : CoreBoundedMaximum w B lower bound X) (hn : Nonnegative w)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c)
    (s t : Agent) (hs : SeedSource w X s) (ht : SeedSource w X t)
    (honly : ∀ u, SeedSource w X u → u = s ∨ u = t)
    (q r : Good) (hqr : q ≠ r) (hq : ∀ i, q ∉ X i) (hr : ∀ i, r ∉ X i) :
    OldPaidHeads w X (insert q (X s)) ∨ OldPaidHeads w X (insert r (X t)) := by
  classical
  by_cases hsq : OldPaidHeads w X (insert q (X s))
  · exact Or.inl hsq
  by_cases htr : OldPaidHeads w X (insert r (X t))
  · exact Or.inr htr
  obtain ⟨Q,i,hQ,hQc,hkeepQ,hsizeQ,hheadQ,hgainQ,hnoS⟩ :=
    hm.reset_of_unpaid_append hn hpremium s hs q hq hsq
  obtain ⟨R,j,hR,hRc,hkeepR,hsizeR,hheadR,hgainR,hnoT⟩ :=
    hm.reset_of_unpaid_append hn hpremium t ht r hr htr
  have hti : Relation.ReflTransGen (StrictWholeEnvy w X) t i := by
    obtain ⟨u,hu,hui⟩ := hm.some_source_reaches i
    rcases honly u hu with hh | hh
    · subst u
      exact False.elim (hnoS hui)
    · simpa [hh] using hui
  have hsj : Relation.ReflTransGen (StrictWholeEnvy w X) s j := by
    obtain ⟨u,hu,huj⟩ := hm.some_source_reaches j
    rcases honly u hu with hh | hh
    · simpa [hh] using huj
    · subst u
      exact False.elim (hnoT huj)
  obtain ⟨L,hL,hcL,hlL⟩ := scalar_simple_path_of_reach hsj
  obtain ⟨M,hM,hcM,hlM⟩ := scalar_simple_path_of_reach hti
  have hdis (k : Agent) (hk : k ∈ s :: L) : k ∉ t :: M := by
    intro hk'
    have hsk := (scalar_path_reaches_member (StrictWholeEnvy w X) s L hcL k hk).1
    have hki := (scalar_path_reaches_member (StrictWholeEnvy w X) t M hcM k hk').2
    rw [hlM] at hki
    exact hnoS (hsk.trans hki)
  have hjL : j ∈ s :: L := hlL ▸ scalar_path_last_mem s L
  have hiM : i ∈ t :: M := hlM ▸ scalar_path_last_mem t M
  have hij : i ≠ j := by
    intro hh
    exact hdis j hjL (hh ▸ hiM)
  obtain ⟨e,heL,heM,hother⟩ :=
    crossed_scalar_path_permutation w X s t L M hL hM hcL hcM hdis
  have hei : e i = s := by simpa only [hlM] using heM
  have hej : e j = t := by simpa only [hlL] using heL
  have hothers (k : Agent) (hki : k ≠ i) (hkj : k ≠ j) :
      value w k (X k) ≤ value w k (X (e k)) := by
    apply hother k
    · simpa only [hlL] using hkj
    · simpa only [hlM] using hki
  obtain ⟨Y,hY,hE,hload,hgains,hstrict⟩ := deliver_two_scalar_packets
    w B X hm.eligible.1 hm.eligible.2.1 s t i j hij e hei hej Q R q r hqr hq hr
    hQ hR hQc hRc hkeepQ hkeepR hsizeQ hsizeR hheadQ hheadR hgainQ hgainR hothers
  exact False.elim
    (hm.no_strict_receipt hY hE (hload.trans hm.eligible.2.2.1) hgains ⟨i,hstrict⟩)

theorem PartialCoreState.two_free
    {B : Finset Good} {X : Agent → Finset Good} (hX : PartialCoreState B X)
    (hload : physicalLoad X ≤ 7) :
    ∃ q r : Good, q ≠ r ∧ (∀ i, q ∉ X i) ∧ ∀ i, r ∉ X i := by
  classical
  let U := (Finset.univ : Finset Agent).biUnion X
  let F := (Finset.univ : Finset Good) \ U
  have hU : U.card = physicalLoad X := hX.union_card
  have hsize : 2 ≤ F.card := by
    dsimp [F]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U),hU]
    simp only [Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨T,_,hTF,hT⟩ := Finset.exists_subsuperset_card_eq
    (Finset.empty_subset F) (by simp : (∅ : Finset Good).card ≤ 2) hsize
  obtain ⟨q,r,hqr,hpair⟩ := Finset.card_eq_two.mp hT
  have free (g : Good) (hg : g ∈ T) (i : Agent) : g ∉ X i := by
    intro hi
    exact (Finset.mem_sdiff.mp (hTF hg)).2
      (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,hi⟩)
  exact ⟨q,r,hqr,free q (by simp [hpair]),free r (by simp [hpair])⟩

/-- Restoring to exactly four used lows in the full two-source sector of
the bounded seven-good selector. No restoration callback is an input. -/
theorem CoreBoundedMaximum.two_sources_restore_four
    {w : Valuation} {B : Finset Good} {lower : Agent → ℝ}
    {X : Agent → Finset Good}
    (hm : CoreBoundedMaximum w B lower 7 X) (hn : Nonnegative w)
    (hpremium : ∀ i c, c ∈ B → ∀ q, q ∉ B → w i q ≤ w i c)
    (s t : Agent) (hs : SeedSource w X s) (ht : SeedSource w X t)
    (honly : ∀ u, SeedSource w X u → u = s ∨ u = t) :
    ∃ Y, PartialCoreState B Y ∧ LiteralEFX w Y ∧ physicalLoad Y = 8 ∧
      ∀ i, value w i (X i) ≤ value w i (Y i) := by
  obtain ⟨q,r,hqr,hq,hr⟩ := hm.eligible.1.two_free hm.eligible.2.2.1
  have finish (u : Agent) (g : Good) (hg : ∀ i, g ∉ X i)
      (hheads : OldPaidHeads w X (insert g (X u))) :
      ∃ Y, PartialCoreState B Y ∧ LiteralEFX w Y ∧ physicalLoad Y = 8 ∧
        ∀ i, value w i (X i) ≤ value w i (Y i) := by
    have hstate := hm.eligible.1.append u g hg
    have hefx := append_literalEFX_of_old_paid_heads w hn X hm.eligible.2.1 u g (hg u) hheads
    have hload := physicalLoad_append X u g (hg u)
    have hgains := append_receipt_mono w hn X u g (hg u)
    have height : physicalLoad X = 7 := by
      by_contra hne
      have hl : physicalLoad (appendFree X u g) ≤ 7 := by
        have := hm.eligible.2.2.1
        omega
      exact hm.no_more_labels hstate hefx hl hgains (by omega)
    exact ⟨appendFree X u g,hstate,hefx,by omega,hgains⟩
  rcases hm.two_sources_append_heads hn hpremium s t hs ht honly q r hqr hq hr with h | h
  · exact finish s q hq h
  · exact finish t r hr h

end Pro22TwoClans
