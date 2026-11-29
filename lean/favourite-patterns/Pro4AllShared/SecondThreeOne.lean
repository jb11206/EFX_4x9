import Pro4AllShared.Basic
import Pro4AllShared.Threshold
import Pro4AllShared.RowPerturbation

/-!
# The 3+1 physical second-favourite pattern

UNCHECKED SOURCE: this file has not been run through the pinned Lean compiler.
It follows section D of the pinned all-shared hand proof. The final theorem
takes the asymmetric threshold master explicitly and concrete original-price
no-entry inequalities; it assumes no all-shared existence conclusion.

The width-five argument uses minimality directly. If the outsider has a
weak pure pair, its small row lift supplies a same-sponsor width-four system.
Otherwise every paid pair contains the outsider's physical second label.
Any disjoint paid triple is pure, and the original no-entry invoices force
its sponsor and the pair's sponsor to be the outsider.
-/

namespace Pro4AllShared

open EFXFourThird EFXThirdMethod.Foundation

/-- The six physical labels outside the common favourite and the two
different second-favourite labels. -/
def threeOnePure (e h g : Good) : Finset Good :=
  Finset.univ \ {e, h, g}

@[simp] theorem mem_threeOnePure (e h g t : Good) :
    t ∈ threeOnePure e h g ↔ t ≠ e ∧ t ≠ h ∧ t ≠ g := by
  simp [threeOnePure, and_assoc]

theorem threeOnePure_card
    {e h g : Good} (heh : e ≠ h) (heg : e ≠ g) (hhg : h ≠ g) :
    (threeOnePure e h g).card = 6 := by
  unfold threeOnePure
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp [heh, heg, hhg]

theorem threeOnePure_subset_residue (e h g : Good) :
    threeOnePure e h g ⊆ thresholdResidue e h := by
  intro t ht
  have hs := (mem_threeOnePure e h g t).mp ht
  exact (mem_thresholdResidue e h t).mpr ⟨hs.1, hs.2.1⟩

theorem threeOnePure_of_residue_avoids
    {e h g : Good} {S : Finset Good}
    (hS : S ⊆ thresholdResidue e h) (hg : g ∉ S) :
    S ⊆ threeOnePure e h g := by
  intro t ht
  have hs := (mem_thresholdResidue e h t).mp (hS ht)
  refine (mem_threeOnePure e h g t).mpr ⟨hs.1, hs.2, ?_⟩
  intro htg
  exact hg (htg ▸ ht)

/-- The actual majority floor is h; the outsider's actual floor is g. -/
def threeOneFloor (v : Valuation) (h g : Good) (o : Agent) : Agent → ℝ :=
  fun i => v i (if i = o then g else h)

@[simp] theorem threeOneFloor_self
    (v : Valuation) (h g : Good) (o : Agent) :
    threeOneFloor v h g o o = v o g := by
  simp [threeOneFloor]

theorem threeOneFloor_other
    (v : Valuation) (h g : Good) (o i : Agent) (hi : i ≠ o) :
    threeOneFloor v h g o i = v i h := by
  simp [threeOneFloor, hi]

/-- Exact original-price consequences of failure of the local entry.
The second invoice includes the pure-pair case as well as a g-containing
pair, so it is phrased directly for every disjoint pair in the seven-label
threshold residue. None of these fields is an allocation-existence premise. -/
structure ThreeOneNoEntryInvoices
    (v : Valuation) (e h g : Good) (o : Agent) : Prop where
  majority_pair :
    ∀ i : Agent, i ≠ o →
      ∀ W : Finset Good, W ⊆ threeOnePure e h g → W.card = 2 →
        value v i W < v i h
  outsider_cross :
    ∀ W : Finset Good, W ⊆ threeOnePure e h g →
      (W.card = 2 ∨ W.card = 3) → v o g ≤ value v o W →
      ∀ i : Agent, i ≠ o →
        ∀ P : Finset Good, P ⊆ thresholdResidue e h → P.card = 2 →
          Disjoint W P → value v i P < v i h
  majority_triple :
    (∀ W : Finset Good, W ⊆ threeOnePure e h g → W.card = 2 →
      value v o W < v o g) →
    ∀ i : Agent, i ≠ o →
      ∀ W : Finset Good, W ⊆ threeOnePure e h g → W.card = 3 →
        value v i W < v i h

theorem three_one_asymmetric_context
    {v : Valuation} {e h g : Good} {o : Agent}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hm : ∀ i, i ≠ o → SecondFavorite v e i h)
    (ho : SecondFavorite v e o g) :
    AsymmetricContext v e h o (threeOneFloor v h g o) := by
  obtain ⟨i, hi⟩ := exists_ne o
  refine ⟨hn, (hm i hi).1.symm, he, ?_, ?_, ?_⟩
  · intro j
    exact he j (if j = o then g else h)
  · intro j t hte
    by_cases hj : j = o
    · subst j
      simpa [threeOneFloor] using ho.2 t hte
    · simpa [threeOneFloor, hj] using (hm j hj).2 t hte
  · intro j hj
    simp [threeOneFloor, hj]

/-- A majority paid packet after the outsider-only lift has exactly its
original majority strict-price inequality. -/
theorem threeOne_lift_paid_majority
    {v : Valuation} {h g : Good} {o i : Agent} {ε : ℝ} {S : Finset Good}
    (hi : i ≠ o)
    (hp : StrictPaid (liftRow v o ε)
      (threeOneFloor (liftRow v o ε) h g o) i S) :
    v i h < value v i S := by
  change liftRow v o ε i (if i = o then g else h) <
    value (liftRow v o ε) i S at hp
  rw [if_neg hi, liftRow_other v o ε i h hi,
    liftRow_bundle_other v o ε i S hi] at hp
  exact hp

/-- An original weak outsider pure pair creates a same-outsider width-four
system after every positive lift. The extra pair is the actual {g,u}, with
u chosen outside the original pair. This works when u originally costs zero. -/
theorem threeOne_lift_has_width_four
    {v : Valuation} {e h g : Good} {o : Agent} {ε : ℝ}
    (hn : Nonnegative v)
    (heh : e ≠ h) (heg : e ≠ g) (hhg : h ≠ g) (hε : 0 < ε)
    {W : Finset Good}
    (hWL : W ⊆ threeOnePure e h g) (hWcard : W.card = 2)
    (hweak : v o g ≤ value v o W) :
    ∃ P Q : Finset Good,
      PaidBanks (liftRow v o ε) (threeOneFloor (liftRow v o ε) h g o)
        (thresholdResidue e h) o o P Q ∧ P.card + Q.card = 4 := by
  classical
  have hremCard : (threeOnePure e h g \ W).card = 4 := by
    rw [Finset.card_sdiff_of_subset hWL, threeOnePure_card heh heg hhg, hWcard]
  have hrem : (threeOnePure e h g \ W).Nonempty :=
    Finset.card_pos.mp (by omega)
  obtain ⟨u, hu⟩ := hrem
  have huL : u ∈ threeOnePure e h g := (Finset.mem_sdiff.mp hu).1
  have huW : u ∉ W := (Finset.mem_sdiff.mp hu).2
  have hug : u ≠ g := ((mem_threeOnePure e h g u).mp huL).2.2
  have hgu : g ≠ u := hug.symm
  have hgW : g ∉ W := by
    intro hg
    exact ((mem_threeOnePure e h g g).mp (hWL hg)).2.2 rfl
  have hgR : g ∈ thresholdResidue e h :=
    (mem_thresholdResidue e h g).mpr ⟨heg.symm, hhg.symm⟩
  have huR : u ∈ thresholdResidue e h :=
    threeOnePure_subset_residue e h g huL
  have hGUsub : ({g, u} : Finset Good) ⊆ thresholdResidue e h := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hgR
    · exact huR
  have hGUcard : ({g, u} : Finset Good).card = 2 := by
    simp [hgu]
  have hdis : Disjoint W ({g, u} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro t htW ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hgW htW
    · exact huW htW
  have hWpaid : StrictPaid (liftRow v o ε)
      (threeOneFloor (liftRow v o ε) h g o) o W := by
    simpa [StrictPaid, threeOneFloor] using
      (liftRow_weak_paid_strict (v := v) (o := o) (ε := ε) (g := g) (S := W)
        hε (by omega) hweak)
  have hGUweak : v o g ≤ value v o ({g, u} : Finset Good) := by
    simpa [value, hgu] using
      (le_add_of_nonneg_right (hn o u) : v o g ≤ v o g + v o u)
  have hGUpaid : StrictPaid (liftRow v o ε)
      (threeOneFloor (liftRow v o ε) h g o) o ({g, u} : Finset Good) := by
    simpa [StrictPaid, threeOneFloor] using
      (liftRow_weak_paid_strict (v := v) (o := o) (ε := ε) (g := g)
        (S := ({g, u} : Finset Good)) hε (by omega) hGUweak)
  have hWR : W ⊆ thresholdResidue e h :=
    fun t ht => threeOnePure_subset_residue e h g (hWL ht)
  exact ⟨W, {g, u}, ⟨hWR, hGUsub, hdis, hWpaid, hGUpaid⟩, by omega⟩

/-- The entire 3+1 second-favourite no-entry reduction, conditional only on
the exact same-route asymmetric master. The supplied invoices concern
original prices; no absence of local entry is assumed for perturbed prices. -/
theorem three_one_complete_of_invoices
    (master : AsymmetricThresholdMaster)
    {v : Valuation} {e h g : Good} {o : Agent}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e) (hhg : h ≠ g)
    (hm : ∀ i, i ≠ o → SecondFavorite v e i h)
    (ho : SecondFavorite v e o g)
    (invoices : ThreeOneNoEntryInvoices v e h g o) :
    HasCompleteEFX v := by
  classical
  obtain ⟨δ, hδ, hs⟩ := liftRow_no_new_paid_sets v o
  apply complete_efx_of_small_row_lifts v o δ hδ
  intro ε hε heδ
  let w : Valuation := liftRow v o ε
  let f : Agent → ℝ := threeOneFloor w h g o
  have hnW : Nonnegative w := liftRow_nonnegative hn hε.le
  have heW : ∀ i, Favorite w i e := by
    intro i
    exact (liftRow_favorite_iff v o ε i e).mpr (he i)
  have hmW : ∀ i, i ≠ o → SecondFavorite w e i h := by
    intro i hi
    refine ⟨(hm i hi).1, ?_⟩
    intro t hte
    exact (liftRow_atom_le_iff v o ε i t h).mpr ((hm i hi).2 t hte)
  have hoW : SecondFavorite w e o g := by
    refine ⟨ho.1, ?_⟩
    intro t hte
    exact (liftRow_atom_le_iff v o ε o t g).mpr (ho.2 t hte)
  have ctx : AsymmetricContext w e h o f :=
    three_one_asymmetric_context hnW heW hmW hoW
  have hnoNew (S : Finset Good) (hp : StrictPaid w f o S) :
      v o g ≤ value v o S := by
    apply hs ε hε.le heδ g S
    simpa [StrictPaid, f, threeOneFloor, w] using hp
  have hmajority (i : Agent) (hi : i ≠ o) (S : Finset Good)
      (hp : StrictPaid w f i S) : v i h < value v i S :=
    threeOne_lift_paid_majority hi hp
  have hcontains (i : Agent) (hi : i ≠ o) (P : Finset Good)
      (hPR : P ⊆ thresholdResidue e h) (hPc : P.card = 2)
      (hp : StrictPaid w f i P) : g ∈ P := by
    by_contra hgP
    have hPL := threeOnePure_of_residue_avoids hPR hgP
    have hcap := invoices.majority_pair i hi P hPL hPc
    have hpaid := hmajority i hi P hp
    linarith
  have hcross (W : Finset Good) (hWL : W ⊆ threeOnePure e h g)
      (hWc : W.card = 2 ∨ W.card = 3) (hpW : StrictPaid w f o W)
      (i : Agent) (hi : i ≠ o) (P : Finset Good)
      (hPR : P ⊆ thresholdResidue e h) (hPc : P.card = 2)
      (hdis : Disjoint W P) (hpP : StrictPaid w f i P) : False := by
    have hcap := invoices.outsider_cross W hWL hWc (hnoNew W hpW)
      i hi P hPR hPc hdis
    have hpaid := hmajority i hi P hpP
    linarith
  have hfour (i j : Agent) (P Q : Finset Good)
      (hb : PaidBanks w f (thresholdResidue e h) i j P Q)
      (hPc : P.card = 2) (hQc : Q.card = 2) : i = j := by
    rcases hb with ⟨hPR, hQR, hdis, hpaidP, hpaidQ⟩
    by_cases hio : i = o
    · subst i
      by_cases hjo : j = o
      · exact hjo.symm
      · have hgQ := hcontains j hjo Q hQR hQc hpaidQ
        have hgP : g ∉ P := fun hg => Finset.disjoint_left.mp hdis hg hgQ
        have hPL := threeOnePure_of_residue_avoids hPR hgP
        exact False.elim
          (hcross P hPL (Or.inl hPc) hpaidP j hjo Q hQR hQc hdis hpaidQ)
    · have hgP := hcontains i hio P hPR hPc hpaidP
      by_cases hjo : j = o
      · subst j
        have hgQ : g ∉ Q := fun hg => Finset.disjoint_left.mp hdis hgP hg
        have hQL := threeOnePure_of_residue_avoids hQR hgQ
        exact False.elim
          (hcross Q hQL (Or.inl hQc) hpaidQ i hio P hPR hPc hdis.symm hpaidP)
      · have hgQ := hcontains j hjo Q hQR hQc hpaidQ
        exact False.elim (Finset.disjoint_left.mp hdis hgP hgQ)
  apply master w e h o f ctx
  intro d hd hmin i j P Q hb hwidth
  have hPmin : 2 ≤ P.card :=
    strictPaid_card_at_least_two (threshold_floor_nonnegative ctx i)
      (fun t ht => ctx.atom_bound i t ((mem_thresholdResidue e h t).mp ht).1)
      hb.1 hb.2.2.2.1
  have hQmin : 2 ≤ Q.card :=
    strictPaid_card_at_least_two (threshold_floor_nonnegative ctx j)
      (fun t ht => ctx.atom_bound j t ((mem_thresholdResidue e h t).mp ht).1)
      hb.2.1 hb.2.2.2.2
  rcases hd with hd | hd
  · have hPc : P.card = 2 := by omega
    have hQc : Q.card = 2 := by omega
    exact hfour i j P Q hb hPc hQc
  · by_cases hex : ∃ W : Finset Good,
        W ⊆ threeOnePure e h g ∧ W.card = 2 ∧ v o g ≤ value v o W
    · obtain ⟨W, hWL, hWc, hweak⟩ := hex
      obtain ⟨U, V, hb4, hw4⟩ :=
        threeOne_lift_has_width_four hn ctx.distinct ho.1.symm hhg hε hWL hWc hweak
      have hbad := hmin.2 o o U V hb4
      omega
    · have hOdef (W : Finset Good) (hWL : W ⊆ threeOnePure e h g)
          (hWc : W.card = 2) : value v o W < v o g := by
        apply lt_of_not_ge
        intro hweak
        exact hex ⟨W, hWL, hWc, hweak⟩
      have hpairAll (a : Agent) (U : Finset Good)
          (hUR : U ⊆ thresholdResidue e h) (hUc : U.card = 2)
          (hp : StrictPaid w f a U) : g ∈ U := by
        by_cases hao : a = o
        · subst a
          by_contra hgU
          have hUL := threeOnePure_of_residue_avoids hUR hgU
          have hdef := hOdef U hUL hUc
          have hpay := hnoNew U hp
          linarith
        · exact hcontains a hao U hUR hUc hp
      have htripleOwner (b : Agent) (V : Finset Good)
          (hVL : V ⊆ threeOnePure e h g) (hVc : V.card = 3)
          (hp : StrictPaid w f b V) : b = o := by
        by_contra hbo
        have hcap := invoices.majority_triple hOdef b hbo V hVL hVc
        have hpaid := hmajority b hbo V hp
        linarith
      have hfivePairFirst (a b : Agent) (U V : Finset Good)
          (hbank : PaidBanks w f (thresholdResidue e h) a b U V)
          (hUc : U.card = 2) (hVc : V.card = 3) : a = b := by
        rcases hbank with ⟨hUR, hVR, hdis, hpaidU, hpaidV⟩
        have hgU := hpairAll a U hUR hUc hpaidU
        have hgV : g ∉ V := fun hg => Finset.disjoint_left.mp hdis hgU hg
        have hVL := threeOnePure_of_residue_avoids hVR hgV
        have hbo := htripleOwner b V hVL hVc hpaidV
        by_cases hao : a = o
        · exact hao.trans hbo.symm
        · have hpaidVO : StrictPaid w f o V := by
            simpa only [hbo] using hpaidV
          exact False.elim
            (hcross V hVL (Or.inr hVc) hpaidVO a hao U hUR hUc hdis.symm hpaidU)
      have hshape : (P.card = 2 ∧ Q.card = 3) ∨
          (P.card = 3 ∧ Q.card = 2) := by omega
      rcases hshape with ⟨hPc, hQc⟩ | ⟨hPc, hQc⟩
      · exact hfivePairFirst i j P Q hb hPc hQc
      · exact (hfivePairFirst j i Q P (paidBanks_swap hb) hQc hPc).symm

end Pro4AllShared
