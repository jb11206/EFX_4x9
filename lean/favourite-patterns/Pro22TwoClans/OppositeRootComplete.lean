import Pro22TwoClans.OppositeRootDebt

/-!
# Complete weak-C opposite-root repair in the actual two-clan scope

This composes the pinned source-root exclusions, the full bare-debtor
repair, marked greater-whole completion, and the marked/J-debt native
repair.  The construction uses only the same-route finite scalar
maximum, its proved path moves, and the actual globally intersecting
native paid-pair family.

                                                            
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

theorem CoreBoundedMaximum.no_hard_D_at_weak_C_root
    {w : Valuation} {lower : Agent → ℝ} {X : Agent → Finset Good}
    (C D F G x y t p q : Good) (hxy : x ≠ y)
    (hm : CoreBoundedMaximum w {C,D,F,G} lower 8 X) (hn : Nonnegative w)
    (hXshape : X = ![{C,x,y},{D,t},{F,p},{G}])
    (hlo : ∀ l ∈ ({x,y,t,p,q} : Finset Good), l ∉ ({C,D,F,G} : Finset Good))
    (hq : ∀ i, q ∉ X i)
    (hsourceS : SeedSource w X 0) (hsourceT : SeedSource w X 1)
    (hpremium : ∀ i c, c ∈ ({C,D,F,G} : Finset Good) →
      ∀ l, l ∉ ({C,D,F,G} : Finset Good) → w i l ≤ w i c)
    (hweakC : ∀ i, w i C + w i q ≤ value w i (X i))
    (hquoteT : value w 1 (X 1) < w 1 C + w 1 x + w 1 q) :
    w 0 D + w 0 q ≤ value w 0 (X 0) := by
  classical
  by_contra! hhard
  have hxB : x ∉ ({C,D,F,G} : Finset Good) := hlo x (by simp)
  have hyB : y ∉ ({C,D,F,G} : Finset Good) := hlo y (by simp)
  have hqB := hm.eligible.1.free_not_core hq
  have hCx : C ≠ x := fun he => hxB (by simp [← he])
  have hCy : C ≠ y := fun he => hyB (by simp [← he])
  have hCq : C ≠ q := fun he => hqB (by simp [← he])
  have hxq : x ≠ q := fun he => hq 0 (by simp [hXshape,← he])
  have hDy := hm.opposite_root_dy_paid_on_S_reach C D F G x y t p q hxy hn hXshape
    hlo hq hsourceS hsourceT hpremium hweakC hquoteT 0 Relation.ReflTransGen.refl
  have hyq : w 0 y < w 0 q := by linarith
  have hdesire : value w 0 (X 0) < value w 0 ({C,x,q} : Finset Good) := by
    have hOld : value w 0 (X 0) = w 0 C + w 0 x + w 0 y := by
      simp [hXshape,value,hCx,hCy,hxy,add_assoc]
    have hNew : value w 0 ({C,x,q} : Finset Good) = w 0 C + w 0 x + w 0 q := by
      simp [value,hCx,hCq,hxq,add_assoc]
    rw [hOld,hNew]
    linarith
  have hheads : OldPaidHeads w X ({C,x,q} : Finset Good) := by
    intro i g hg
    have hCxold : w i C + w i x ≤ value w i (X i) := by
      have hs : value w i (X 0) ≤ value w i (X i) := le_of_not_gt (hsourceS i)
      have hs' : w i C + w i x + w i y ≤ value w i (X i) := by
        simpa [hXshape,value,hCx,hCy,hxy,add_assoc] using hs
      linarith [hn i y]
    have hlow : value w i ({x,q} : Finset Good) ≤ value w i (X i) := by
      rw [value_physical_pair w i hxq]
      linarith [hpremium i C (by simp) q hqB]
    exact literal_insert_pair_heads i {x,q} C (value w i (X i))
      (by simp [hxq]) (by simp [hCx,hCq]) hlow
      (fun a ha => by
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact hCxold
        · exact hweakC i) g hg
  have hset : insert C (insert q ({x} : Finset Good)) = ({C,x,q} : Finset Good) := by
    ext g
    simp [or_comm,or_left_comm,or_assoc]
  exact hm.no_reachable_reset 0 0 C q {x,y} {x}
    (by simp [hXshape]) (by simp [hCx,hCy]) hCq.symm (by simp) hq hqB
    (by simp) (by simp [hxy]) (by simpa [hset] using hdesire)
    (by simpa [hset] using hheads) Relation.ReflTransGen.refl

/-- Full weak-C opposite-source repair at the normalized 2+1+1 maximum.

All four possible hard D+q observers are covered.  The two roots are
excluded by actual strict scalar repairs; a bare hard debtor contradicts
the native intersecting family; a marked hard debtor either completes
by a greater-whole choice or forces the already proved J-debt repair.
There is no unfinished restoration, source-repair, or EFX theorem
parameter in this statement.
-/
theorem complete_scalar_weak_C_opposite_root
    (v : Valuation) (hn : Nonnegative v) (native : Agent → Good)
    (a b : Good) (hab : a ≠ b)
    (hchoice : ∀ i, native i = a ∨ native i = b)
    (hcardA : ((Finset.univ : Finset Agent).filter (fun i => native i = a)).card = 2)
    (hcardB : ((Finset.univ : Finset Agent).filter (fun i => native i = b)).card = 2)
    (hstrict : ∀ i g, g ≠ native i → v i g < v i (native i))
    (hinter : ∀ U ∈ paidSupport v native (pureGoods a b),
      ∀ V ∈ paidSupport v native (pureGoods a b), ∃ g, g ∈ U ∧ g ∈ V)
    (C D F G x y t p q : Good) (hxy : x ≠ y)
    (hcore : ∀ i, native i ∈ ({C,D,F,G} : Finset Good))
    (hlo : ∀ l ∈ ({x,y,t,p,q} : Finset Good), l ∉ ({C,D,F,G} : Finset Good))
    (z : Agent → ℝ) (hz : ∀ i, 0 ≤ z i)
    (X : Agent → Finset Good)
    (hXshape : X = ![{C,x,y},{D,t},{F,p},{G}])
    (lower : Agent → ℝ)
    (hm : CoreBoundedMaximum (coreShift v {C,D,F,G} z) {C,D,F,G} lower 8 X)
    (hq : ∀ i, q ∉ X i)
    (hsourceS : SeedSource (coreShift v {C,D,F,G} z) X 0)
    (hsourceT : SeedSource (coreShift v {C,D,F,G} z) X 1)
    (honly : ∀ s, SeedSource (coreShift v {C,D,F,G} z) X s → s = 0 ∨ s = 1)
    (hpremium : ∀ i c, c ∈ ({C,D,F,G} : Finset Good) →
      ∀ l, l ∉ ({C,D,F,G} : Finset Good) →
        coreShift v {C,D,F,G} z i l ≤ coreShift v {C,D,F,G} z i c)
    (hweakC : ∀ i, coreShift v {C,D,F,G} z i C + coreShift v {C,D,F,G} z i q ≤
      value (coreShift v {C,D,F,G} z) i (X i))
    (hquoteT : value (coreShift v {C,D,F,G} z) 1 (X 1) <
      coreShift v {C,D,F,G} z 1 C + coreShift v {C,D,F,G} z 1 x +
        coreShift v {C,D,F,G} z 1 q)
    (hhardD : ∃ i, value (coreShift v {C,D,F,G} z) i (X i) <
      coreShift v {C,D,F,G} z i D + coreShift v {C,D,F,G} z i q) :
    ∃ Y, Complete Y ∧ LiteralEFX (coreShift v {C,D,F,G} z) Y ∧ oneCore {C,D,F,G} Y := by
  classical
  let w := coreShift v {C,D,F,G} z
  have hnn : Nonnegative w := coreShift_nonnegative v hn {C,D,F,G} z hz
  have htB : t ∉ ({C,D,F,G} : Finset Good) := hlo t (by simp)
  have hqB := hm.eligible.1.free_not_core hq
  have hDq : D ≠ q := fun he => hqB (by simp [← he])
  obtain ⟨i,hi⟩ := hhardD
  change value w i (X i) < w i D + w i q at hi
  fin_cases i
  · exact False.elim ((not_lt_of_ge
      (hm.no_hard_D_at_weak_C_root C D F G x y t p q hxy hnn hXshape hlo hq
        hsourceS hsourceT hpremium hweakC hquoteT)) hi)
  · have hh := hm.no_reachable_single_quote hpremium 1 1 D t q
      (by simp) htB (by simp [hXshape]) hq
      (by simpa [value,hDq] using hi) Relation.ReflTransGen.refl
    exact False.elim hh
  · by_cases hall : ∀ j, w j D + w j y ≤ value w j (X j)
    · exact complete_of_marked_opposite_root_all_dy w hnn C D F G x y t p q hxy hlo X
        hXshape lower hm hq hsourceS hsourceT honly hpremium hweakC hquoteT hi hall
    · have hdebt : ∃ j, value w j (X j) < w j D + w j y := by
        push_neg at hall
        exact hall
      exact False.elim (no_marked_opposite_root_dy_debt v hn native a b hab hchoice
        hcardA hcardB hstrict hinter C D F G x y t p q hxy hcore hlo z hz X hXshape lower
        hm hq hsourceS hsourceT honly hpremium hweakC hquoteT hi hdebt)
  · exact False.elim (no_bare_weak_C_opposite_root v hn native a b hab hchoice hcardA hcardB
      hstrict hinter C D F G x y t p q hxy hcore hlo z hz X hXshape lower hm hq
      hsourceS hsourceT honly hpremium hquoteT hi)

end Pro22TwoClans
