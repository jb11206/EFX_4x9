import Pro22TwoClans.OppositeRootBare
import Pro22TwoClans.ScalarLayouts
import Pro22TwoClans.ScalarTurnover

/-!
# Marked hard debtor: complete all-D+y weak-C opposite-root branch

The old hard debtor is I=2.  Its exclusive S reach and both possible
physical path orientations are derived from maximality.  The greater-
whole choice construction assigns every one of the five actual lows.

                                                
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

/-- With the weak C+q price already paid and an actual mixed C+x+q
quote at T, no S-reachable row can owe D+y.  The proof transports the
old path while exchanging the physical old y and new q between the two
source cores; the old t is released. -/
theorem CoreBoundedMaximum.opposite_root_dy_paid_on_S_reach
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
    (hquoteT : value w 1 (X 1) < w 1 C + w 1 x + w 1 q)
    (i : Agent) (hreach : Relation.ReflTransGen (StrictWholeEnvy w X) 0 i) :
    w i D + w i y ≤ value w i (X i) := by
  classical
  by_contra! hbad
  have hxB : x ∉ ({C,D,F,G} : Finset Good) := hlo x (by simp)
  have hyB : y ∉ ({C,D,F,G} : Finset Good) := hlo y (by simp)
  have htB : t ∉ ({C,D,F,G} : Finset Good) := hlo t (by simp)
  have hqB : q ∉ ({C,D,F,G} : Finset Good) := hm.eligible.1.free_not_core hq
  have hCx : C ≠ x := fun he => hxB (by simp [← he])
  have hCy : C ≠ y := fun he => hyB (by simp [← he])
  have hCq : C ≠ q := fun he => hqB (by simp [← he])
  have hDx : D ≠ x := fun he => hxB (by simp [← he])
  have hDy : D ≠ y := fun he => hyB (by simp [← he])
  have hDt : D ≠ t := fun he => htB (by simp [← he])
  have hDq : D ≠ q := fun he => hqB (by simp [← he])
  have hxq : x ≠ q := fun he => hq 0 (by simp [hXshape,← he])
  have hyq : y ≠ q := fun he => hq 0 (by simp [hXshape,← he])
  have hCD : C ≠ D := by
    intro he
    exact Finset.disjoint_left.mp (hm.eligible.1.disjoint 0 1 (by decide))
      (show C ∈ X 0 by simp [hXshape]) (show C ∈ X 1 by simp [hXshape,he])
  let Q : Finset Good := {C,x,q}
  let R : Finset Good := {D,y}
  have hQheads : OldPaidHeads w X Q := by
    intro j g hg
    have hCxold : w j C + w j x ≤ value w j (X j) := by
      have hs : value w j (X 0) ≤ value w j (X j) := le_of_not_gt (hsourceS j)
      have hs' : w j C + w j x + w j y ≤ value w j (X j) := by
        simpa [hXshape,value,hCx,hCy,hxy,add_assoc] using hs
      linarith [hn j y]
    have hlow : value w j ({x,q} : Finset Good) ≤ value w j (X j) := by
      rw [value_physical_pair w j hxq]
      linarith [hpremium j C (by simp) q hqB]
    exact literal_insert_pair_heads j {x,q} C (value w j (X j))
      (by simp [hxq]) (by simp [hCx,hCq]) hlow
      (fun a ha => by
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact hCxold
        · exact hweakC j) g hg
  have hRheads : OldPaidHeads w X R := scalar_pair_quote_heads w X hm.eligible.2.1
    1 D t y hDt hDy (by simp [hXshape]) (fun j => hpremium j D (by simp) y hyB)
  have hQgain : value w 1 (X 1) < value w 1 Q := by
    simpa [Q,value,hCx,hCq,hxq,add_assoc] using hquoteT
  have hRgain : value w i (X i) < value w i R := by
    simpa [R,value,hDy] using hbad
  obtain ⟨L,hnd,hchain,hlast⟩ := scalar_simple_path_of_reach hreach
  have hone : (1 : Agent) ∉ 0 :: L := by
    intro hmem
    have hr := (scalar_path_reaches_member (StrictWholeEnvy w X) 0 L hchain 1 hmem).1
    exact (by decide : (0 : Agent) ≠ 1) (source_reachable_only_itself w X 0 1 hsourceT hr)
  have hij : (1 : Agent) ≠ i := by
    intro he
    have hi : i ∈ 0 :: L := hlast ▸ scalar_path_last_mem 0 L
    exact hone (he.symm ▸ hi)
  have hd : ∀ a, a ∈ 0 :: L → a ∉ (1 :: ([] : List Agent)) := by
    intro a ha hm'
    have he : a = 1 := by simpa using hm'
    exact hone (he ▸ ha)
  obtain ⟨e,heL,heT,hother⟩ := crossed_scalar_path_permutation w X 0 1 L []
    hnd (by simp) hchain (by simp) hd
  have hei : e i = 1 := by simpa only [hlast] using heL
  have heone : e 1 = 0 := by simpa using heT
  have hstock : Q ∪ R ⊆ insert q (X 0 ∪ X 1) := by
    intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · simp only [Q,Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl | rfl | rfl <;> simp [hXshape]
    · simp only [R,Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl | rfl <;> simp [hXshape]
  have hQR : Disjoint Q R := by
    simp [Q,R,Finset.disjoint_insert_left,Finset.disjoint_singleton_left,
      hCD.symm,hCy.symm,hDx,hxy.symm,hDq,hyq]
  have hQc : ∃! c, c ∈ ({C,D,F,G} : Finset Good) ∧ c ∈ Q := by
    refine ⟨C,⟨by simp,by simp [Q]⟩,?_⟩
    intro c hc
    have hcmem : c = C ∨ c = x ∨ c = q := by simpa [Q] using hc.2
    rcases hcmem with he | he | he
    · exact he
    · exact False.elim (hxB (he ▸ hc.1))
    · exact False.elim (hqB (he ▸ hc.1))
  have hRc : ∃! c, c ∈ ({C,D,F,G} : Finset Good) ∧ c ∈ R := by
    refine ⟨D,⟨by simp,by simp [R]⟩,?_⟩
    intro c hc
    rcases Finset.mem_insert.mp hc.2 with he | he
    · exact he
    · have hy : c = y := Finset.mem_singleton.mp he
      exact False.elim (hyB (hy ▸ hc.1))
  have hkeep : ∀ c ∈ ({C,D,F,G} : Finset Good), c ∈ X 0 ∪ X 1 → c ∈ Q ∪ R := by
    intro c hc hOld
    rcases Finset.mem_union.mp hOld with h0 | h1
    · have he : c = C := (hm.eligible.1.cores 0).unique
        ⟨hc,h0⟩ ⟨by simp,by simp [hXshape]⟩
      simp [Q,R,he]
    · have he : c = D := (hm.eligible.1.cores 1).unique
        ⟨hc,h1⟩ ⟨by simp,by simp [hXshape]⟩
      simp [Q,R,he]
  have hQsize : Q.card ≤ (X 0).card := by simp [Q,hXshape,hCx,hCq,hxq,hCy,hxy]
  have hRsize : R.card ≤ (X 1).card := by simp [R,hXshape,hDy,hDt]
  let Y := pooledTurnover X e 1 i Q R
  have hY : PartialCoreState {C,D,F,G} Y := pooled_turnover_state hm.eligible.1
    0 1 1 i hij e heone hei Q R q hq hstock hQR hQc hRc hkeep
  have hgains (j : Agent) : value w j (X j) ≤ value w j (Y j) := by
    by_cases hj1 : j = 1
    · subst j
      simpa [Y,pooledTurnover] using hQgain.le
    by_cases hji : j = i
    · subst j
      simpa [Y,pooledTurnover,hij.symm] using hRgain.le
    · have hh := hother j (by simpa only [hlast] using hji) (by simpa using hj1)
      simpa [Y,pooledTurnover,hj1,hji] using hh
  have hE : LiteralEFX w Y := pooled_turnover_literalEFX w X hm.eligible.2.1
    e 1 i Q R hQheads hRheads hgains
  have hload : physicalLoad Y ≤ 8 :=
    (pooled_turnover_load X 0 1 1 i hij e heone hei Q R hQsize hRsize).trans hm.eligible.2.2.1
  exact hm.no_strict_receipt hY hE hload hgains
    ⟨1,by simpa [Y,pooledTurnover] using hQgain⟩

def oppositeMarkedFull (chain : Bool) (C D F G x y t p q : Good) : Agent → Finset Good :=
  if chain then ![{G},{C,x,q},{D,t,y},{F,p}]
  else ![{F,p},{C,x,q},{D,t,y},{G}]

theorem opposite_marked_full_stock
    (chain : Bool) (C D F G x y t p q : Good)
    (h : ScalarInventory {C,D,F,G} (![C,D,F,G] : Agent → Good)
      (![x,y,t,p,q] : Fin 5 → Good)) :
    Complete (oppositeMarkedFull chain C D F G x y t p q) ∧
      oneCore {C,D,F,G} (oppositeMarkedFull chain C D F G x y t p q) := by
  let e : Equiv.Perm Agent :=
    if chain then pathPerm 0 [3,2,1] else pathPerm 0 [2,1]
  let K : Agent → Finset (Fin 5) :=
    if chain then ![∅,{0,4},{2,1},{3}] else ![{3},{0,4},{2,1},∅]
  have hd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := by cases chain <;> decide
  have hc : (∑ i : Agent, (K i).card) = 5 := by cases chain <;> decide
  have hs := h.layout e K hd
  have heq : oppositeMarkedFull chain C D F G x y t p q =
      scalarLayout (![C,D,F,G] : Agent → Good) (![x,y,t,p,q] : Fin 5 → Good) e K := by
    funext i
    cases chain <;> fin_cases i <;>
      simp (disch := decide) [oppositeMarkedFull,scalarLayout,e,K,pathPerm,Equiv.swap_apply_def]
  rw [heq]
  exact ⟨h.layout_complete e K hd hc,hs.cores⟩

/-- Full source-to-completion version of the marked-debtor all-D+y
subcase.  All quote, path, pad, and stock prerequisites of the earlier
price closure are derived here from the normalized old scalar maximum.
No EFX existence or restoration theorem is a parameter. -/
theorem complete_of_marked_opposite_root_all_dy
    (w : Valuation) (hn : Nonnegative w)
    (C D F G x y t p q : Good) (hxy : x ≠ y)
    (hlo : ∀ l ∈ ({x,y,t,p,q} : Finset Good), l ∉ ({C,D,F,G} : Finset Good))
    (X : Agent → Finset Good)
    (hXshape : X = ![{C,x,y},{D,t},{F,p},{G}])
    (lower : Agent → ℝ) (hm : CoreBoundedMaximum w {C,D,F,G} lower 8 X)
    (hq : ∀ i, q ∉ X i)
    (hsourceS : SeedSource w X 0) (hsourceT : SeedSource w X 1)
    (honly : ∀ s, SeedSource w X s → s = 0 ∨ s = 1)
    (hpremium : ∀ i c, c ∈ ({C,D,F,G} : Finset Good) →
      ∀ l, l ∉ ({C,D,F,G} : Finset Good) → w i l ≤ w i c)
    (hweakC : ∀ i, w i C + w i q ≤ value w i (X i))
    (hquoteT : value w 1 (X 1) < w 1 C + w 1 x + w 1 q)
    (hhardI : value w 2 (X 2) < w 2 D + w 2 q)
    (hallDy : ∀ i, w i D + w i y ≤ value w i (X i)) :
    ∃ Y, Complete Y ∧ LiteralEFX w Y ∧ oneCore {C,D,F,G} Y := by
  classical
  have hxB : x ∉ ({C,D,F,G} : Finset Good) := hlo x (by simp)
  have hyB : y ∉ ({C,D,F,G} : Finset Good) := hlo y (by simp)
  have htB : t ∉ ({C,D,F,G} : Finset Good) := hlo t (by simp)
  have hpB : p ∉ ({C,D,F,G} : Finset Good) := hlo p (by simp)
  have hqB : q ∉ ({C,D,F,G} : Finset Good) := hm.eligible.1.free_not_core hq
  have hCx : C ≠ x := fun he => hxB (by simp [← he])
  have hCy : C ≠ y := fun he => hyB (by simp [← he])
  have hCq : C ≠ q := fun he => hqB (by simp [← he])
  have hDt : D ≠ t := fun he => htB (by simp [← he])
  have hDy : D ≠ y := fun he => hyB (by simp [← he])
  have hDq : D ≠ q := fun he => hqB (by simp [← he])
  have hFp : F ≠ p := fun he => hpB (by simp [← he])
  have hinv := scalar_inventory_of_double_single_single C D F G x y t p q hxy X hXshape
    hm.eligible.1 hlo hq
  have hxq : x ≠ q := fun he => (by decide : (0 : Fin 5) ≠ 4)
    (hinv.lowInjective (by simpa using he))
  have hty : t ≠ y := fun he => (by decide : (2 : Fin 5) ≠ 1)
    (hinv.lowInjective (by simpa using he))
  have hTqt : w 1 q ≤ w 1 t := hm.single_pad_ge_free hpremium 1 D t q
    (by simp) htB (by simp [hXshape]) hq
  have hIqp : w 2 q ≤ w 2 p := hm.single_pad_ge_free hpremium 2 F p q
    (by simp) hpB (by simp [hXshape]) hq
  have hnoT : ¬ Relation.ReflTransGen (StrictWholeEnvy w X) 1 2 := by
    apply hm.no_reachable_single_quote hpremium 1 2 D t q
      (by simp) htB (by simp [hXshape]) hq
    simpa [value,hDq] using hhardI
  have hreach : Relation.ReflTransGen (StrictWholeEnvy w X) 0 2 := by
    obtain ⟨s,hs,hr⟩ := hm.some_source_reaches 2
    rcases honly s hs with rfl | rfl
    · exact hr
    · exact False.elim (hnoT hr)
  have hpath := two_source_reach_two (StrictWholeEnvy w X) hsourceS hsourceT
    (lt_irrefl _) hreach
  have hsourceC (i : Agent) : w i C + w i x + w i y ≤ value w i (X i) := by
    have hh : value w i (X 0) ≤ value w i (X i) := le_of_not_gt (hsourceS i)
    simpa [hXshape,value,hCx,hCy,hxy,add_assoc] using hh
  have hsourceD (i : Agent) : w i D + w i t ≤ value w i (X i) := by
    have hh : value w i (X 1) ≤ value w i (X i) := le_of_not_gt (hsourceT i)
    simpa [hXshape,value,hDt] using hh
  have hFold (i : Agent) : w i F ≤ value w i (X i) := by
    have hh := hm.eligible.2.1 i 2 p (by simp [hXshape])
    simpa [hXshape,value,hFp,hFp.symm] using hh
  have hTyq : w 1 y < w 1 q := by linarith [hsourceC 1]
  have hquoteT' : w 1 D + w 1 t < w 1 C + w 1 x + w 1 q := by
    simpa [hXshape,value,hDt] using hquoteT
  have hquoteI' : w 2 F + w 2 p < w 2 D + w 2 q := by
    simpa [hXshape,value,hFp] using hhardI
  rcases hpath with hdirect | hchain
  · have hs := opposite_marked_full_stock false C D F G x y t p q hinv
    have hgain0 : value w 0 (X 0) ≤ value w 0 ({F,p} : Finset Good) := by
      simpa [hXshape] using hdirect.le
    have hgain3 : value w 3 (X 3) ≤ value w 3 ({G} : Finset Good) := by simp [hXshape]
    exact complete_scalar_of_opposite_root_marked_all_dy w hn C D F G x y t p q
      hCx hCq hxq hDt hDy hty hFp X hXshape {F,p} {G}
      (Or.inl ⟨rfl,rfl⟩) (by simpa [oppositeMarkedFull] using hs.1)
      (by simpa [oppositeMarkedFull] using hs.2)
      (fun i => hpremium i C (by simp) q hqB)
      (fun i => hpremium i D (by simp) y hyB)
      (fun i => hpremium i F (by simp) p hpB)
      hsourceC hsourceD hweakC hallDy hFold hquoteT' hTyq hTqt hquoteI' hIqp hgain0 hgain3
  · have hs := opposite_marked_full_stock true C D F G x y t p q hinv
    have hgain0 : value w 0 (X 0) ≤ value w 0 ({G} : Finset Good) := by
      simpa [hXshape] using hchain.1.le
    have hgain3 : value w 3 (X 3) ≤ value w 3 ({F,p} : Finset Good) := by
      simpa [hXshape] using hchain.2.le
    exact complete_scalar_of_opposite_root_marked_all_dy w hn C D F G x y t p q
      hCx hCq hxq hDt hDy hty hFp X hXshape {G} {F,p}
      (Or.inr ⟨rfl,rfl⟩) (by simpa [oppositeMarkedFull] using hs.1)
      (by simpa [oppositeMarkedFull] using hs.2)
      (fun i => hpremium i C (by simp) q hqB)
      (fun i => hpremium i D (by simp) y hyB)
      (fun i => hpremium i F (by simp) p hpB)
      hsourceC hsourceD hweakC hallDy hFold hquoteT' hTyq hTqt hquoteI' hIqp hgain0 hgain3

end Pro22TwoClans
