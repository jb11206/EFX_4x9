import Pro22TwoClans.OppositeRoot
import Pro22TwoClans.ScalarTerminal
import Pro22TwoClans.ScalarNativeGeometry

/-!
# Literal head gate for the opposite-root weak-C trial

The trial has C+x+t at the opposite source, D+q at the hard debtor,
and the old F+p and G packets transported intact.  Only the actual C+t
head can be new.  Its own receiver needs no external budget for that
head.  This module also proves the raw-native payment of that head from
a disjoint paid physical pair in the original intersecting family.

                                                
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

/-- The literal head check of the weak-C opposite-root trial.  No
positivity condition is imposed on a deleted physical low or core. -/
theorem opposite_root_trial_literalEFX
    (w : Valuation) (hn : Nonnegative w)
    (C D F G x t p q : Good)
    (hCx : C ≠ x) (hCt : C ≠ t) (hxt : x ≠ t)
    (hDq : D ≠ q) (hFp : F ≠ p)
    (X Y : Agent → Finset Good) (owner : Agent)
    (howner : Y owner = {C,x,t})
    (hblocks : ∀ j, Y j = {C,x,t} ∨ Y j = {D,q} ∨
      Y j = {F,p} ∨ Y j = {G})
    (hgains : ∀ i, value w i (X i) ≤ value w i (Y i))
    (hCxold : ∀ i, w i C + w i x ≤ value w i (X i))
    (hDold : ∀ i, w i D ≤ value w i (X i))
    (hFold : ∀ i, w i F ≤ value w i (X i))
    (htC : ∀ i, w i t ≤ w i C)
    (hqD : ∀ i, w i q ≤ w i D)
    (hpF : ∀ i, w i p ≤ w i F)
    (hCtgate : ∀ i, i ≠ owner → w i C + w i t ≤ value w i (Y i)) :
    LiteralEFX w Y := by
  intro i j g hg
  rcases hblocks j with hdouble | hpairD | hpairF | hbare
  · by_cases hi : i = owner
    · subst i
      have hsame : Y j = Y owner := hdouble.trans howner.symm
      rw [hsame] at hg ⊢
      exact value_erase_le w hn owner (Y owner) g hg
    have hlow : value w i ({x,t} : Finset Good) ≤ value w i (Y i) := by
      rw [value_physical_pair w i hxt]
      have hh := (hCxold i).trans (hgains i)
      linarith [htC i]
    have hheads := literal_insert_pair_heads i ({x,t} : Finset Good) C
      (value w i (Y i)) (by simp [hxt]) (by simp [hCx,hCt]) hlow
      (fun a ha => by
        simp only [Finset.mem_insert,Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        · exact (hCxold i).trans (hgains i)
        · exact hCtgate i hi)
    rw [hdouble] at hg ⊢
    exact hheads g hg
  · rw [hpairD] at hg ⊢
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · simpa [value,hDq,hDq.symm] using (hqD i).trans ((hDold i).trans (hgains i))
    · simpa [value,hDq,hDq.symm] using (hDold i).trans (hgains i)
  · rw [hpairF] at hg ⊢
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl | rfl
    · simpa [value,hFp,hFp.symm] using (hpF i).trans ((hFold i).trans (hgains i))
    · simpa [value,hFp,hFp.symm] using (hFold i).trans (hgains i)
  · rw [hbare] at hg ⊢
    have he : g = G := Finset.mem_singleton.mp hg
    subst g
    simpa [value] using value_nonnegative w hn i (Y i)

/-- A new actual mixed head disjoint from a paid native pair is bought
by any one-core receipt already at its actual native floor.  The common
cash cancels exactly; the low can have raw price zero. -/
theorem shifted_mixed_head_paid_of_native_disjoint_pair
    (v : Valuation) (B : Finset Good) (z : Agent → ℝ)
    (native : Agent → Good) (L : Finset Good)
    (hinter : ∀ U ∈ paidSupport v native L, ∀ V ∈ paidSupport v native L,
      ∃ g, g ∈ U ∧ g ∈ V)
    (W : Finset Good) (hW : W ∈ paidSupport v native L)
    (C t : Good) (hC : C ∈ B) (ht : t ∉ B)
    (hpairPure : ({C,t} : Finset Good) ⊆ L)
    (hdis : Disjoint ({C,t} : Finset Good) W)
    (Y : Agent → Finset Good) (hY : oneCore B Y) (i : Agent)
    (hfloor : v i (native i) ≤ value v i (Y i)) :
    coreShift v B z i C + coreShift v B z i t ≤ value (coreShift v B z) i (Y i) := by
  have hCt : C ≠ t := fun he => ht (he ▸ hC)
  have hcap := paid_support_caps_disjoint_pair v native L hinter W hW
    {C,t} hpairPure (by simp [hCt]) hdis i
  rw [value_physical_pair v i hCt] at hcap
  rw [coreShift_value v B z i (Y i) (hY i)]
  simp only [coreShift,hC,ht,ite_true,ite_false,add_zero]
  linarith

theorem outside_cores_mem_pure
    (B : Finset Good) (a b q : Good) (ha : a ∈ B) (hb : b ∈ B)
    (hq : q ∉ B) : q ∈ pureGoods a b := by
  apply mem_pureGoods.mpr
  exact ⟨fun he => hq (he.symm ▸ ha),fun he => hq (he.symm ▸ hb)⟩

/-- The scalar trial is an actual strict repair at the same bounded
maximum as soon as its one new mixed-head gate passes.  This lemma
invokes no restoration assumption: the selector already admits smaller
physical trial stocks. -/
theorem no_opposite_root_trial_with_paid_head
    (w : Valuation) (hn : Nonnegative w) (B : Finset Good)
    (lower : Agent → ℝ) (X Y : Agent → Finset Good)
    (hm : CoreBoundedMaximum w B lower 8 X)
    (hY : PartialCoreState B Y) (hsize : physicalLoad Y ≤ 8)
    (C D F G x t p q : Good)
    (hCx : C ≠ x) (hCt : C ≠ t) (hxt : x ≠ t)
    (hDq : D ≠ q) (hFp : F ≠ p)
    (owner : Agent) (howner : Y owner = {C,x,t})
    (hblocks : ∀ j, Y j = {C,x,t} ∨ Y j = {D,q} ∨
      Y j = {F,p} ∨ Y j = {G})
    (hgains : ∀ i, value w i (X i) ≤ value w i (Y i))
    (hstrict : ∃ i, value w i (X i) < value w i (Y i))
    (hCxold : ∀ i, w i C + w i x ≤ value w i (X i))
    (hDold : ∀ i, w i D ≤ value w i (X i))
    (hFold : ∀ i, w i F ≤ value w i (X i))
    (htC : ∀ i, w i t ≤ w i C)
    (hqD : ∀ i, w i q ≤ w i D)
    (hpF : ∀ i, w i p ≤ w i F)
    (hCtgate : ∀ i, i ≠ owner → w i C + w i t ≤ value w i (Y i)) : False :=
  hm.no_strict_receipt hY
    (opposite_root_trial_literalEFX w hn C D F G x t p q hCx hCt hxt hDq hFp
      X Y owner howner hblocks hgains hCxold hDold hFold htC hqD hpF hCtgate)
    hsize hgains hstrict

/-- Nonnegative original prices remain nonnegative after a nonnegative
rowwise shift on physical cores. -/
theorem coreShift_nonnegative (v : Valuation) (hn : Nonnegative v)
    (B : Finset Good) (z : Agent → ℝ) (hz : ∀ i, 0 ≤ z i) :
    Nonnegative (coreShift v B z) := by
  intro i g
  by_cases hg : g ∈ B
  · simpa [coreShift,hg] using add_nonneg (hn i g) (hz i)
  · simpa [coreShift,hg] using hn i g

/-- Bare hard debtor in the weak-C opposite-root branch.

The two displayed frozen orientations are exactly the direct S-to-J
path and the S-to-I-to-J path.  The native k-floor on their F+p receiver
is explicit actual-price data; the two k=D,C cases contradict the global
paid-pair family, and k=F pays the remaining actual C+t head.  Thus this
is a proved price-and-stock closure of every bare-debtor trial, not an
assumption that any proposed allocation is EFX.

The old source/path normalization producing these premises is separate.
-/
theorem no_weak_C_opposite_root_bare_trial
    (v : Valuation) (hn : Nonnegative v) (z : Agent → ℝ) (hz : ∀ i, 0 ≤ z i)
    (C D F G x y t p q k : Good)
    (native : Agent → Good) (hNativeT : native 1 = k) (hNativeJ : native 3 = G)
    (hk : k = C ∨ k = D ∨ k = F)
    (hinter : ∀ U ∈ paidSupport v native (pureGoods k G),
      ∀ V ∈ paidSupport v native (pureGoods k G), ∃ a, a ∈ U ∧ a ∈ V)
    (hlo : ∀ a ∈ ({x,y,t,p,q} : Finset Good), a ∉ ({C,D,F,G} : Finset Good))
    (X : Agent → Finset Good)
    (hXshape : X = ![{C,x,y},{D,t},{F,p},{G}])
    (lower : Agent → ℝ)
    (hm : CoreBoundedMaximum (coreShift v {C,D,F,G} z) {C,D,F,G} lower 8 X)
    (R0 R2 : Finset Good)
    (hfrozen :
      (R0 = {G} ∧ R2 = {F,p} ∧ native 0 = G ∧ native 2 = k ∧
        v 2 k ≤ value v 2 ({F,p} : Finset Good)) ∨
      (R0 = {F,p} ∧ R2 = {G} ∧ native 0 = k ∧ native 2 = G ∧
        v 0 k ≤ value v 0 ({F,p} : Finset Good)))
    (Y : Agent → Finset Good)
    (hYshape : Y = ![R0,{C,x,t},R2,{D,q}])
    (hY : PartialCoreState {C,D,F,G} Y)
    (hgain0 : value (coreShift v {C,D,F,G} z) 0 (X 0) ≤
      value (coreShift v {C,D,F,G} z) 0 R0)
    (hgain2 : value (coreShift v {C,D,F,G} z) 2 (X 2) ≤
      value (coreShift v {C,D,F,G} z) 2 R2)
    (hsourceC : ∀ i, coreShift v {C,D,F,G} z i C + coreShift v {C,D,F,G} z i x +
      coreShift v {C,D,F,G} z i y ≤ value (coreShift v {C,D,F,G} z) i (X i))
    (hsourceD : ∀ i, coreShift v {C,D,F,G} z i D + coreShift v {C,D,F,G} z i t ≤
      value (coreShift v {C,D,F,G} z) i (X i))
    (hquoteT : value (coreShift v {C,D,F,G} z) 1 (X 1) <
      coreShift v {C,D,F,G} z 1 C + coreShift v {C,D,F,G} z 1 x +
        coreShift v {C,D,F,G} z 1 q)
    (hTqt : coreShift v {C,D,F,G} z 1 q ≤ coreShift v {C,D,F,G} z 1 t)
    (hhardJ : value (coreShift v {C,D,F,G} z) 3 (X 3) <
      coreShift v {C,D,F,G} z 3 D + coreShift v {C,D,F,G} z 3 q)
    (hpremium : ∀ i c, c ∈ ({C,D,F,G} : Finset Good) →
      ∀ a, a ∉ ({C,D,F,G} : Finset Good) →
        coreShift v {C,D,F,G} z i a ≤ coreShift v {C,D,F,G} z i c) : False := by
  classical
  let B : Finset Good := {C,D,F,G}
  let w := coreShift v B z
  have hnn : Nonnegative w := coreShift_nonnegative v hn B z hz
  have hxB : x ∉ B := hlo x (by simp)
  have htB : t ∉ B := hlo t (by simp)
  have hpB : p ∉ B := hlo p (by simp)
  have hqB : q ∉ B := hlo q (by simp)
  have hCB : C ∈ B := by simp [B]
  have hDB : D ∈ B := by simp [B]
  have hFB : F ∈ B := by simp [B]
  have hGB : G ∈ B := by simp [B]
  have hCx : C ≠ x := fun he => hxB (he ▸ hCB)
  have hCt : C ≠ t := fun he => htB (he ▸ hCB)
  have hDq : D ≠ q := fun he => hqB (he ▸ hDB)
  have hDt : D ≠ t := fun he => htB (he ▸ hDB)
  have hFp : F ≠ p := fun he => hpB (he ▸ hFB)
  have hxt : x ≠ t := by
    intro he
    exact Finset.disjoint_left.mp (hm.eligible.1.disjoint 0 1 (by decide))
      (show x ∈ X 0 by simp [hXshape]) (show x ∈ X 1 by simp [hXshape,he])
  let b : Agent → Good := ![C,D,F,G]
  have hbX (i : Agent) : b i ∈ X i := by fin_cases i <;> simp [b,hXshape]
  have hinj := hm.eligible.1.cores_injective b hbX
  have hneq (i j : Agent) (hij : i ≠ j) : b i ≠ b j := fun he => hij (hinj he)
  have hCD : C ≠ D := hneq 0 1 (by decide)
  have hCF : C ≠ F := hneq 0 2 (by decide)
  have hCG : C ≠ G := hneq 0 3 (by decide)
  have hDF : D ≠ F := hneq 1 2 (by decide)
  have hDG : D ≠ G := hneq 1 3 (by decide)
  have hFG : F ≠ G := hneq 2 3 (by decide)
  have purePair (a r s l : Good) (har : a ≠ r) (has : a ≠ s)
      (hr : r ∈ B) (hs : s ∈ B) (hl : l ∉ B) :
      ({a,l} : Finset Good) ⊆ pureGoods r s := by
    intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with hg | hg
    · subst g
      exact mem_pureGoods.mpr ⟨har,has⟩
    · subst g
      exact outside_cores_mem_pure B r s l hr hs hl
  have hgainT : value w 1 (X 1) < value w 1 (Y 1) := by
    have hv : value w 1 (Y 1) = w 1 C + w 1 x + w 1 t := by
      simp [hYshape,value,hCx,hCt,hxt,add_assoc]
    rw [hv]
    change value w 1 (X 1) < w 1 C + w 1 x + w 1 q at hquoteT
    change w 1 q ≤ w 1 t at hTqt
    linarith
  have hgainJ : value w 3 (X 3) < value w 3 (Y 3) := by
    simpa [hYshape,value,hDq,w,B] using hhardJ
  have hgains (i : Agent) : value w i (X i) ≤ value w i (Y i) := by
    fin_cases i
    · simpa [hYshape,w,B] using hgain0
    · exact hgainT.le
    · simpa [hYshape,w,B] using hgain2
    · exact hgainJ.le
  have hJraw : v 3 G < value v 3 ({D,q} : Finset Good) := by
    have hJ := hhardJ
    change value w 3 (X 3) < w 3 D + w 3 q at hJ
    have hraw : v 3 G < v 3 D + v 3 q := by
      simp [w,B,hXshape,value,coreShift,hqB] at hJ
      linarith
    simpa [value,hDq] using hraw
  have hTCx : v 1 D < value v 1 ({C,x} : Finset Good) := by
    have hOld : value w 1 (X 1) = w 1 D + w 1 t := by
      simp [hXshape,value,hDt]
    have hscalar : w 1 D < w 1 C + w 1 x := by
      change value w 1 (X 1) < w 1 C + w 1 x + w 1 q at hquoteT
      change w 1 q ≤ w 1 t at hTqt
      rw [hOld] at hquoteT
      linarith
    have hraw : v 1 D < v 1 C + v 1 x := by
      simp [w,B,coreShift,hxB] at hscalar
      linarith
    simpa [value,hCx] using hraw
  have hRshape : (R0 = {G} ∧ R2 = {F,p}) ∨ (R0 = {F,p} ∧ R2 = {G}) := by
    rcases hfrozen with h | h
    · exact Or.inl ⟨h.1,h.2.1⟩
    · exact Or.inr ⟨h.1,h.2.1⟩
  have hFpNative : ∃ r, native r = k ∧ v r (native r) ≤ value v r ({F,p} : Finset Good) := by
    rcases hfrozen with h | h
    · exact ⟨2,h.2.2.2.1,by simpa [h.2.2.2.1] using h.2.2.2.2⟩
    · exact ⟨0,h.2.2.1,by simpa [h.2.2.1] using h.2.2.2.2⟩
  have hFrozenFloor (i : Agent) (hi : i = 0 ∨ i = 2) :
      v i (native i) ≤ value v i (Y i) := by
    rcases hi with rfl | rfl
    · rcases hfrozen with h | h
      · simp [hYshape,h.1,h.2.2.1,value]
      · simpa [hYshape,h.1,h.2.2.1] using h.2.2.2.2
    · rcases hfrozen with h | h
      · simpa [hYshape,h.2.1,h.2.2.2.1] using h.2.2.2.2
      · simp [hYshape,h.2.1,h.2.2.2.1,value]
  have hFpCx : Disjoint ({F,p} : Finset Good) ({C,x} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have haX : a ∈ X 2 := by simpa [hXshape] using ha
    have hbX : a ∈ X 0 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> simp [hXshape]
    exact Finset.disjoint_left.mp (hm.eligible.1.disjoint 2 0 (by decide)) haX hbX
  have hFpDq : Disjoint ({F,p} : Finset Good) ({D,q} : Finset Good) := by
    rcases hRshape with h | h
    · simpa [hYshape,h.2] using hY.disjoint 2 3 (by decide)
    · simpa [hYshape,h.1] using hY.disjoint 0 3 (by decide)
  have hCtDq : Disjoint ({C,t} : Finset Good) ({D,q} : Finset Good) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have haX : a ∈ Y 1 := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> simp [hYshape]
    exact Finset.disjoint_left.mp (hY.disjoint 1 3 (by decide)) haX
      (by simpa [hYshape] using hb)
  rcases hk with hk | hk | hk
  · rw [hk] at hinter hNativeT
    have hW : ({D,q} : Finset Good) ∈ paidSupport v native (pureGoods C G) :=
      mem_paidSupport.mpr ⟨3,purePair D C G q hCD.symm hDG hCB hGB hqB,
        by simp [hDq],by simpa [hNativeJ] using hJraw.le⟩
    obtain ⟨r,hr,hpaid⟩ := hFpNative
    have hcap := paid_support_caps_disjoint_pair v native (pureGoods C G) hinter
      {D,q} hW {F,p} (purePair F C G p hCF.symm hFG hCB hGB hpB)
      (by simp [hFp]) hFpDq r
    exact (not_lt_of_ge hpaid) hcap
  · rw [hk] at hinter hNativeT
    have hW : ({C,x} : Finset Good) ∈ paidSupport v native (pureGoods D G) :=
      mem_paidSupport.mpr ⟨1,purePair C D G x hCD hCG hDB hGB hxB,
        by simp [hCx],by simpa [hNativeT] using hTCx.le⟩
    obtain ⟨r,hr,hpaid⟩ := hFpNative
    have hcap := paid_support_caps_disjoint_pair v native (pureGoods D G) hinter
      {C,x} hW {F,p} (purePair F D G p hDF.symm hFG hDB hGB hpB)
      (by simp [hFp]) hFpCx r
    exact (not_lt_of_ge hpaid) hcap
  · rw [hk] at hinter hNativeT
    have hW : ({D,q} : Finset Good) ∈ paidSupport v native (pureGoods F G) :=
      mem_paidSupport.mpr ⟨3,purePair D F G q hDF hDG hFB hGB hqB,
        by simp [hDq],by simpa [hNativeJ] using hJraw.le⟩
    have hCtgate (i : Agent) (hi : i ≠ 1) : w i C + w i t ≤ value w i (Y i) := by
      have hfloor : v i (native i) ≤ value v i (Y i) := by
        fin_cases i
        · exact hFrozenFloor 0 (Or.inl rfl)
        · exact False.elim (hi rfl)
        · exact hFrozenFloor 2 (Or.inr rfl)
        · simpa [hYshape,hNativeJ] using hJraw.le
      exact shifted_mixed_head_paid_of_native_disjoint_pair v B z native (pureGoods F G)
        hinter {D,q} hW C t hCB htB
        (purePair C F G t hCF hCG hFB hGB htB) hCtDq Y hY.cores i hfloor
    have hCxold (i : Agent) : w i C + w i x ≤ value w i (X i) := by
      have hh := hsourceC i
      change w i C + w i x + w i y ≤ value w i (X i) at hh
      linarith [hnn i y]
    have hDold (i : Agent) : w i D ≤ value w i (X i) := by
      have hh := hsourceD i
      change w i D + w i t ≤ value w i (X i) at hh
      linarith [hnn i t]
    have hFold (i : Agent) : w i F ≤ value w i (X i) := by
      have hh := hm.eligible.2.1 i 2 p (by simp [hXshape])
      simpa [hXshape,value,hFp,hFp.symm,w,B] using hh
    have hblocks (j : Agent) : Y j = {C,x,t} ∨ Y j = {D,q} ∨
        Y j = {F,p} ∨ Y j = {G} := by
      fin_cases j
      · rcases hRshape with h | h
        · exact Or.inr (Or.inr (Or.inr (by simp [hYshape,h.1])))
        · exact Or.inr (Or.inr (Or.inl (by simp [hYshape,h.1])))
      · exact Or.inl (by simp [hYshape])
      · rcases hRshape with h | h
        · exact Or.inr (Or.inr (Or.inl (by simp [hYshape,h.2])))
        · exact Or.inr (Or.inr (Or.inr (by simp [hYshape,h.2])))
      · exact Or.inr (Or.inl (by simp [hYshape]))
    have hsize : physicalLoad Y ≤ 8 := by
      rcases hRshape with h | h <;>
        simp [physicalLoad,hYshape,h.1,h.2,Fin.sum_univ_four,hCx,hCt,hxt,hFp,hDq]
    exact no_opposite_root_trial_with_paid_head w hnn B lower X Y hm hY hsize
      C D F G x t p q hCx hCt hxt hDq hFp 1 (by simp [hYshape]) hblocks hgains
      ⟨1,hgainT⟩ hCxold hDold hFold
      (fun i => hpremium i C hCB t htB)
      (fun i => hpremium i D hDB q hqB)
      (fun i => hpremium i F hFB p hpB) hCtgate

end Pro22TwoClans
