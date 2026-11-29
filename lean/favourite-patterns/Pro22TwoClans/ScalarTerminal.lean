import Pro22TwoClans.ScalarMaximum
import Pro22TwoClans.PaidSupport

/-!
# The opposite-source hard-root terminal with native F

This is the final F=k recut in the pinned dominant-two-mark proof.  Its
physical packet sizes are 3+1+2+2: it has eight assigned goods.  The correct
exit is a strict scalar Pareto improvement, not a complete allocation.
The old pad t is released.  All literal raw heads are proved first, then
the nonnegative core shift is restored.

                                                            
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

/-- The global physical intersecting-family hypothesis includes two
funding witnesses at the same actual row.  A pair disjoint from any paid
pair is strictly below every actual native price. -/
theorem paid_support_caps_disjoint_pair
    (v : Valuation) (native : Agent → Good) (L : Finset Good)
    (hinter : ∀ A ∈ paidSupport v native L, ∀ B ∈ paidSupport v native L,
      ∃ g, g ∈ A ∧ g ∈ B)
    (W : Finset Good) (hW : W ∈ paidSupport v native L)
    (Q : Finset Good) (hQL : Q ⊆ L) (hQ : Q.card = 2)
    (hdis : Disjoint Q W) (i : Agent) :
    value v i Q < v i (native i) := by
  by_contra! hpaid
  have hQpaid : Q ∈ paidSupport v native L :=
    mem_paidSupport.mpr ⟨i,hQL,hQ,hpaid⟩
  obtain ⟨g,hgQ,hgW⟩ := hinter Q hQpaid W hW
  exact Finset.disjoint_left.mp hdis hgQ hgW

/-- Every physical deletion from a pure triple disjoint from a paid pair
is a genuine physical pair and is below native, including the deletion
of the triple's scalar core and observer-zero lows. -/
theorem paid_support_caps_disjoint_triple_heads
    (v : Valuation) (native : Agent → Good) (L : Finset Good)
    (hinter : ∀ A ∈ paidSupport v native L, ∀ B ∈ paidSupport v native L,
      ∃ g, g ∈ A ∧ g ∈ B)
    (W : Finset Good) (hW : W ∈ paidSupport v native L)
    (Q : Finset Good) (hQL : Q ⊆ L) (hQ : Q.card = 3)
    (hdis : Disjoint Q W) :
    ∀ i g, g ∈ Q → value v i (Q.erase g) < v i (native i) := by
  intro i g hg
  have hc : (Q.erase g).card = 2 := by rw [Finset.card_erase_of_mem hg,hQ]
  have hd : Disjoint (Q.erase g) W := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    exact Finset.disjoint_left.mp hdis (Finset.mem_of_mem_erase ha) hb
  exact paid_support_caps_disjoint_pair v native L hinter W hW
    (Q.erase g) ((Finset.erase_subset _ _).trans hQL) hc hd i

/-- Physical verification of the eight-good terminal recut.  The source
double retains A, the old I pair is frozen, q enters at J, and the old
single pad t is released. -/
theorem dominant_hard_root_terminal_stock
    (C D F G t p q : Good) (A : Finset Good)
    (X Y : Agent → Finset Good)
    (hXshape : X = ![insert C A,{D,t},{F,p},{G}])
    (hYshape : Y = ![insert D A,{G},{F,p},{C,q}])
    (hX : PartialCoreState {C,D,F,G} X)
    (hAlow : ∀ g ∈ A, g ∉ ({C,D,F,G} : Finset Good))
    (hplow : p ∉ ({C,D,F,G} : Finset Good))
    (hq : ∀ i, q ∉ X i) :
    PartialCoreState {C,D,F,G} Y := by
  classical
  let b : Agent → Good := ![C,D,F,G]
  let T : Agent → Finset Good := ![A,∅,{p},{q}]
  let e : Equiv.Perm Agent := pathPerm 0 [1,3]
  have hb (i : Agent) : b i ∈ ({C,D,F,G} : Finset Good) := by
    fin_cases i <;> simp [b]
  have hbX (i : Agent) : b i ∈ X i := by
    fin_cases i <;> simp [b,hXshape]
  have hinj := hX.cores_injective b hbX
  have hcover := hX.cores_cover b hb hbX
  have hqB := hX.free_not_core hq
  have hpA : p ∉ A := by
    intro hpA
    exact Finset.disjoint_left.mp (hX.disjoint 0 2 (by decide))
      (show p ∈ X 0 by simp [hXshape,hpA])
      (show p ∈ X 2 by simp [hXshape])
  have hqA : q ∉ A := by
    intro hqA
    exact hq 0 (by simp [hXshape,hqA])
  have hpq : p ≠ q := by
    intro he
    exact hq 2 (by simp [hXshape,← he])
  have havoid (i : Agent) (g : Good) (hg : g ∈ T i) :
      g ∉ ({C,D,F,G} : Finset Good) := by
    fin_cases i
    · exact hAlow g (by simpa [T] using hg)
    · simp [T] at hg
    · have he : g = p := by simpa [T] using hg
      simpa [he] using hplow
    · have he : g = q := by simpa [T] using hg
      simpa [he] using hqB
  have hdis (i j : Agent) (hij : i ≠ j) : Disjoint (T i) (T j) := by
    fin_cases i <;> fin_cases j <;> simp_all [T,hpq.symm]
  have hnew : PartialCoreState {C,D,F,G} (fun i => insert (b (e i)) (T i)) :=
    assemble_partial_core_state {C,D,F,G} (fun i => b (e i)) T
      (fun i => hb (e i)) (hinj.comp e.injective)
      (fun g hg => by
        obtain ⟨i,hi⟩ := hcover g hg
        exact ⟨e.symm i,by simpa using hi⟩)
      havoid hdis
  have heq : Y = fun i => insert (b (e i)) (T i) := by
    funext i
    fin_cases i <;> simp [hYshape,b,T,e,pathPerm,Equiv.swap_apply_def]
  rw [heq]
  exact hnew

/-- The terminal native-F hard-root recut.  The stock premise is purely
physical: one retained core per new packet, disjoint packets, and all
cores retained.  The price hypotheses are the exact old native floor,
weak C+q quote, hard D+q quote, ordinary T-to-bare-J arrow, and hard
bare-J C+q quote of the pinned route.  No new EFX conclusion is assumed.

The same globally intersecting paid edge C+q caps all three physical
heads of D+A at every rival.  This also proves the low-low core-deletion
head directly from the paid graph. -/
theorem no_dominant_hard_root_native_F
    (v : Valuation) (hn : Nonnegative v) (B : Finset Good) (z : Agent → ℝ)
    (hz : ∀ i, 0 ≤ z i)
    (C D F G t p q : Good) (A : Finset Good)
    (hA : A.card = 2) (hCA : C ∉ A) (hDA : D ∉ A) (hCq : C ≠ q)
    (X Y : Agent → Finset Good)
    (hXshape : X = ![insert C A,{D,t},{F,p},{G}])
    (hYshape : Y = ![insert D A,{G},{F,p},{C,q}])
    (hY : PartialCoreState B Y)
    (lower : Agent → ℝ)
    (hm : CoreBoundedMaximum (coreShift v B z) B lower 8 X)
    (hp : ∀ i, Favorite v i ((![F,G,F,G] : Agent → Good) i))
    (hinter : ∀ U ∈ paidSupport v (![F,G,F,G] : Agent → Good) (pureGoods F G),
      ∀ V ∈ paidSupport v (![F,G,F,G] : Agent → Good) (pureGoods F G),
        ∃ g, g ∈ U ∧ g ∈ V)
    (hWpure : ({C,q} : Finset Good) ⊆ pureGoods F G)
    (hQpure : insert D A ⊆ pureGoods F G)
    (hfloorS : v 0 F ≤ value v 0 (X 0))
    (hweakC : v 0 C + v 0 q ≤ value v 0 (X 0))
    (hhardD : value v 0 (X 0) < v 0 D + v 0 q)
    (hTarrow : value v 1 (X 1) < v 1 G)
    (hJquote : v 3 G < value v 3 ({C,q} : Finset Good)) : False := by
  classical
  let native : Agent → Good := ![F,G,F,G]
  have hCD : v 0 C < v 0 D := by linarith
  have hgainS : value v 0 (X 0) < value v 0 (Y 0) := by
    simp only [hXshape,hYshape,Matrix.cons_val_zero]
    rw [value_insert v 0 C A hCA,value_insert v 0 D A hDA]
    linarith
  have hgains (i : Agent) : value v i (X i) ≤ value v i (Y i) := by
    fin_cases i
    · exact hgainS.le
    · simpa [hYshape,value] using hTarrow.le
    · simp [hXshape,hYshape]
    · simpa [hXshape,hYshape,value] using hJquote.le
  have hnative (i : Agent) : v i (native i) ≤ value v i (Y i) := by
    fin_cases i
    · exact hfloorS.trans (hgains 0)
    · simp [native,hYshape,value]
    · have hs : ({F} : Finset Good) ⊆ ({F,p} : Finset Good) := by simp
      simpa [native,hYshape,value] using value_subset_monotone hn 2 hs
    · simpa [native,hYshape] using hJquote.le
  have hW : ({C,q} : Finset Good) ∈ paidSupport v native (pureGoods F G) := by
    apply mem_paidSupport.mpr
    refine ⟨3,hWpure,by simp [hCq],?_⟩
    simpa [native] using hJquote.le
  have hQcard : (insert D A).card = 3 := by
    rw [Finset.card_insert_of_notMem hDA,hA]
  have hdis : Disjoint (insert D A) ({C,q} : Finset Good) := by
    simpa [hYshape] using hY.disjoint 0 3 (by decide)
  have hheads := paid_support_caps_disjoint_triple_heads v native (pureGoods F G)
    hinter {C,q} hW (insert D A) hQpure hQcard hdis
  have pairSize (a b : Good) : ({a,b} : Finset Good).card ≤ 2 := by
    by_cases h : a = b
    · simp [h]
    · simp [h]
  have hsmall (j : Agent) (hj : j ≠ 0) : (Y j).card ≤ 2 := by
    fin_cases j
    · exact False.elim (hj rfl)
    · simp [hYshape]
    · simpa [hYshape] using pairSize F p
    · simpa [hYshape] using pairSize C q
  have hrawEFX : LiteralEFX v Y := by
    intro i j g hg
    by_cases hj : j = 0
    · subst j
      have hgQ : g ∈ insert D A := by simpa [hYshape] using hg
      simpa [hYshape] using (hheads i g hgQ).le.trans (hnative i)
    · exact (small_bundle_head_le_favorite v hn i (native i) (hp i) (Y j)
        (hsmall j hj) g hg).trans (hnative i)
  have hscalarEFX := coreShift_preserves_literalEFX v B z Y hz hY.cores hrawEFX
  have hsize : physicalLoad Y ≤ 8 := by
    have heq : physicalLoad Y = 3 + 1 + ({F,p} : Finset Good).card +
        ({C,q} : Finset Good).card := by
      simp [physicalLoad,hYshape,Fin.sum_univ_four,hQcard]
    have hFp := pairSize F p
    have hCq' := pairSize C q
    omega
  have hscalarGains (i : Agent) : value (coreShift v B z) i (X i) ≤
      value (coreShift v B z) i (Y i) := by
    rw [coreShift_value v B z i (X i) (hm.eligible.1.cores i),
      coreShift_value v B z i (Y i) (hY.cores i)]
    linarith [hgains i]
  apply hm.no_strict_receipt hY hscalarEFX hsize hscalarGains
  refine ⟨0,?_⟩
  rw [coreShift_value v B z 0 (X 0) (hm.eligible.1.cores 0),
    coreShift_value v B z 0 (Y 0) (hY.cores 0)]
  linarith

end Pro22TwoClans
