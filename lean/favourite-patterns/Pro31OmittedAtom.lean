import EFXFourThird.PairCompletion
import EFXFourThird.TwoBankSeed

/-!
# The balanced custody omitted-atom exchange

Same-route source:
three-plus-one-common-favorite-custody-reduction.md, pinned at
21ec19824fc1bc2f7b8c2d1597c4aaee30ecfc24.

This file proves the disjoint native-pair entrance and the generic
pair-cap exchange. The two cheapest omissions may be the SAME physical
good. In particular no distinct-omission assumption is used before the
strict minority ordering has been proved.

STATUS: UNCHECKED. No Lean installation was available and the execution
environment became unavailable before replay.
-/

namespace Pro31ThreeAgainstOne
open EFXThirdMethod.Foundation EFXFourThird

set_option maxHeartbeats 4000000

/-- Two distinct majority sponsors of disjoint native pairs outside the
two physical anchors enter the checkpoint's four-paid-pair theorem. -/
theorem complete_two_native_majority_pairs
    {v : Valuation} (hn : Nonnegative v) (x y : Good) (hxy : x ≠ y)
    (hf : ∀ i : Agent, Favorite v i (if i = 3 then y else x))
    (a b : Agent) (ha3 : a ≠ 3) (hb3 : b ≠ 3) (hab : a ≠ b)
    (U V : Finset Good) (hU : U.card = 2) (hV : V.card = 2)
    (hUV : Disjoint U V)
    (hx : x ∉ U ∪ V) (hy : y ∉ U ∪ V)
    (ha : v a x ≤ value v a U) (hb : v b x ≤ value v b V) :
    HasCompleteEFX v := by
  classical
  obtain ⟨c, hac, hbc, hc3⟩ :
      ∃ c : Agent, a ≠ c ∧ b ≠ c ∧ c ≠ 3 := by
    fin_cases a <;> fin_cases b
    all_goals first | exact (ha3 rfl).elim | exact (hb3 rfl).elim | exact (hab rfl).elim | skip
    all_goals first
      | exact ⟨0, by decide, by decide, by decide⟩
      | exact ⟨1, by decide, by decide, by decide⟩
      | exact ⟨2, by decide, by decide, by decide⟩
  let p : Agent → Good := fun i => if i = 3 then y else x
  obtain ⟨S, g, hs⟩ := seed_of_two_paid_banks (v := v) (p := p)
    hn hab hac ha3 hbc hb3 hc3 U V hU hV hUV
    (by simpa [p, ha3] using ha) (by simpa [p, hb3] using hb)
    (by simpa [p, hc3] using hx) (by simpa [p] using hy)
    (by simpa [p, hc3] using hxy)
  exact complete_four_paid_pairs hn hf hs

private theorem subset_erase_insert
    {P U : Finset Good} {q : Good}
    (hU : U ⊆ insert q P) : U.erase q ⊆ P := by
  intro t ht
  rcases Finset.mem_insert.mp (hU (Finset.mem_of_mem_erase ht)) with he | hp
  · exact False.elim ((Finset.mem_erase.mp ht).1 he)
  · exact hp

/-- If a three-good source has native heads at two different majority
rows, deleting a cheapest physical atom at the source holder leaves a
quartet whose EVERY pair is capped by EVERY majority favorite.

The omitted atoms r and q are allowed to coincide. The C-row exchange
replaces q by r only when the proposed pair actually contains q. -/
theorem pair_caps_after_cheapest_omission
    {v : Valuation} (hn : Nonnegative v) (x y : Good) (hxy : x ≠ y)
    (hf : ∀ i : Agent, Favorite v i (if i = 3 then y else x))
    (hno : ¬ HasCompleteEFX v)
    (a c : Agent) (ha3 : a ≠ 3) (hc3 : c ≠ 3) (hac : a ≠ c)
    (P Q : Finset Good) (hPQ : Disjoint P Q)
    (hx : x ∉ P ∪ Q) (hy : y ∉ P ∪ Q)
    (hQ : Q.card = 3)
    (r q : Good) (hr : r ∈ Q) (hq : q ∈ Q)
    (hmin : ∀ t ∈ Q, v c q ≤ v c t)
    (hnativeA : v a x ≤ value v a (Q.erase r))
    (hnativeC : v c x ≤ value v c (Q.erase q)) :
    ∀ i : Agent, i ≠ 3 → ∀ U : Finset Good,
      U ⊆ insert q P → U.card = 2 → value v i U ≤ v i x := by
  classical
  have hRr : (Q.erase r).card = 2 := by
    rw [Finset.card_erase_of_mem hr, hQ]
  have hRq : (Q.erase q).card = 2 := by
    rw [Finset.card_erase_of_mem hq, hQ]
  have hT : insert q P ⊆ P ∪ Q := by
    intro t ht
    rcases Finset.mem_insert.mp ht with he | hp
    · exact Finset.mem_union_right _ (he.symm ▸ hq)
    · exact Finset.mem_union_left _ hp
  have hdisq : Disjoint (insert q P) (Q.erase q) := by
    apply Finset.disjoint_left.mpr
    intro t ht htq
    rcases Finset.mem_insert.mp ht with he | hp
    · exact (Finset.mem_erase.mp htq).1 he
    · exact (Finset.disjoint_left.mp hPQ) hp (Finset.mem_of_mem_erase htq)
  intro i hi U hUT hU
  by_contra hbad
  have hfund : v i x ≤ value v i U := (not_le.mp hbad).le
  by_cases hic : i = c
  · subst i
    by_cases hqu : q ∈ U
    · let W := insert r (U.erase q)
      have hUP := subset_erase_insert hUT
      have hrP : r ∉ P := by
        intro hp
        exact (Finset.disjoint_left.mp hPQ) hp hr
      have hrU : r ∉ U.erase q := fun hh => hrP (hUP hh)
      have hWcard : W.card = 2 := by
        simp only [W, Finset.card_insert_of_notMem hrU,
          Finset.card_erase_of_mem hqu, hU]
      have hWsub : W ⊆ P ∪ Q := by
        intro t ht
        rcases Finset.mem_insert.mp ht with he | hu
        · exact Finset.mem_union_right _ (he.symm ▸ hr)
        · exact Finset.mem_union_left _ (hUP hu)
      have hWr : Disjoint W (Q.erase r) := by
        apply Finset.disjoint_left.mpr
        intro t ht htr
        rcases Finset.mem_insert.mp ht with he | hu
        · exact (Finset.mem_erase.mp htr).1 he
        · exact (Finset.disjoint_left.mp hPQ) (hUP hu)
            (Finset.mem_of_mem_erase htr)
      have hWnative : v c x ≤ value v c W := by
        have hprice := hmin r hr
        have hOld := value_erase v c q U hqu
        have hNew := value_insert v c r (U.erase q) hrU
        change value v c W = v c r + value v c (U.erase q) at hNew
        linarith
      have hanchors (z : Good) (hz : z ∉ P ∪ Q) :
          z ∉ W ∪ Q.erase r := by
        intro hz'
        rcases Finset.mem_union.mp hz' with hW | hR
        · exact hz (hWsub hW)
        · exact hz (Finset.mem_union_right _ (Finset.mem_of_mem_erase hR))
      exact hno (complete_two_native_majority_pairs hn x y hxy hf
        c a hc3 ha3 hac.symm W (Q.erase r) hWcard hRr hWr
        (hanchors x hx) (hanchors y hy) hWnative hnativeA)
    · have hUP : U ⊆ P := by
        intro t ht
        rcases Finset.mem_insert.mp (hUT ht) with he | hp
        · exact False.elim (hqu (he ▸ ht))
        · exact hp
      have hUr : Disjoint U (Q.erase r) := by
        apply Finset.disjoint_left.mpr
        intro t ht htr
        exact (Finset.disjoint_left.mp hPQ) (hUP ht) (Finset.mem_of_mem_erase htr)
      have hanchors (z : Good) (hz : z ∉ P ∪ Q) :
          z ∉ U ∪ Q.erase r := by
        intro hz'
        rcases Finset.mem_union.mp hz' with hU' | hR
        · exact hz (Finset.mem_union_left _ (hUP hU'))
        · exact hz (Finset.mem_union_right _ (Finset.mem_of_mem_erase hR))
      exact hno (complete_two_native_majority_pairs hn x y hxy hf
        c a hc3 ha3 hac.symm U (Q.erase r) hU hRr hUr
        (hanchors x hx) (hanchors y hy) hfund hnativeA)
  · have hUq : Disjoint U (Q.erase q) := hdisq.mono_left hUT
    have hanchors (z : Good) (hz : z ∉ P ∪ Q) :
        z ∉ U ∪ Q.erase q := by
      intro hz'
      rcases Finset.mem_union.mp hz' with hU' | hR
      · exact hz (hT (hUT hU'))
      · exact hz (Finset.mem_union_right _ (Finset.mem_of_mem_erase hR))
    exact hno (complete_two_native_majority_pairs hn x y hxy hf
      i c hi hc3 hic U (Q.erase q) hU hRq hUq
      (hanchors x hx) (hanchors y hy) hfund hnativeC)

end Pro31ThreeAgainstOne
