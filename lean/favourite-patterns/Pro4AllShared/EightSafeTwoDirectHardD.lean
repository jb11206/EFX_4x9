import Pro4AllShared.EightSafeGeometry

/-!
# Strict direct nonsource refund: all remaining hard D prices

In normalized old labels A:T={m,a,b}, B:P={p,q}, C:e,
D:Q={d,s}, free x, assume the actual hard D bill a+m+s>d+q.
The exact strict-crop consequences are stated as price premises. The
recut works for all C b/x ranks and all B d/p ranks, with literal zeros.

This is a scoped theorem for the direct low-local-floor refund dispatch.
It is not itself the whole `SafeZeroOneCompletion.two` field.
-/

set_option linter.unusedTactic false

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

namespace SafeTwoDirectHardD

def N : Finset Good := {2,1,7}
def P : Finset Good := {4,5}
def S : Finset Good := {4,8}
def R : Finset Good := {6,5}
def L : Finset Good := {6,3,8}

private theorem card_N_erase {g : Good} (hg : g ∈ N) :
    (N.erase g).card = 2 := by
  rw [Finset.card_erase_of_mem hg]
  decide

private theorem card_head {J : Finset Good} (hJ : J.card = 3)
    {g : Good} (hg : g ∈ J) : (J.erase g).card = 2 := by
  rw [Finset.card_erase_of_mem hg, hJ]

private theorem disj_sub {U V : Finset Good} {g : Good} (h : Disjoint U V) :
    Disjoint (U.erase g) V :=
  Finset.disjoint_of_subset_left (Finset.erase_subset _ _) h

macro "hard_static_cover" : tactic => `(tactic|
  (intro g
   fin_cases g <;> first
     | exact ⟨0, by decide⟩
     | exact ⟨1, by decide⟩
     | exact ⟨2, by decide⟩
     | exact ⟨3, by decide⟩))

theorem complete
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i 0) (hf : IsLocalFloor v 0 f)
    (hCpx : v 2 0 < v 2 4 + v 2 8)
    (hCqs : v 2 0 ≤ v 2 6 + v 2 7)
    (hCsx : v 2 7 ≤ v 2 8) (hCqx : v 2 5 ≤ v 2 8)
    (hCam : v 2 2 + v 2 1 ≤ v 2 0)
    (hCax : v 2 2 + v 2 8 ≤ v 2 0)
    (hCmx : v 2 1 + v 2 8 ≤ v 2 0)
    (hCbx : v 2 3 + v 2 8 ≤ v 2 0)
    (hBP : v 1 0 ≤ v 1 4 + v 1 5)
    (hBbp : v 1 3 ≤ v 1 4) (hBxq : v 1 8 ≤ v 1 5)
    (hDR : v 3 0 ≤ v 3 6 + v 3 5)
    (hDN : v 3 6 + v 3 5 < v 3 2 + v 3 1 + v 3 7)
    (hDqb : v 3 3 ≤ v 3 5) (hDqx : v 3 8 ≤ v 3 5)
    (hDdp : v 3 4 ≤ v 3 6) (hDdq : v 3 5 ≤ v 3 6) :
    HasCompleteEFX v := by
  classical
  by_contra hNo
  have hS : v 2 0 ≤ value v 2 S := by simpa [S, value] using hCpx.le
  have hR : v 3 0 ≤ value v 3 R := by simpa [R, value] using hDR
  have hN : v 3 0 ≤ value v 3 N := by norm_num [N, value]; linarith
  have hCbare : HeadBound v 2 N (v 2 0) := by
    intro g hg
    fin_cases g <;> norm_num [N] at hg <;> norm_num [N,value] <;> linarith
  have hAbare : HeadBound v 0 N (v 0 0) := by
    intro g hg
    by_contra! hh
    let Y : Agent → Finset Good := ![N.erase g,{0},S,R]
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := Y) (r := 1) hn he hf
    · exact safe_four_vector_disjoint (disj_sub (by decide)) (disj_sub (by decide))
        (disj_sub (by decide)) (by decide) (by decide) (by decide)
    · rfl
    · have hc := card_N_erase hg
      intro i hi
      fin_cases i <;> (try norm_num at hi) <;> norm_num [Y, hc, S, R]
    · intro i
      fin_cases i
      · exact hh.le
      · simp [Y, value]
      · exact hS
      · exact hR
  have hBbare : HeadBound v 1 N (v 1 0) := by
    intro g hg
    by_contra! hh
    let Y : Agent → Finset Good := ![{0},N.erase g,S,R]
    apply hNo
    apply safe_all_e_seven_of_disjoint (f := f) (Y := Y) (r := 0) hn he hf
    · exact safe_four_vector_disjoint ((disj_sub (by decide)).symm)
        (by decide) (by decide) (disj_sub (by decide)) (disj_sub (by decide)) (by decide)
    · rfl
    · have hc := card_N_erase hg
      intro i hi
      fin_cases i <;> (try norm_num at hi) <;> norm_num [Y, hc, S, R]
    · intro i
      fin_cases i
      · simp [Y, value]
      · exact hh.le
      · exact hS
      · exact hR
  by_cases hBd : v 1 6 ≤ v 1 4
  · have hPC : v 2 0 ≤ value v 2 L := by
      have hh := hn 2 3
      norm_num [L, value]
      linarith
    have hP : v 1 0 ≤ value v 1 P := by simpa [P,value] using hBP
    have hBdB : v 1 6 + v 1 3 ≤ v 1 4 + v 1 5 := by
      by_contra! hbad
      let Y : Agent → Finset Good := ![{0},{6,3},{4,8},N]
      apply hNo
      apply safe_all_e_eight_of_receipt_heads (f := f) (Y := Y) (r := 0) (t := 3)
        hn he hf (by decide) rfl (by decide) (by decide)
      · intro i
        fin_cases i
        · simp [Y, value]
        · norm_num [Y,value]; linarith
        · exact hS
        · exact hN
      · intro i hi
        fin_cases i
        · exact headBound_mono_budget hAbare (by simp [Y,value])
        · apply headBound_mono_budget hBbare
          norm_num [Y,value]
          linarith
        · exact headBound_mono_budget hCbare hS
        · exact False.elim (hi rfl)
    have hBC : HeadBound v 1 L (value v 1 P) := by
      intro g hg
      fin_cases g <;> norm_num [L] at hg <;> norm_num [L,P,value] <;> linarith
    have hAC : HeadBound v 0 L (v 0 0) := by
      intro g hg
      by_contra! hh
      let Y : Agent → Finset Good := ![L.erase g,P,{0},N]
      apply hNo
      refine safe_all_e_eight_of_receipt_heads (f := f) (Y := Y) (r := 2) (t := 3)
        hn he hf ?_ rfl (by decide) ?_ ?_ ?_
      · exact safe_four_vector_disjoint (disj_sub (by decide)) (disj_sub (by decide))
          (disj_sub (by decide)) (by decide) (by decide) (by decide)
      · have hLc : L.card = 3 := by decide
        have hc := card_head hLc hg
        intro i hi
        fin_cases i <;> (try norm_num at hi) <;> norm_num [Y,hc,P,N]
      · intro i
        fin_cases i
        · exact hh.le
        · exact hP
        · simp [Y,value]
        · exact hN
      · intro i hi
        fin_cases i
        · exact headBound_mono_budget hAbare hh.le
        · exact headBound_mono_budget hBbare hP
        · exact headBound_mono_budget hCbare (by simp [Y,value])
        · exact False.elim (hi rfl)
    have hDC : HeadBound v 3 L (value v 3 N) := by
      intro g hg
      fin_cases g <;> norm_num [L] at hg <;> norm_num [L,N,value] <;> linarith
    let Y : Agent → Finset Good := ![{0},P,L,N]
    apply hNo
    have hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) := by decide
    refine ⟨Y,complete_of_disjoint_cover hdis (by hard_static_cover),?_⟩
    apply literalEFX_of_disjoint_pure_heads hn hf hdis (r := 0) rfl
    · intro i
      fin_cases i
      · simpa [Y,value] using hf.le_favorite he 0
      · exact (hf.le_favorite he 1).trans hP
      · exact (hf.le_favorite he 2).trans hPC
      · exact (hf.le_favorite he 3).trans hN
    · intro i j hij hj
      fin_cases j
      · norm_num [Y] at hj
      · norm_num [Y,P] at hj
      · fin_cases i
        · simpa [Y,value] using hAC
        · exact hBC
        · exact False.elim (hij rfl)
        · exact hDC
      · fin_cases i
        · simpa [Y,value] using hAbare
        · exact headBound_mono_budget hBbare hP
        · exact headBound_mono_budget hCbare hPC
        · exact False.elim (hij rfl)
  have hBd' := le_of_not_ge hBd
  have layout {J K : Finset Good}
      (h0J : Disjoint {0} J) (h0K : Disjoint {0} K)
      (hJK : Disjoint J K) (hJN : Disjoint J N) (hKN : Disjoint K N)
      (hJc : J.card = 3) (hKc : K.card = 2)
      (hcomplete : Complete (![({0} : Finset Good),J,K,N] : Agent → Finset Good))
      (hJB : v 1 0 ≤ value v 1 J) (hKC : v 2 0 ≤ value v 2 K)
      (hCJ : HeadBound v 2 J (value v 2 K))
      (hDJ : HeadBound v 3 J (value v 3 N)) : HasCompleteEFX v := by
    have hAJ : HeadBound v 0 J (v 0 0) := by
      intro g hg
      by_contra! hh
      let Y : Agent → Finset Good := ![J.erase g,{0},K,N]
      apply hNo
      apply safe_all_e_eight_of_receipt_heads (f := f) (Y := Y) (r := 1) (t := 3)
        hn he hf
      · exact safe_four_vector_disjoint (disj_sub h0J.symm) (disj_sub hJK)
          (disj_sub hJN) h0K (by decide) hKN
      · rfl
      · decide
      · have hc := card_head hJc hg
        intro i hi
        fin_cases i <;> (try norm_num at hi) <;> norm_num [Y,hc,hKc,N]
      · intro i
        fin_cases i
        · exact hh.le
        · simp [Y,value]
        · exact hKC
        · exact hN
      · intro i hi
        fin_cases i
        · exact headBound_mono_budget hAbare hh.le
        · exact headBound_mono_budget hBbare (by simp [Y,value])
        · exact headBound_mono_budget hCbare hKC
        · exact False.elim (hi rfl)
    let Y : Agent → Finset Good := ![{0},J,K,N]
    have hdis := safe_four_vector_disjoint h0J h0K (by decide) hJK hJN hKN
    refine ⟨Y,hcomplete,?_⟩
    apply literalEFX_of_disjoint_pure_heads hn hf hdis (r := 0) rfl
    · intro i
      fin_cases i
      · simpa [Y,value] using hf.le_favorite he 0
      · exact (hf.le_favorite he 1).trans hJB
      · exact (hf.le_favorite he 2).trans hKC
      · exact (hf.le_favorite he 3).trans hN
    · intro i j hij hj
      fin_cases j
      · norm_num [Y] at hj
      · fin_cases i
        · simpa [Y,value] using hAJ
        · exact False.elim (hij rfl)
        · exact hCJ
        · exact hDJ
      · norm_num [Y,hKc] at hj
      · fin_cases i
        · simpa [Y,value] using hAbare
        · exact headBound_mono_budget hBbare hJB
        · exact headBound_mono_budget hCbare hKC
        · exact False.elim (hij rfl)
  apply hNo
  have hCpb : v 2 3 < v 2 4 := by linarith
  have hB3 := hn 1 3
  have hB8 := hn 1 8
  by_cases hCpd : v 2 4 ≤ v 2 6
  · by_cases hCxb : v 2 8 ≤ v 2 3
    · apply layout (J := {4,5,8}) (K := {6,3})
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (complete_of_disjoint_cover (by decide) (by hard_static_cover))
      · norm_num [value]; linarith
      · norm_num [value]; linarith
      · intro g hg
        fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
      · intro g hg
        fin_cases g <;> norm_num at hg <;> norm_num [value,N] <;> linarith
    · apply layout (J := {4,5,3}) (K := {6,8})
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (complete_of_disjoint_cover (by decide) (by hard_static_cover))
      · norm_num [value]; linarith
      · norm_num [value]; linarith
      · have hh := le_of_not_ge hCxb
        intro g hg
        fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
      · intro g hg
        fin_cases g <;> norm_num at hg <;> norm_num [value,N] <;> linarith
  · have hCdp := le_of_not_ge hCpd
    by_cases hCxb : v 2 8 ≤ v 2 3
    · apply layout (J := {6,5,8}) (K := {4,3})
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (complete_of_disjoint_cover (by decide) (by hard_static_cover))
      · norm_num [value]; linarith
      · norm_num [value]; linarith
      · intro g hg
        fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
      · intro g hg
        fin_cases g <;> norm_num at hg <;> norm_num [value,N] <;> linarith
    · apply layout (J := {6,5,3}) (K := {4,8})
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (complete_of_disjoint_cover (by decide) (by hard_static_cover))
      · norm_num [value]; linarith
      · norm_num [value]; linarith
      · have hh := le_of_not_ge hCxb
        intro g hg
        fin_cases g <;> norm_num at hg <;> norm_num [value] <;> linarith
      · intro g hg
        fin_cases g <;> norm_num at hg <;> norm_num [value,N] <;> linarith

end SafeTwoDirectHardD

#print axioms SafeTwoDirectHardD.complete

end Pro4AllShared
