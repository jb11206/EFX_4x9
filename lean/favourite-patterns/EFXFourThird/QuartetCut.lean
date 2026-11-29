import EFXFourThird.MarketGuard
import EFXFourThird.ScalarStock

/-! The shared-quartet exit of the pinned three-anchor pure-atom proof. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

/-- Recut only the first two packets, without moving any frozen physical good. -/
theorem complete_recut_first_two
    {A B C D S X Y : Finset Good}
    (hOld : Complete (![A,B,C,D] : Agent → Finset Good))
    (hS0 : ScalarStock S A B) (hS1 : ScalarStock S X Y) :
    Complete (![X,Y,C,D] : Agent → Finset Good) := by
  intro t
  have oldMember (i : Agent) (h : t ∈ (![A,B,C,D] : Agent → Finset Good) i)
      (j : Agent) (h' : t ∈ (![A,B,C,D] : Agent → Finset Good) j) : i = j :=
    (hOld t).unique h h'
  have notC (ht : t ∈ S) : t ∉ C := by
    intro hc
    rw [← hS0.union_eq] at ht
    rcases Finset.mem_union.mp ht with ha | hb
    · have hu := oldMember 0 (by simpa using ha) 2 (by simpa using hc)
      exact (by decide : (0 : Agent) ≠ 2) hu
    · have hu := oldMember 1 (by simpa using hb) 2 (by simpa using hc)
      exact (by decide : (1 : Agent) ≠ 2) hu
  have notD (ht : t ∈ S) : t ∉ D := by
    intro hd
    rw [← hS0.union_eq] at ht
    rcases Finset.mem_union.mp ht with ha | hb
    · have hu := oldMember 0 (by simpa using ha) 3 (by simpa using hd)
      exact (by decide : (0 : Agent) ≠ 3) hu
    · have hu := oldMember 1 (by simpa using hb) 3 (by simpa using hd)
      exact (by decide : (1 : Agent) ≠ 3) hu
  have hXY (h : t ∈ X) : t ∉ Y := Finset.disjoint_left.mp hS1.disjoint h
  have hCD (h : t ∈ C) : t ∉ D := by
    intro h'
    have he := oldMember 2 (by simpa using h) 3 (by simpa using h')
    exact (by decide : (2 : Agent) ≠ 3) he
  have cover : t ∈ X ∨ t ∈ Y ∨ t ∈ C ∨ t ∈ D := by
    obtain ⟨i, hi, _⟩ := hOld t
    fin_cases i
    · have ha : t ∈ A := by simpa using hi
      have hs := hS0.left_subset ha
      rw [← hS1.union_eq] at hs
      rcases Finset.mem_union.mp hs with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · have hb : t ∈ B := by simpa using hi
      have hs := hS0.right_subset hb
      rw [← hS1.union_eq] at hs
      rcases Finset.mem_union.mp hs with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (by simpa using hi)))
    · exact Or.inr (Or.inr (Or.inr (by simpa using hi)))
  rcases cover with hx | hy | hc | hd
  · have hs := hS1.left_subset hx
    refine ⟨0, by simpa using hx, ?_⟩
    intro i hi
    fin_cases i <;> simp_all [hXY hx,notC hs,notD hs]
  · have hs := hS1.right_subset hy
    have noX : t ∉ X := fun h => hXY h hy
    refine ⟨1, by simpa using hy, ?_⟩
    intro i hi
    fin_cases i <;> simp_all [notC hs,notD hs]
  · have noX : t ∉ X := fun h => notC (hS1.left_subset h) hc
    have noY : t ∉ Y := fun h => notC (hS1.right_subset h) hc
    refine ⟨2, by simpa using hc, ?_⟩
    intro i hi
    fin_cases i <;> simp_all [hCD hc]
  · have noX : t ∉ X := fun h => notD (hS1.left_subset h) hd
    have noY : t ∉ Y := fun h => notD (hS1.right_subset h) hd
    have noC : t ∉ C := fun h => hCD h hd
    refine ⟨3, by simpa using hd, ?_⟩
    intro i hi
    fin_cases i <;> simp_all

theorem value_subset_monotone {v : Valuation} (hn : Nonnegative v) (i : Agent)
    {A B : Finset Good} (h : A ⊆ B) : value v i A ≤ value v i B := by
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun g _ _ => hn i g)

/-- Exact literal fixed-quartet recut: keep x bare if the observer accepts,
otherwise spend a physical 3-head and let B choose between it and x+mate. -/
theorem shared_quartet_cut
    {v : Valuation} (hn : Nonnegative v) (x y z : Good)
    (hp : ∀ i, Favorite v i (threeAnchors x y z i))
    (W C D : Finset Good) (hW : W.card = 4) (hC : C.card = 2) (hD : D.card = 2)
    (hStock : Complete (![({x} : Finset Good),W,C,D] : Agent → Finset Good))
    (pureCap : ∀ U : Finset Good, U ⊆ W → U.card = 2 → value v 0 U ≤ v 0 x)
    (hWbuy : ∀ t ∈ C ∪ D, v 1 t ≤ value v 1 W)
    (hCF : v 2 y ≤ value v 2 C) (hDF : v 3 z ≤ value v 3 D)
    (hCcap : ∀ U : Finset Good, U ⊆ W → U.card ≤ 3 → value v 2 U ≤ value v 2 C)
    (hDcap : ∀ U : Finset Good, U ⊆ W → U.card ≤ 3 → value v 3 U ≤ value v 3 D) :
    HasCompleteEFX v := by
  classical
  have hpA : Favorite v 0 x := hp 0
  have hpB : Favorite v 1 x := hp 1
  have favAll (i : Agent) (t : Good) : v i t ≤ v i (threeAnchors x y z i) := hp i t
  have hxW : x ∉ W := by
    intro hm
    have ha : x ∈ (![({x} : Finset Good),W,C,D] : Agent → Finset Good) 0 := by simp
    have hb : x ∈ (![({x} : Finset Good),W,C,D] : Agent → Finset Good) 1 := by simpa using hm
    exact (by decide : (0 : Agent) ≠ 1) ((hStock x).unique ha hb)
  have Stock0 : ScalarStock (insert x W) ({x} : Finset Good) W := by
    exact ⟨by simp [hxW],by simp⟩
  have litPair (i : Agent) (U : Finset Good) (hU : U.card ≤ 2) :
      ∀ g ∈ U, value v i (U.erase g) ≤ v i (threeAnchors x y z i) :=
    small_bundle_head_le_favorite v hn i (threeAnchors x y z i) (hp i) U hU
  have finish (A B : Finset Good) (hNew : ScalarStock (insert x W) A B)
      (headActive : ∀ i, ∀ U : Finset Good, U = A ∨ U = B →
        ∀ g ∈ U, value v i (U.erase g) ≤
          value v i ((![A,B,C,D] : Agent → Finset Good) i))
      (headStatic : ∀ i, ∀ U : Finset Good, U = C ∨ U = D →
        ∀ g ∈ U, value v i (U.erase g) ≤
          value v i ((![A,B,C,D] : Agent → Finset Good) i)) :
      HasCompleteEFX v := by
    refine ⟨![A,B,C,D],complete_recut_first_two hStock Stock0 hNew,?_⟩
    intro i j t ht
    fin_cases j
    · exact headActive i A (Or.inl rfl) t ht
    · exact headActive i B (Or.inr rfl) t ht
    · exact headStatic i C (Or.inl rfl) t ht
    · exact headStatic i D (Or.inr rfl) t ht
  by_cases ha : ∀ g ∈ W, value v 0 (W.erase g) ≤ v 0 x
  · apply finish {x} W Stock0
    · intro i U hu g hg
      rcases hu with he | he
      · rw [he] at hg ⊢
        have he := Finset.mem_singleton.mp hg
        subst g
        simpa using value_nonnegative v hn i ((![{x},W,C,D] : Agent → Finset Good) i)
      · rw [he] at hg ⊢
        have hc : (W.erase g).card ≤ 3 := by rw [Finset.card_erase_of_mem hg, hW]
        fin_cases i
        · simpa [value] using ha g hg
        · simpa using value_erase_le v hn 1 W g hg
        · exact hCcap (W.erase g) (Finset.erase_subset _ _) hc
        · exact hDcap (W.erase g) (Finset.erase_subset _ _) hc
    · intro i U hu g hg
      have hcU : U.card = 2 := by rcases hu with rfl | rfl <;> assumption
      have hc : (U.erase g).card = 1 := by rw [Finset.card_erase_of_mem hg,hcU]
      obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hc
      have hmb : b ∈ U := Finset.mem_of_mem_erase (show b ∈ U.erase g by simp [hb])
      have hbCD : b ∈ C ∪ D := by
        rcases hu with rfl | rfl
        · exact Finset.mem_union_left _ hmb
        · exact Finset.mem_union_right _ hmb
      rw [hb]
      fin_cases i
      · simpa [value] using hpA b
      · simpa [value] using hWbuy b hbCD
      · simpa [value] using (favAll 2 b).trans hCF
      · simpa [value] using (favAll 3 b).trans hDF
  · push Not at ha
    obtain ⟨t,ht,htPrice⟩ := ha
    let T := W.erase t
    let P : Finset Good := {x,t}
    have htCard : T.card = 3 := by rw [Finset.card_erase_of_mem ht,hW]
    have hPtr : x ≠ t := fun h => hxW (h ▸ ht)
    have hPcard : P.card = 2 := by simp [P,Finset.card_insert_of_notMem,hPtr]
    have hPfloor (i : Agent) : v i x ≤ value v i P := by
      change v i x ≤ value v i ({x,t} : Finset Good)
      rw [value_insert _ _ _ _ (by simpa only [Finset.mem_singleton] using hPtr)]
      simp only [value,Finset.sum_singleton]
      exact le_add_of_nonneg_right (hn i t)
    have hSP : ScalarStock (insert x W) T P := by
      constructor
      · apply Finset.disjoint_left.mpr
        intro g gm gp
        rcases Finset.mem_insert.mp gp with he | he
        · exact hxW (he ▸ Finset.mem_of_mem_erase gm)
        · exact (Finset.mem_erase.mp gm).1 (Finset.mem_singleton.mp he)
      · ext g
        change g ∈ W.erase t ∪ ({x,t} : Finset Good) ↔ g ∈ insert x W
        by_cases h : g = t
        · simp [h,ht]
        · simp [h]
    have capT_A (g : Good) (hg : g ∈ T) :
        value v 0 (T.erase g) ≤ v 0 x := by
      apply pureCap
      · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      · rw [Finset.card_erase_of_mem hg,htCard]
    have capT_C (g : Good) (hg : g ∈ T) :
        value v 2 (T.erase g) ≤ value v 2 C := by
      apply hCcap
      · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      · rw [Finset.card_erase_of_mem hg,htCard]
        decide
    have capT_D (g : Good) (hg : g ∈ T) :
        value v 3 (T.erase g) ≤ value v 3 D := by
      apply hDcap
      · exact (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      · rw [Finset.card_erase_of_mem hg,htCard]
        decide
    have chooser (A B : Finset Good) (hs : ScalarStock (insert x W) A B)
        (hAB : (A = T ∧ B = P) ∨ (A = P ∧ B = T))
        (hBWant : value v 1 A ≤ value v 1 B) : HasCompleteEFX v := by
      have hAFl : v 0 x ≤ value v 0 A := by
        rcases hAB with h | h
        · rw [h.1]; exact htPrice.le
        · rw [h.1]; exact hPfloor 0
      have hBFl : v 1 x ≤ value v 1 B := by
        rcases hAB with h | h
        · rw [h.2]; exact hPfloor 1
        · exact ((hPfloor 1).trans_eq (congrArg (value v 1) h.1).symm).trans hBWant
      have hAll (i : Agent) : v i (threeAnchors x y z i) ≤
          value v i ((![A,B,C,D] : Agent → Finset Good) i) := by
        fin_cases i
        · exact hAFl
        · exact hBFl
        · exact hCF
        · exact hDF
      apply finish A B hs
      · intro i U hU g hg
        fin_cases i
        · rcases hU with he | he
          · rw [he] at hg ⊢
            exact value_erase_le v hn 0 A g hg
          · rw [he] at hg ⊢
            rcases hAB with h | h
            · rw [h.2] at hg ⊢
              exact (litPair 0 P (by omega) g hg).trans hAFl
            · rw [h.2] at hg ⊢
              exact (capT_A g hg).trans hAFl
        · rcases hU with he | he
          · rw [he] at hg ⊢
            exact (value_erase_le v hn 1 A g hg).trans hBWant
          · rw [he] at hg ⊢
            exact value_erase_le v hn 1 B g hg
        · have hsplit : U = T ∨ U = P := by
            rcases hU with h | h <;> rcases hAB with hh | hh <;> simp_all
          rcases hsplit with rfl | rfl
          · exact capT_C g hg
          · exact (litPair 2 P (by omega) g hg).trans hCF
        · have hsplit : U = T ∨ U = P := by
            rcases hU with h | h <;> rcases hAB with hh | hh <;> simp_all
          rcases hsplit with rfl | rfl
          · exact capT_D g hg
          · exact (litPair 3 P (by omega) g hg).trans hDF
      · intro i U hu g hg
        have hsmall : U.card ≤ 2 := by rcases hu with rfl | rfl <;> omega
        exact (litPair i U hsmall g hg).trans (hAll i)
    rcases le_total (value v 1 T) (value v 1 P) with h | h
    · exact chooser T P hSP (Or.inl ⟨rfl,rfl⟩) h
    · exact chooser P T hSP.symm (Or.inr ⟨rfl,rfl⟩) h

end EFXFourThird
