import EFXFourThird.TwoBankSeed

/-! The pinned floor-constrained scalar cut. In particular this proves
the 2/4, 3/3, or 4/2 entrance from three-anchors-detached-two-cap-complete.md:
maximize the poorer whole receipt and then its physical cardinality
so a moved zero-priced good also yields a strict selector improvement. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

structure ScalarStock (S A B : Finset Good) : Prop where
  disjoint : Disjoint A B
  union_eq : A ∪ B = S

theorem ScalarStock.left_subset {S A B : Finset Good} (h : ScalarStock S A B) : A ⊆ S := by
  rw [← h.union_eq]
  exact Finset.subset_union_left

theorem ScalarStock.right_subset {S A B : Finset Good} (h : ScalarStock S A B) : B ⊆ S := by
  rw [← h.union_eq]
  exact Finset.subset_union_right

theorem ScalarStock.symm {S A B : Finset Good} (h : ScalarStock S A B) : ScalarStock S B A :=
  ⟨h.disjoint.symm, (Finset.union_comm B A).trans h.union_eq⟩

theorem ScalarStock.transfer {S A B : Finset Good} (h : ScalarStock S A B)
    {t : Good} (ht : t ∈ B) : ScalarStock S (insert t A) (B.erase t) := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro g hg hg'
    rcases Finset.mem_insert.mp hg with he | ha
    · exact (Finset.mem_erase.mp hg').1 he
    · exact Finset.disjoint_left.mp h.disjoint ha (Finset.mem_of_mem_erase hg')
  · rw [← h.union_eq]
    ext g
    by_cases he : g = t
    · subst g
      simp [ht]
    · simp [he]

/-- Literal scalar EFX: all available deletions in either of the two cuts. -/
def ScalarIsEFX (v : Valuation) (i : Agent) (A B : Finset Good) : Prop :=
  (∀ a ∈ A, value v i (A.erase a) ≤ value v i B) ∧
  (∀ b ∈ B, value v i (B.erase b) ≤ value v i A)

theorem exists_scalar_cut_with_floor_and_width
    {v : Valuation} (hn : Nonnegative v) (i : Agent)
    (S : Finset Good) (k : ℕ) (q : ℝ)
    (cap : ∀ T : Finset Good, T ⊆ S → T.card ≤ k →
      ∀ t ∈ T, value v i (T.erase t) ≤ q)
    (starting : ∃ A B : Finset Good, ScalarStock S A B ∧
      k ≤ A.card ∧ k ≤ B.card ∧ q ≤ value v i A ∧ q ≤ value v i B) :
    ∃ A B : Finset Good, ScalarStock S A B ∧
      k ≤ A.card ∧ k ≤ B.card ∧ q ≤ value v i A ∧ q ≤ value v i B ∧
      ScalarIsEFX v i A B := by
  classical
  let D := Finset Good × Finset Good
  let : Fintype D := Fintype.ofFinite D
  let eligible (P : D) := ScalarStock S P.1 P.2 ∧
    k ≤ P.1.card ∧ k ≤ P.2.card ∧ q ≤ value v i P.1 ∧ value v i P.1 ≤ value v i P.2
  let E := (Finset.univ : Finset D).filter eligible
  have hE : ∀ P : D, P ∈ E ↔ eligible P := by
    intro P
    simp [E]
  have hEn : E.Nonempty := by
    obtain ⟨A,B,hAB,hA,hB,hfloorA,hfloorB⟩ := starting
    rcases le_total (value v i A) (value v i B) with h | h
    · exact ⟨(A,B), (hE _).mpr ⟨hAB,hA,hB,hfloorA,h⟩⟩
    · exact ⟨(B,A), (hE _).mpr ⟨hAB.symm,hB,hA,hfloorB,h⟩⟩
  obtain ⟨P0, hP0, hfirst0⟩ := Finset.exists_max_image E
    (fun P => value v i P.1) hEn
  let E1 := E.filter (fun P => value v i P.1 = value v i P0.1)
  have hE1 : E1.Nonempty := ⟨P0, by simp [E1,hP0]⟩
  obtain ⟨P,hP,hcard⟩ := Finset.exists_max_image E1 (fun Q => Q.1.card) hE1
  have hPm : P ∈ E ∧ value v i P.1 = value v i P0.1 := Finset.mem_filter.mp hP
  let A := P.1
  let B := P.2
  obtain ⟨hab,ha,hb,hfa,hle⟩ := (hE P).mp hPm.1
  have value_max (X Y : Finset Good) (h : eligible (X,Y)) :
      value v i X ≤ value v i A := by
    calc
      value v i X ≤ value v i P0.1 := hfirst0 (X,Y) ((hE _).mpr h)
      _ = value v i A := hPm.2.symm
  have card_max (X Y : Finset Good) (h : eligible (X,Y))
      (he : value v i X = value v i A) : X.card ≤ A.card := by
    have hhit : (X,Y) ∈ E1 :=
      Finset.mem_filter.mpr ⟨(hE _).mpr h, he.trans hPm.2⟩
    exact hcard (X,Y) hhit
  refine ⟨A,B,hab,ha,hb,hfa,hfa.trans hle, ?_,?_⟩
  · intro a hmem
    exact (value_erase_le v hn i A a hmem).trans hle
  · intro b hmem
    by_contra! hdebt
    have b_absent : b ∉ A := Finset.disjoint_left.mp hab.disjoint.symm hmem
    have hdonor : k ≤ (B.erase b).card := by
      rw [Finset.card_erase_of_mem hmem]
      by_contra! hl
      have hsmall : B.card ≤ k := by omega
      exact (not_lt_of_ge ((cap B hab.right_subset hsmall b hmem).trans hfa)) hdebt
    let X := insert b A
    let Y := B.erase b
    have hxy : ScalarStock S X Y := hab.transfer hmem
    have hXcard : X.card = A.card + 1 := Finset.card_insert_of_notMem b_absent
    have hXbig : k ≤ X.card := by
      rw [hXcard]
      exact ha.trans (Nat.le_succ _)
    have hXvalue : value v i X = v i b + value v i A := value_insert v i b A b_absent
    have hAweak : value v i A ≤ value v i X := by linarith [hn i b]
    rcases le_total (value v i X) (value v i Y) with ht | ht
    · have he : eligible (X,Y) := ⟨hxy,hXbig,hdonor,hfa.trans hAweak,ht⟩
      have hv : value v i X = value v i A := le_antisymm (value_max X Y he) hAweak
      have hj := card_max X Y he hv
      omega
    · have he : eligible (Y,X) := ⟨hxy.symm,hdonor,hXbig,hfa.trans hdebt.le,ht⟩
      exact (not_lt_of_ge (value_max Y X he)) hdebt

theorem ScalarIsEFX.symm {v : Valuation} {i : Agent} {A B : Finset Good}
    (h : ScalarIsEFX v i A B) : ScalarIsEFX v i B A := ⟨h.2,h.1⟩

/-- Lower-detached-cap router: six actual goods y+M, a y-floor paid by an
actual four-subset of M, and y at least as expensive as each singleton.
Both sides retain the floor; there are precisely the three stated widths
when oriented to put the detached label first. -/
theorem scalar_six_with_floor_from_paid_four
    {v : Valuation} (hn : Nonnegative v) (i : Agent) (y : Good) (M F : Finset Good)
    (hM : M.card = 5) (hy : y ∉ M) (hf : F ⊆ M) (hF : F.card = 4)
    (hceil : ∀ t ∈ M, v i t ≤ v i y) (hpay : v i y ≤ value v i F) :
    ∃ A B : Finset Good, ScalarStock (insert y M) A B ∧ y ∈ A ∧
      ((A.card = 2 ∧ B.card = 4) ∨ (A.card = 3 ∧ B.card = 3) ∨
        (A.card = 4 ∧ B.card = 2)) ∧
      v i y ≤ value v i A ∧ v i y ≤ value v i B ∧ ScalarIsEFX v i A B := by
  classical
  have hc : ∀ U : Finset Good, U ⊆ insert y M → U.card ≤ 2 →
      ∀ t ∈ U, value v i (U.erase t) ≤ v i y := by
    intro U hUs hU t ht
    have hheadCard : (U.erase t).card ≤ 1 := by
      rw [Finset.card_erase_of_mem ht]
      omega
    calc
      value v i (U.erase t) ≤ ∑ _a ∈ U.erase t, v i y := by
        apply Finset.sum_le_sum
        intro a ha
        rcases Finset.mem_insert.mp (hUs (Finset.mem_of_mem_erase ha)) with he | he
        · simp [he]
        · exact hceil a he
      _ = (U.erase t).card * v i y := by simp
      _ ≤ v i y := by
        have hp : (U.erase t).card = 0 ∨ (U.erase t).card = 1 := by omega
        rcases hp with he | he
        · simpa [he] using hn i y
        · simp [he]
  let L := M \ F
  let A0 := insert y L
  have hyL : y ∉ L := fun h => hy (Finset.mem_sdiff.mp h).1
  have hL : L.card = 1 := by rw [Finset.card_sdiff_of_subset hf, hM, hF]
  have hA0 : A0.card = 2 := by rw [Finset.card_insert_of_notMem hyL, hL]
  have hA0F : ScalarStock (insert y M) A0 F := by
    constructor
    · apply Finset.disjoint_left.mpr
      intro t ht ht'
      rcases Finset.mem_insert.mp ht with he | he
      · exact hy (he ▸ hf ht')
      · exact (Finset.mem_sdiff.mp he).2 ht'
    · ext t
      have hFt : t ∈ F → t ∈ M := fun he => hf he
      change t ∈ insert y (M \ F) ∪ F ↔ t ∈ insert y M
      by_cases ht : t ∈ F
      · simp [ht,hFt ht]
      · simp [ht]
  have hpay0 : v i y ≤ value v i A0 := by
    rw [value_insert v i y L hyL]
    exact le_add_of_nonneg_right (value_nonnegative v hn i L)
  obtain ⟨A,B,hs,hA,hB,hpayA,hpayB,hscalar⟩ :=
    exists_scalar_cut_with_floor_and_width hn i (insert y M) 2 (v i y) hc
      ⟨A0,F,hA0F,by simp [hA0],by simp [hF],hpay0,hpay⟩
  have hsum : A.card + B.card = 6 := by
    rw [← Finset.card_union_of_disjoint hs.disjoint, hs.union_eq,
      Finset.card_insert_of_notMem hy, hM]
  have horient (X Y : Finset Good) (hX : 2 ≤ X.card) (hY : 2 ≤ Y.card)
      (hXY : X.card + Y.card = 6) : (X.card = 2 ∧ Y.card = 4) ∨
        (X.card = 3 ∧ Y.card = 3) ∨ (X.card = 4 ∧ Y.card = 2) := by omega
  have hymem : y ∈ A ∨ y ∈ B := Finset.mem_union.mp (by
    rw [hs.union_eq]
    exact Finset.mem_insert_self y M)
  rcases hymem with hyA | hyB
  · exact ⟨A,B,hs,hyA,horient A B hA hB hsum,hpayA,hpayB,hscalar⟩
  · exact ⟨B,A,hs.symm,hyB,horient B A hB hA (by omega),hpayB,hpayA,hscalar.symm⟩

end EFXFourThird
