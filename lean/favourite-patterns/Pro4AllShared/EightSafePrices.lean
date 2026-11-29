import Pro4AllShared.EightSafeGeometry

/-! Source-price and own-cone consequences for the two normalized safe
crossings. All conclusions are derived from actual monotone recuts at the
four-objective maximum, without assuming a completion callback. -/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

structure SafeForwardPrices (v : Valuation) extends SafeSourcePrices v : Prop where
  a_to_c : value v 0 {1,2,3} < v 0 0
  b_to_d : value v 1 {4,5} < value v 1 {6,7}
  c_pair_debt : v 2 0 < v 2 4 + v 2 8
  d_triple_debt : value v 3 {6,7} < value v 3 {2,3,8}

structure SafeReversePrices (v : Valuation) extends SafeSourcePrices v : Prop where
  b_to_c : value v 1 {4,5} < v 1 0
  a_to_d : value v 0 {1,2,3} < value v 0 {6,7}
  c_triple_debt : v 2 0 < value v 2 {2,3,8}
  d_pair_debt : value v 3 {6,7} < v 3 4 + v 3 8

theorem safe_recut_replacement_eight
    {v : Valuation} {f : Agent → ℝ}
    {Y : Agent → Finset Good} {r t : Agent} {m : Good}
    (hn : Nonnegative v) (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8) (hmix : SafeMixed v)
    (hmT : m ∈ ({1,2,3} : Finset Good))
    (hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j))
    (hbare : Y r = {0}) (htr : t ≠ r)
    (hsizes : ∀ i, i ≠ r → (Y i).card = if i = t then 3 else 2)
    (hpacket : Y t = insert 8 (({1,2,3} : Finset Good).erase m))
    (hmono : ∀ i, value v i (safeOld i) ≤ value v i (Y i)) :
    ∃ x, LocalEight v 0 f Y r t x := by
  apply safe_eight_of_receipt_heads hn hf hdis hbare htr hsizes
    (fun i => (hm.state.floor i).trans (hmono i))
  intro i _
  rw [hpacket]
  exact headBound_mono_budget (safe_replacement_triple_heads hm hmix hmT i) (hmono i)

theorem safe_forward_funded
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8) (pr : SafeForwardPrices v) :
    v 1 0 ≤ value v 1 {4,5} ∧ v 3 0 ≤ value v 3 {6,7} := by
  have hCP := pr.c_pair_debt
  have hBD := pr.b_to_d
  norm_num [value] at hBD
  constructor
  · by_contra! hbad
    norm_num [value] at hbad
    let Y : Agent → Finset Good := ![{1,2,3},{0},{4,8},{6,7}]
    have hmono : ∀ i, value v i (safeOld i) ≤ value v i (Y i) := by
      intro i
      fin_cases i <;> norm_num [Y, safeOld, value] <;> linarith
    obtain ⟨x, hY⟩ := eight_recut_keeps_triple hn hf hm.state
      (Y := Y) (s := 1) (u := 0)
      (by decide) (by decide) (by decide) (by decide) (by rfl) hmono
    apply hm.no_strict_receipt_improvement hY hmono
    · intro i heq
      fin_cases i <;> norm_num [Y, safeOld, value] at heq ⊢ <;> linarith
    · exact ⟨1, by norm_num [Y, safeOld, value]; linarith⟩
  · by_contra! hbad
    norm_num [value] at hbad
    let Y : Agent → Finset Good := ![{1,2,3},{6,7},{4,8},{0}]
    have hmono : ∀ i, value v i (safeOld i) ≤ value v i (Y i) := by
      intro i
      fin_cases i <;> norm_num [Y, safeOld, value] <;> linarith
    obtain ⟨x, hY⟩ := eight_recut_keeps_triple hn hf hm.state
      (Y := Y) (s := 3) (u := 0)
      (by decide) (by decide) (by decide) (by decide) (by rfl) hmono
    apply hm.no_strict_receipt_improvement hY hmono
    · intro i heq
      fin_cases i <;> norm_num [Y, safeOld, value] at heq ⊢ <;> linarith
    · exact ⟨1, by norm_num [Y, safeOld, value]; linarith⟩

/-- A true safe replacement at the directly reached bare row would be an
actual strict eight-state improvement. This includes every omitted label. -/
theorem safe_forward_replacement_cap
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8) (pr : SafeForwardPrices v)
    (m : Good) (hmT : m ∈ ({1,2,3} : Finset Good)) :
    value v 2 (insert 8 (({1,2,3} : Finset Good).erase m)) ≤ v 2 0 := by
  by_contra! hbad
  let U := insert 8 (({1,2,3} : Finset Good).erase m)
  let Y : Agent → Finset Good := ![{0},{4,5},U,{6,7}]
  have hAC := pr.a_to_c
  have hmono : ∀ i, value v i (safeOld i) ≤ value v i (Y i) := by
    intro i
    fin_cases i
    · simpa [Y, safeOld, value] using hAC.le
    · simp [Y, safeOld]
    · simpa [Y, safeOld, value, U] using hbad.le
    · simp [Y, safeOld]
  have hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) := by
    fin_cases m <;> norm_num at hmT <;> decide
  have hsizes : ∀ i, i ≠ (0 : Agent) → (Y i).card = if i = 2 then 3 else 2 := by
    fin_cases m <;> norm_num at hmT <;> decide
  obtain ⟨x, hY⟩ := safe_recut_replacement_eight hn hf hm pr.mixed hmT
    hdis (r := 0) (t := 2) (by rfl) (by decide) hsizes (by rfl) hmono
  apply hm.no_strict_receipt_improvement hY hmono
  · intro i heq
    fin_cases i
    · have hne := ne_of_lt hAC
      exact False.elim (hne (by simpa [Y, safeOld, value] using heq))
    · simp [Y, safeOld]
    · fin_cases m <;> norm_num at hmT <;> decide
    · simp [Y, safeOld]
  · exact ⟨0, by simpa [Y, safeOld, value] using hAC⟩

theorem safe_reverse_funded
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8) (pr : SafeReversePrices v) :
    v 0 0 ≤ value v 0 {1,2,3} ∧ v 3 0 ≤ value v 3 {6,7} := by
  have hCT := pr.c_triple_debt
  have hAD := pr.a_to_d
  norm_num [value] at hCT hAD
  constructor
  · by_contra! hbad
    norm_num [value] at hbad
    let Y : Agent → Finset Good := ![{0},{4,5},{2,3,8},{6,7}]
    have hmono : ∀ i, value v i (safeOld i) ≤ value v i (Y i) := by
      intro i
      fin_cases i <;> norm_num [Y, safeOld, value] <;> linarith
    obtain ⟨x, hY⟩ := safe_recut_replacement_eight hn hf hm pr.mixed
      (m := 1) (by decide) (Y := Y) (r := 0) (t := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) hmono
    apply hm.no_strict_receipt_improvement hY hmono
    · intro i heq
      fin_cases i <;> norm_num [Y, safeOld, value] at heq ⊢ <;> linarith
    · exact ⟨0, by norm_num [Y, safeOld, value]; linarith⟩
  · by_contra! hbad
    norm_num [value] at hbad
    let Y : Agent → Finset Good := ![{6,7},{4,5},{2,3,8},{0}]
    have hmono : ∀ i, value v i (safeOld i) ≤ value v i (Y i) := by
      intro i
      fin_cases i <;> norm_num [Y, safeOld, value] <;> linarith
    obtain ⟨x, hY⟩ := safe_recut_replacement_eight hn hf hm pr.mixed
      (m := 1) (by decide) (Y := Y) (r := 3) (t := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) hmono
    apply hm.no_strict_receipt_improvement hY hmono
    · intro i heq
      fin_cases i <;> norm_num [Y, safeOld, value] at heq ⊢ <;> linarith
    · exact ⟨0, by norm_num [Y, safeOld, value]; linarith⟩

theorem safe_reverse_pair_cone
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8) (pr : SafeReversePrices v)
    (p : Good) (hp : p ∈ ({4,5} : Finset Good)) :
    v 2 p + v 2 8 ≤ v 2 0 := by
  by_contra! hbad
  let Y : Agent → Finset Good := ![{1,2,3},{0},{p,8},{6,7}]
  have hBC := pr.b_to_c
  have hp8 : p ≠ (8 : Good) := by fin_cases p <;> norm_num at hp <;> norm_num
  have hmono : ∀ i, value v i (safeOld i) ≤ value v i (Y i) := by
    intro i
    fin_cases i
    · simp [Y, safeOld]
    · simpa [Y, safeOld, value] using hBC.le
    · simpa [Y, safeOld, value, hp8] using hbad.le
    · simp [Y, safeOld]
  have hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) := by
    fin_cases p <;> norm_num at hp <;> decide
  have hsizes : ∀ i, i ≠ (1 : Agent) → (Y i).card = if i = 0 then 3 else 2 := by
    fin_cases p <;> norm_num at hp <;> decide
  obtain ⟨x, hY⟩ := eight_recut_keeps_triple hn hf hm.state hdis
    (s := 1) (u := 0) (by rfl) (by decide) hsizes (by rfl) hmono
  apply hm.no_strict_receipt_improvement hY hmono
  · intro i heq
    fin_cases i
    · simp [Y, safeOld]
    · have hne := ne_of_lt hBC
      exact False.elim (hne (by simpa [Y, safeOld, value] using heq))
    · simp [Y, safeOld, hp8]
    · simp [Y, safeOld]
  · exact ⟨1, by simpa [Y, safeOld, value] using hBC⟩

end Pro4AllShared

