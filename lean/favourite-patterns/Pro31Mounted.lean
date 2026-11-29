import Pro31Basic

/-!
# Mounted shared-favorite custody returns

Literal deletion proofs for the mounted-x part of the pinned
three-plus-one-common-favorite-custody-reduction.md.
The only completion portal is the checkpoint's four-paid-pairs theorem.

STATUS: UNCHECKED. Lean 4.36.0 and Mathlib
fc4f59e577feb1a4956671bc04ac18aaaf8cd842 are the required replay versions.
-/

namespace Pro31ThreeAgainstOne

open EFXThirdMethod.Foundation EFXFourThird

private theorem mounted_other_atom {S : Finset Good} {x : Good}
    (hx : x ∈ S) (hs : 2 ≤ S.card) :
    ∃ t, t ∈ S ∧ t ≠ x := by
  have hc : 0 < (S.erase x).card := by
    rw [Finset.card_erase_of_mem hx]
    omega
  obtain ⟨t, ht⟩ := Finset.card_pos.mp hc
  exact ⟨t, Finset.mem_of_mem_erase ht, (Finset.mem_erase.mp ht).1⟩

/-- Deleting a physical companion exposes x to each majority observer. -/
theorem mounted_majority_floors
    {v : Valuation} {x y : Good} {X : Agent → Finset Good}
    (hn : Nonnegative v)
    (he : LiteralEFX (inflate v x y) X)
    (hx : x ∈ X 3) (hs : 2 ≤ (X 3).card) :
    ∀ i, i ≠ 3 → v i x ≤ value v i (X i) := by
  obtain ⟨t, ht, htx⟩ := mounted_other_atom hx hs
  intro i hi
  have hm : x ∈ (X 3).erase t :=
    Finset.mem_erase.mpr ⟨htx.symm, hx⟩
  have h := he i 3 t ht
  rw [inflate_value_majority v x y i hi,
    inflate_value_majority v x y i hi] at h
  exact (value_atom_le31 hn i hm).trans h

/-- Strict peaks force every majority packet to have at least two goods.
Together with nine goods this gives exactly one triple and three pairs. -/
theorem mounted_widths
    {v : Valuation} {x y : Good} {X : Agent → Finset Good}
    (hpos : ∀ i g, 0 < v i g) (hp : StrictPeaks31 v x y)
    (hc : Complete X) (he : LiteralEFX (inflate v x y) X)
    (hx : x ∈ X 3) (hs : 2 ≤ (X 3).card) :
    (∀ i, 2 ≤ (X i).card) ∧ (∀ i, (X i).card ≤ 3) ∧
      (∀ i j, i ≠ j → (X i).card = 3 → (X j).card = 2) := by
  have hn : Nonnegative v := fun i g => (hpos i g).le
  have hf := mounted_majority_floors hn he hx hs
  have hlo : ∀ i, 2 ≤ (X i).card := by
    intro i
    by_cases hi : i = 3
    · simpa only [hi] using hs
    have hxi : x ∉ X i := fun hh => hi (complete_unique31 hc hh hx)
    have hpeak : ((![x,x,x,y] : Agent → Good) i) = x := by
      fin_cases i <;> simp_all
    by_contra hh
    have hsmall : (X i).card = 0 ∨ (X i).card = 1 := by omega
    rcases hsmall with hz | ho
    · have hempty := Finset.card_eq_zero.mp hz
      have hfloor := hf i hi
      rw [hempty, value_empty] at hfloor
      exact (not_lt_of_ge hfloor) (hpos i x)
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp ho
      have hax : a ≠ x := by
        intro h
        exact hxi (by simp [ha, h])
      have hstrict := hp i a (by simpa only [hpeak] using hax)
      rw [hpeak] at hstrict
      have hfloor := hf i hi
      rw [ha] at hfloor
      simp only [value, Finset.sum_singleton] at hfloor
      exact (not_lt_of_ge hfloor) hstrict
  have hsum := complete_card31 hc
  have h0 := hlo 0
  have h1 := hlo 1
  have h2 := hlo 2
  have h3 := hlo 3
  refine ⟨hlo, ?_, ?_⟩
  · intro i
    fin_cases i
    · change (X 0).card ≤ 3
      omega
    · change (X 1).card ≤ 3
      omega
    · change (X 2).card ≤ 3
      omega
    · change (X 3).card ≤ 3
      omega
  · intro i j hij hi
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change (X 0).card = 3 at hi
      change (X 1).card = 2
      omega
    · change (X 0).card = 3 at hi
      change (X 2).card = 2
      omega
    · change (X 0).card = 3 at hi
      change (X 3).card = 2
      omega
    · change (X 1).card = 3 at hi
      change (X 0).card = 2
      omega
    · exact (hij rfl).elim
    · change (X 1).card = 3 at hi
      change (X 2).card = 2
      omega
    · change (X 1).card = 3 at hi
      change (X 3).card = 2
      omega
    · change (X 2).card = 3 at hi
      change (X 0).card = 2
      omega
    · change (X 2).card = 3 at hi
      change (X 1).card = 2
      omega
    · exact (hij rfl).elim
    · change (X 2).card = 3 at hi
      change (X 3).card = 2
      omega
    · change (X 3).card = 3 at hi
      change (X 0).card = 2
      omega
    · change (X 3).card = 3 at hi
      change (X 1).card = 2
      omega
    · change (X 3).card = 3 at hi
      change (X 2).card = 2
      omega
    · exact (hij rfl).elim

/-- The swap acts on physical labels, not on values or observers. -/
def mountedSwapAllocation (X : Agent → Finset Good) (x y : Good) :
    Agent → Finset Good :=
  fun i => (X i).map (Equiv.swap x y).toEmbedding

theorem mounted_swap_complete {X : Agent → Finset Good}
    (hc : Complete X) (x y : Good) :
    Complete (mountedSwapAllocation X x y) := by
  intro g
  obtain ⟨i, hi, hu⟩ := hc ((Equiv.swap x y).symm g)
  refine ⟨i, ?_, ?_⟩
  · exact Finset.mem_map.mpr
      ⟨(Equiv.swap x y).symm g, hi, by simp⟩
  · intro j hj
    obtain ⟨a, ha, hag⟩ := Finset.mem_map.mp hj
    change (Equiv.swap x y) a = g at hag
    have haa := congrArg (Equiv.swap x y).symm hag
    simp only [Equiv.symm_apply_apply] at haa
    exact hu j (haa ▸ ha)

/-- If y belongs to a different row, swapping x,y never decreases an
observer's own modified receipt when measured at the original prices. -/
theorem mounted_swap_receipts
    {v : Valuation} {x y : Good} {X : Agent → Finset Good} {a : Agent}
    (hp : Peaks31 v x y) (hc : Complete X)
    (hx : x ∈ X 3) (hy : y ∈ X a) (ha : a ≠ 3) :
    ∀ i, value (inflate v x y) i (X i) ≤
      value v i (mountedSwapAllocation X x y i) := by
  intro i
  change value (inflate v x y) i (X i) ≤
    value v i ((X i).map (Equiv.swap x y).toEmbedding)
  rw [value_map]
  apply Finset.sum_le_sum
  intro g hg
  by_cases hi : i = 3
  · subst i
    have hgy : g ≠ y := by
      intro h
      exact ha (complete_unique31 hc hy (h ▸ hg))
    by_cases hgx : g = x
    · subst g
      simp [inflate]
    · simp [inflate, hgx, Equiv.swap_apply_of_ne_of_ne hgx hgy]
  · have hgx : g ≠ x := by
      intro h
      exact hi (complete_unique31 hc (h ▸ hg) hx)
    rw [inflate_majority v x y i hi]
    by_cases hgy : g = y
    · subst g
      simpa using peaks31_majority hp i hi y
    · simp [Equiv.swap_apply_of_ne_of_ne hgx hgy]

theorem mounted_swap_native
    {v : Valuation} {x y : Good} {X : Agent → Finset Good} {a : Agent}
    (hn : Nonnegative v) (hp : Peaks31 v x y) (hc : Complete X)
    (hx : x ∈ X 3) (hy : y ∈ X a) (ha : a ≠ 3)
    (hfloor : ∀ i, i ≠ 3 → v i x ≤ value v i (X i)) :
    ∀ i, v i ((![x,x,x,y] : Agent → Good) i) ≤
      value v i (mountedSwapAllocation X x y i) := by
  have hr := mounted_swap_receipts hp hc hx hy ha
  intro i
  by_cases hi : i = 3
  · subst i
    have h := value_atom_le31 (v := inflate v x y) (inflate_nonnegative hn) 3 hx
    simpa using h.trans (hr 3)
  · have hpeak : ((![x,x,x,y] : Agent → Good) i) = x := by
      fin_cases i <;> simp_all
    rw [hpeak]
    have hown := hr i
    rw [inflate_value_majority v x y i hi] at hown
    exact (hfloor i hi).trans hown

/-- A majority pair carrying y can exchange anchors directly. All heads
of that pair are atoms; every other changed head only becomes cheaper. -/
theorem mounted_swap_pair_return
    {v : Valuation} {x y : Good} {X : Agent → Finset Good} {a : Agent}
    (hn : Nonnegative v) (hp : Peaks31 v x y)
    (hc : Complete X) (he : LiteralEFX (inflate v x y) X)
    (hx : x ∈ X 3) (hy : y ∈ X a) (ha : a ≠ 3)
    (hpair : (X a).card ≤ 2)
    (hfloor : ∀ i, i ≠ 3 → v i x ≤ value v i (X i)) :
    HasCompleteEFX v := by
  let Y := mountedSwapAllocation X x y
  have hnative := mounted_swap_native hn hp hc hx hy ha hfloor
  have hown := mounted_swap_receipts hp hc hx hy ha
  refine ⟨Y, mounted_swap_complete hc x y, ?_⟩
  intro i j b hb
  by_cases hij : i = j
  · subst j
    exact value_erase_le v hn i (Y i) b hb
  by_cases hja : j = a
  · subst j
    exact (small_bundle_head_le_favorite v hn i
      ((![x,x,x,y] : Agent → Good) i) (hp i) (Y a)
      (by simpa [Y, mountedSwapAllocation] using hpair) b hb).trans (hnative i)
  change b ∈ (X j).map (Equiv.swap x y).toEmbedding at hb
  obtain ⟨g, hg, rfl⟩ := Finset.mem_map.mp hb
  change value v i (((X j).map (Equiv.swap x y).toEmbedding).erase
      ((Equiv.swap x y).toEmbedding g)) ≤
    value v i ((X i).map (Equiv.swap x y).toEmbedding)
  rw [erase_map, value_map]
  have hhead :
      value (fun k t => v k ((Equiv.swap x y) t)) i ((X j).erase g) ≤
        value (inflate v x y) i ((X j).erase g) := by
    apply Finset.sum_le_sum
    intro t ht
    have htj := Finset.mem_of_mem_erase ht
    have hty : t ≠ y := by
      intro h
      exact hja (complete_unique31 hc (h ▸ htj) hy)
    by_cases hi : i = 3
    · subst i
      have htX : t ≠ x := by
        intro h
        exact hij (complete_unique31 hc hx (h ▸ htj))
      simp [inflate, htX, Equiv.swap_apply_of_ne_of_ne htX hty]
    · rw [inflate_majority v x y i hi]
      by_cases htx : t = x
      · subst t
        simpa using peaks31_majority hp i hi y
      · simp [Equiv.swap_apply_of_ne_of_ne htx hty]
  exact hhead.trans ((he i j g hg).trans (hown i))

/-- Extracting one native pair from the sole triple gives the in-route
four-pair portal. The other three complete packets are already pairs. -/
private theorem mounted_complete_of_single_wide_native
    {v : Valuation} {p : Agent → Good} {X : Agent → Finset Good} {a : Agent}
    (hn : Nonnegative v) (hp : ∀ i, Favorite v i (p i))
    (hc : Complete X) (hlo : 2 ≤ (X a).card)
    (hother : ∀ i, i ≠ a → (X i).card = 2)
    (hfloor : ∀ i, v i (p i) ≤ value v i (X i))
    (hpa : p a ∈ X a) : HasCompleteEFX v := by
  classical
  obtain ⟨t, ht, htp⟩ := mounted_other_atom hpa hlo
  let P : Agent → Finset Good := fun i => if i = a then {p a,t} else X i
  have hsub : ∀ i, P i ⊆ X i := by
    intro i g hg
    by_cases hi : i = a
    · subst i
      simp only [P, if_true, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl
      · exact hpa
      · exact ht
    · simpa [P, hi] using hg
  have hsize : ∀ i, (P i).card = 2 := by
    intro i
    by_cases hi : i = a
    · subst i
      simp [P, htp.symm]
    · simpa [P, hi] using hother i hi
  have hdis : ∀ i j, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    apply Finset.disjoint_left.mpr
    intro g hgi hgj
    exact Finset.disjoint_left.mp (complete_disjoint31 hc i j hij)
      (hsub i hgi) (hsub j hgj)
  have hnP : ∀ i, v i (p i) ≤ value v i (P i) := by
    intro i
    by_cases hi : i = a
    · subst i
      exact value_atom_le31 hn a (by simp [P])
    · simpa [P, hi] using hfloor i
  obtain ⟨g, hseed⟩ := PairSeed.of_disjoint_pairs hsize hdis hnP
  exact complete_four_paid_pairs hn hp hseed

theorem mounted_y_triple_return
    {v : Valuation} {x y : Good} {X : Agent → Finset Good} {a : Agent}
    (hn : Nonnegative v) (hp : Peaks31 v x y)
    (hc : Complete X) (hx : x ∈ X 3) (hy : y ∈ X a) (ha : a ≠ 3)
    (hsize : (X a).card = 3)
    (hother : ∀ i, i ≠ a → (X i).card = 2)
    (hfloor : ∀ i, i ≠ 3 → v i x ≤ value v i (X i)) :
    HasCompleteEFX v := by
  let Y := mountedSwapAllocation X x y
  apply mounted_complete_of_single_wide_native hn hp
    (mounted_swap_complete hc x y) (a := a)
  · simp [mountedSwapAllocation, hsize]
  · intro i hi
    simpa [mountedSwapAllocation] using hother i hi
  · exact mounted_swap_native hn hp hc hx hy ha hfloor
  · have hpeak : ((![x,x,x,y] : Agent → Good) a) = x := by
      fin_cases a <;> simp_all
    rw [hpeak]
    exact Finset.mem_map.mpr ⟨y, hy, by simp⟩

private theorem mounted_native_if_y_owned
    {v : Valuation} {x y : Good} {X : Agent → Finset Good}
    (hn : Nonnegative v) (hy : y ∈ X 3)
    (hfloor : ∀ i, i ≠ 3 → v i x ≤ value v i (X i)) :
    ∀ i, v i ((![x,x,x,y] : Agent → Good) i) ≤ value v i (X i) := by
  intro i
  by_cases hi : i = 3
  · subst i
    simpa using value_atom_le31 hn 3 hy
  · have hpeak : ((![x,x,x,y] : Agent → Good) i) = x := by
      fin_cases i <;> simp_all
    rw [hpeak]
    exact hfloor i hi

/-- Spending the actual pair head creates four genuine native pairs.
The omitted triple atom is assigned beside x; y is the sole free good. -/
private theorem mounted_both_spend
    {v : Valuation} {x y : Good} {X : Agent → Finset Good}
    {j : Agent} {t : Good}
    (hn : Nonnegative v) (hp : Peaks31 v x y)
    (hc : Complete X) (hx : x ∈ X 3) (hy : y ∈ X 3)
    (hj : j ≠ 3) (ht : t ∈ X j) (htriple : (X j).card = 3)
    (hother : ∀ k, k ≠ j → (X k).card = 2)
    (hfloor : ∀ i, i ≠ 3 → v i x ≤ value v i (X i))
    (hpaid : v 3 y ≤ value v 3 ((X j).erase t)) :
    HasCompleteEFX v := by
  classical
  let F := (X j).erase t
  let P : Agent → Finset Good :=
    fun k => if k = 3 then F else if k = j then {x,t} else X k
  have htx : t ≠ x := by
    intro h
    exact hj (complete_unique31 hc (h ▸ ht) hx)
  have hsize : ∀ k, (P k).card = 2 := by
    intro k
    by_cases hk3 : k = 3
    · subst k
      simp [P, F, Finset.card_erase_of_mem ht, htriple]
    · by_cases hkj : k = j
      · subst k
        simp [P, hj, htx.symm]
      · simpa [P, hk3, hkj] using hother k hkj
  have hdis : ∀ a b, a ≠ b → Disjoint (P a) (P b) := by
    intro a b hab
    apply Finset.disjoint_left.mpr
    intro g hga hgb
    have huniq : ∀ c d : Agent, g ∈ X c → g ∈ X d → c = d :=
      fun c d hc' hd' => complete_unique31 hc hc' hd'
    have hxf : x ∉ F := by
      intro h
      exact hj (complete_unique31 hc (Finset.mem_of_mem_erase h) hx)
    have htf : t ∉ F := fun htF => (Finset.mem_erase.mp htF).1 rfl
    by_cases ha3 : a = 3
    · subst a
      have hgF : g ∈ F := by simpa [P] using hga
      by_cases hb3 : b = 3
      · exact hab hb3.symm
      by_cases hbj : b = j
      · subst b
        have hgb' : g = x ∨ g = t := by simpa [P, hj] using hgb
        rcases hgb' with rfl | rfl
        · exact hxf hgF
        · exact htf hgF
      · have hgbX : g ∈ X b := by simpa [P, hb3, hbj] using hgb
        exact hbj (huniq b j hgbX (Finset.mem_of_mem_erase hgF))
    · by_cases haj : a = j
      · subst a
        have hga' : g = x ∨ g = t := by simpa [P, hj] using hga
        by_cases hb3 : b = 3
        · subst b
          have hgF : g ∈ F := by simpa [P] using hgb
          rcases hga' with rfl | rfl
          · exact hxf hgF
          · exact htf hgF
        by_cases hbj : b = j
        · exact hab hbj.symm
        have hgbX : g ∈ X b := by simpa [P, hb3, hbj] using hgb
        rcases hga' with rfl | rfl
        · exact hb3 (complete_unique31 hc hgbX hx)
        · exact hbj (complete_unique31 hc hgbX ht)
      · have hgaX : g ∈ X a := by simpa [P, ha3, haj] using hga
        by_cases hb3 : b = 3
        · subst b
          have hgF : g ∈ F := by simpa [P] using hgb
          exact haj (huniq a j hgaX (Finset.mem_of_mem_erase hgF))
        by_cases hbj : b = j
        · subst b
          have hgb' : g = x ∨ g = t := by simpa [P, hj] using hgb
          rcases hgb' with rfl | rfl
          · exact ha3 (complete_unique31 hc hgaX hx)
          · exact haj (complete_unique31 hc hgaX ht)
        · have hgbX : g ∈ X b := by simpa [P, hb3, hbj] using hgb
          exact hab (huniq a b hgaX hgbX)
  have hnative : ∀ k, v k ((![x,x,x,y] : Agent → Good) k) ≤
      value v k (P k) := by
    intro k
    by_cases hk3 : k = 3
    · subst k
      simpa [P, F] using hpaid
    have hpeak : ((![x,x,x,y] : Agent → Good) k) = x := by
      fin_cases k <;> simp_all
    rw [hpeak]
    by_cases hkj : k = j
    · subst k
      exact value_atom_le31 hn j (by simp [P, hj])
    · simpa [P, hk3, hkj] using hfloor k hk3
  obtain ⟨g, hseed⟩ := PairSeed.of_disjoint_pairs hsize hdis hnative
  exact complete_four_paid_pairs hn hp hseed

/-- If the minority owns both anchors, it either already pays the original
heads, or spends the exact unpaid triple head and enters four paid pairs. -/
theorem mounted_both_return
    {v : Valuation} {x y : Good} {X : Agent → Finset Good}
    (hn : Nonnegative v) (hp : Peaks31 v x y)
    (hc : Complete X) (he : LiteralEFX (inflate v x y) X)
    (hx : x ∈ X 3) (hy : y ∈ X 3)
    (hlo : ∀ i, 2 ≤ (X i).card) (hhi : ∀ i, (X i).card ≤ 3)
    (hwidth : ∀ i j, i ≠ j → (X i).card = 3 → (X j).card = 2)
    (hfloor : ∀ i, i ≠ 3 → v i x ≤ value v i (X i)) :
    HasCompleteEFX v := by
  classical
  have hnative := mounted_native_if_y_owned hn hy hfloor
  by_cases hD : (X 3).card = 3
  · apply mounted_complete_of_single_wide_native hn hp hc (a := 3) (hlo 3)
    · intro k hk
      exact hwidth 3 k hk.symm hD
    · exact hnative
    · simpa using hy
  by_cases hreturn : LiteralEFX v X
  · exact ⟨X, hc, hreturn⟩
  unfold LiteralEFX at hreturn
  push_neg at hreturn
  obtain ⟨i, j, t, ht, hveto⟩ := hreturn
  have hi : i = 3 := by
    by_contra hi
    have h := he i j t ht
    rw [inflate_value_majority v x y i hi,
      inflate_value_majority v x y i hi] at h
    exact (not_lt_of_ge h) hveto
  subst i
  have hj : j ≠ 3 := by
    intro h
    subst j
    exact (not_lt_of_ge (value_erase_le v hn 3 (X 3) t ht)) hveto
  have htriple : (X j).card = 3 := by
    by_contra h
    have hsmall : (X j).card ≤ 2 := by have hh := hhi j; omega
    have hhead := small_bundle_head_le_favorite v hn 3 y
      (peaks31_minority hp) (X j) hsmall t ht
    have hown := value_atom_le31 hn 3 hy
    exact (not_lt_of_ge (hhead.trans hown)) hveto
  apply mounted_both_spend hn hp hc hx hy hj ht htriple
  · intro k hk
    exact hwidth j k hk.symm htriple
  · exact hfloor
  · exact (value_atom_le31 hn 3 hy).trans hveto.le

/-- Full mounted-x return for the pinned positive strict 3+1 instance. -/
theorem mounted_return
    {v : Valuation} {x y : Good} {X : Agent → Finset Good}
    (hpos : ∀ i g, 0 < v i g) (hp : StrictPeaks31 v x y)
    (hc : Complete X) (he : LiteralEFX (inflate v x y) X)
    (hx : x ∈ X 3) (hs : 2 ≤ (X 3).card) :
    HasCompleteEFX v := by
  have hn : Nonnegative v := fun i g => (hpos i g).le
  have hweak := strictPeaks31_weak hp
  obtain ⟨hlo, hhi, hwidth⟩ := mounted_widths hpos hp hc he hx hs
  have hfloor := mounted_majority_floors hn he hx hs
  obtain ⟨a, hy, _⟩ := hc y
  by_cases ha : a = 3
  · subst a
    exact mounted_both_return hn hweak hc he hx hy hlo hhi hwidth hfloor
  by_cases hpair : (X a).card ≤ 2
  · exact mounted_swap_pair_return hn hweak hc he hx hy ha hpair hfloor
  have htriple : (X a).card = 3 := by have hh := hhi a; omega
  apply mounted_y_triple_return hn hweak hc hx hy ha htriple
  · intro k hk
    exact hwidth a k hk.symm htriple
  · exact hfloor

end Pro31ThreeAgainstOne
