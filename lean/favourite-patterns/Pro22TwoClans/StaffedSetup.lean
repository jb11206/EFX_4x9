import Pro22TwoClans.PacketMarkets

/-!
The physical staffed-bank entrance common to all native-margin recuts.
All exclusions are obtained from the checked four-paid-pair endpoint.
                                                
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

def bankExterior (x y : Good) (E F : Finset Good) : Finset Good :=
  pureGoods x y \ (E ∪ F)

theorem staffed_exterior_card {x y : Good} (hxy : x ≠ y)
    {E F : Finset Good} (hE : E ⊆ pureGoods x y) (hF : F ⊆ pureGoods x y)
    (hcE : E.card = 2) (hcF : F.card = 2) (hd : Disjoint E F) :
    (bankExterior x y E F).card = 3 := by
  rw [bankExterior, Finset.card_sdiff_of_subset (Finset.union_subset hE hF),
    pureGoods_card hxy, Finset.card_union_of_disjoint hd, hcE, hcF]

theorem staffed_bank_partition {x y : Good} (hxy : x ≠ y)
    {E F : Finset Good} (hE : E ⊆ pureGoods x y) (hF : F ⊆ pureGoods x y)
    (hcE : E.card = 2) (hcF : F.card = 2) (hd : Disjoint E F) :
    Complete (![E,F,insert x (bankExterior x y E F),{y}] : Agent → Finset Good) := by
  classical
  let O := bankExterior x y E F
  have hO (g : Good) (hg : g ∈ O) : g ∈ pureGoods x y ∧ g ∉ E ∪ F :=
    Finset.mem_sdiff.mp hg
  have hxE : x ∉ E := fun h => (mem_pureGoods.mp (hE h)).1 rfl
  have hyE : y ∉ E := fun h => (mem_pureGoods.mp (hE h)).2 rfl
  have hxF : x ∉ F := fun h => (mem_pureGoods.mp (hF h)).1 rfl
  have hyF : y ∉ F := fun h => (mem_pureGoods.mp (hF h)).2 rfl
  have hxO : x ∉ O := fun h => (mem_pureGoods.mp (hO x h).1).1 rfl
  have hyO : y ∉ O := fun h => (mem_pureGoods.mp (hO y h).1).2 rfl
  have hEN : Disjoint E (insert x O) := by
    apply Finset.disjoint_left.mpr
    intro g hg hg'
    rcases Finset.mem_insert.mp hg' with he | ho
    · exact hxE (he ▸ hg)
    · exact (hO g ho).2 (Finset.mem_union_left F hg)
  have hFN : Disjoint F (insert x O) := by
    apply Finset.disjoint_left.mpr
    intro g hg hg'
    rcases Finset.mem_insert.mp hg' with he | ho
    · exact hxF (he ▸ hg)
    · exact (hO g ho).2 (Finset.mem_union_right E hg)
  have hEY : Disjoint E ({y} : Finset Good) := by simpa using hyE
  have hFY : Disjoint F ({y} : Finset Good) := by simpa using hyF
  have hNY : Disjoint (insert x O) ({y} : Finset Good) := by
    simp [hyO,hxy.symm]
  have hOc : O.card = 3 := staffed_exterior_card hxy hE hF hcE hcF hd
  have hNc : (insert x O).card = 4 := by
    rw [Finset.card_insert_of_notMem hxO,hOc]
  apply complete_of_disjoint_card
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | contradiction
      | exact hd
      | exact hd.symm
      | exact hEN
      | exact hEN.symm
      | exact hFN
      | exact hFN.symm
      | exact hEY
      | exact hEY.symm
      | exact hFY
      | exact hFY.symm
      | exact hNY
      | exact hNY.symm
  · rw [Fin.sum_univ_four]
    change E.card + F.card + (insert x O).card + ({y} : Finset Good).card = 9
    rw [hcE,hcF,hNc,Finset.card_singleton]

private theorem pair_from_two_members {T : Finset Good} (hT : T.card = 2)
    {a b : Good} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) : T = {a,b} := by
  symm
  apply Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩)
  simp [Finset.card_insert_of_notMem,hab,hT]

/-- Any hypothetical paid opposite-clan pair meets each staffed bank. -/
theorem staffed_opposite_intersection
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (hno : ¬ HasCompleteEFX v)
    {E F : Finset Good}
    (hE : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 E)
    (hF : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 F)
    (j : Agent) (hj : j = 2 ∨ j = 3) {T : Finset Good}
    (hT : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j T) :
    (∃ a, a ∈ E ∧ a ∈ T) ∧ (∃ b, b ∈ F ∧ b ∈ T) := by
  constructor
  · apply Finset.not_disjoint_iff.mp
    intro hd
    exact hno (opposite_paid_pairs hn x y hxy hp (Or.inl rfl) hj hE hT hd)
  · apply Finset.not_disjoint_iff.mp
    intro hd
    exact hno (opposite_paid_pairs hn x y hxy hp (Or.inr rfl) hj hF hT hd)

/-- Every opposite-clan paid pure pair lies in the physical four-good core. -/
theorem staffed_opposite_paid_subset_core
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i)) (hno : ¬ HasCompleteEFX v)
    {E F : Finset Good}
    (hE : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 E)
    (hF : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 F)
    (hd : Disjoint E F) (j : Agent) (hj : j = 2 ∨ j = 3) {T : Finset Good}
    (hT : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j T) : T ⊆ E ∪ F := by
  obtain ⟨⟨a,ha,hat⟩,⟨b,hb,hbt⟩⟩ :=
    staffed_opposite_intersection hn hxy hp hno hE hF j hj hT
  have hab : a ≠ b := fun he => Finset.disjoint_left.mp hd ha (he.symm ▸ hb)
  rw [pair_from_two_members hT.2.1 hat hbt hab]
  exact Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left F ha,
    Finset.singleton_subset_iff.mpr (Finset.mem_union_right E hb)⟩

/-- Every pure pair containing a physical exterior is strictly below the
opposite row's native floor, as required by the staffed hand setup. -/
theorem staffed_opposite_exterior_pair_cap
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i)) (hno : ¬ HasCompleteEFX v)
    {E F : Finset Good}
    (hE : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 E)
    (hF : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 F)
    (hd : Disjoint E F) (j : Agent) (hj : j = 2 ∨ j = 3)
    {T : Finset Good} (hT : T ⊆ pureGoods x y) (hcT : T.card = 2)
    {t : Good} (ht : t ∈ T) (htO : t ∈ bankExterior x y E F) :
    value v j T < v j y := by
  have hpj : twoClanAnchors x y j = y := by rcases hj with rfl | rfl <;> rfl
  by_contra! hpay
  have hPaid : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j T :=
    ⟨hT,hcT,by simpa only [hpj] using hpay⟩
  exact (Finset.mem_sdiff.mp htO).2
    (staffed_opposite_paid_subset_core hn hxy hp hno hE hF hd j hj hPaid ht)

/-- A paid foreign favorite with one exterior would extend the two actual
staffed banks to four funded pairs. The second pad is physically distinct. -/
theorem staffed_opposite_foreign_pad_cap
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i)) (hno : ¬ HasCompleteEFX v)
    {E F : Finset Good}
    (hE : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 E)
    (hF : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 F)
    (hd : Disjoint E F) (j : Agent) (hj : j = 2 ∨ j = 3)
    {t : Good} (ht : t ∈ bankExterior x y E F) : v j x + v j t < v j y := by
  classical
  let O := bankExterior x y E F
  have hOc : O.card = 3 := staffed_exterior_card hxy hE.1 hF.1 hE.2.1 hF.2.1 hd
  have hrem : (O.erase t).card = 2 := by rw [Finset.card_erase_of_mem ht,hOc]
  obtain ⟨u,hu⟩ := Finset.card_pos.mp (by rw [hrem]; decide : 0 < (O.erase t).card)
  have huO : u ∈ O := Finset.mem_of_mem_erase hu
  have htu : t ≠ u := (Finset.mem_erase.mp hu).1.symm
  have htp := mem_pureGoods.mp (Finset.mem_sdiff.mp ht).1
  have hup := mem_pureGoods.mp (Finset.mem_sdiff.mp huO).1
  have hxE : x ∉ E := fun h => (mem_pureGoods.mp (hE.1 h)).1 rfl
  have hyE : y ∉ E := fun h => (mem_pureGoods.mp (hE.1 h)).2 rfl
  have hxF : x ∉ F := fun h => (mem_pureGoods.mp (hF.1 h)).1 rfl
  have hyF : y ∉ F := fun h => (mem_pureGoods.mp (hF.1 h)).2 rfl
  have htE : t ∉ E := fun h => (Finset.mem_sdiff.mp ht).2 (Finset.mem_union_left F h)
  have htF : t ∉ F := fun h => (Finset.mem_sdiff.mp ht).2 (Finset.mem_union_right E h)
  have huE : u ∉ E := fun h => (Finset.mem_sdiff.mp huO).2 (Finset.mem_union_left F h)
  have huF : u ∉ F := fun h => (Finset.mem_sdiff.mp huO).2 (Finset.mem_union_right E h)
  have hEx : Disjoint E ({x,t} : Finset Good) := by simp [hxE,htE]
  have hFx : Disjoint F ({x,t} : Finset Good) := by simp [hxF,htF]
  have hEy : Disjoint E ({y,u} : Finset Good) := by simp [hyE,huE]
  have hFy : Disjoint F ({y,u} : Finset Good) := by simp [hyF,huF]
  have hxyPad : Disjoint ({x,t} : Finset Good) {y,u} := by
    apply Finset.disjoint_left.mpr
    intro g hg hg'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg hg'
    rcases hg with rfl | rfl <;> rcases hg' with he | he
    · exact hxy he
    · exact hup.1.symm he
    · exact htp.2 he
    · exact htu he
  let P : Agent → Finset Good := ![E,F,{x,t},{y,u}]
  have hsize (i : Agent) : (P i).card = 2 := by
    fin_cases i <;> simp [P,hE.2.1,hF.2.1,Finset.card_insert_of_notMem,
      htp.1.symm,hup.2.symm]
  have hdis (i k : Agent) (hik : i ≠ k) : Disjoint (P i) (P k) := by
    fin_cases i <;> fin_cases k
    all_goals first
      | contradiction
      | exact hd
      | exact hd.symm
      | exact hEx
      | exact hEx.symm
      | exact hFx
      | exact hFx.symm
      | exact hEy
      | exact hEy.symm
      | exact hFy
      | exact hFy.symm
      | exact hxyPad
      | exact hxyPad.symm
  have pad_native (i : Agent) : v i y ≤ value v i ({y,u} : Finset Good) := by
    rw [value_insert v i y {u} (by simpa using hup.2.symm)]
    simp only [value,Finset.sum_singleton]
    linarith [hn i u]
  by_contra! hpay
  rcases hj with rfl | rfl
  · have floors (i : Agent) : v i (twoClanAnchors x y i) ≤ value v i (P i) := by
      fin_cases i
      · exact hE.2.2
      · exact hF.2.2
      · simpa [P,value,htp.1.symm] using hpay
      · exact pad_native 3
    obtain ⟨g,hseed⟩ := PairSeed.of_disjoint_pairs hsize hdis floors
    exact hno (complete_four_paid_pairs hn hp hseed)
  · let e : Equiv.Perm Agent := Equiv.swap 2 3
    let Q : Agent → Finset Good := fun i => P (e i)
    have floors (i : Agent) : v i (twoClanAnchors x y i) ≤ value v i (Q i) := by
      fin_cases i
      · change v 0 x ≤ value v 0 (P (e 0))
        rw [show e 0 = 0 by decide]
        exact hE.2.2
      · change v 1 x ≤ value v 1 (P (e 1))
        rw [show e 1 = 1 by decide]
        exact hF.2.2
      · simpa [Q,e,P] using pad_native 2
      · simpa [Q,e,P,value,htp.1.symm] using hpay
    obtain ⟨g,hseed⟩ := PairSeed.of_disjoint_pairs
      (fun i => hsize (e i))
      (fun i k hik => hdis (e i) (e k) (fun he => hik (e.injective he))) floors
    exact hno (complete_four_paid_pairs hn hp hseed)

/-- The two native raw banks are each strictly capped at every opposite row. -/
theorem staffed_opposite_raw_caps
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i)) (hno : ¬ HasCompleteEFX v)
    {E F : Finset Good}
    (hE : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 E)
    (hF : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 F)
    (hd : Disjoint E F) (j : Agent) (hj : j = 2 ∨ j = 3) :
    value v j E < v j y ∧ value v j F < v j y := by
  have hpj : twoClanAnchors x y j = y := by rcases hj with rfl | rfl <;> rfl
  constructor
  · by_contra! hpay
    have he : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j E :=
      ⟨hE.1,hE.2.1,by simpa only [hpj] using hpay⟩
    exact hno (opposite_paid_pairs hn x y hxy hp (Or.inr rfl) hj hF he hd.symm)
  · by_contra! hpay
    have hf : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j F :=
      ⟨hF.1,hF.2.1,by simpa only [hpj] using hpay⟩
    exact hno (opposite_paid_pairs hn x y hxy hp (Or.inl rfl) hj hE hf hd)

/-- Both opposite bare rows buy every literal head of either padded bank. -/
theorem staffed_opposite_padded_bank_caps
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i)) (hno : ¬ HasCompleteEFX v)
    {E F : Finset Good}
    (hE : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 E)
    (hF : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 F)
    (hd : Disjoint E F) (j : Agent) (hj : j = 2 ∨ j = 3)
    {t : Good} (ht : t ∈ bankExterior x y E F) :
    HeadBound v j (insert t E) (v j y) ∧ HeadBound v j (insert t F) (v j y) := by
  obtain ⟨hrawE,hrawF⟩ := staffed_opposite_raw_caps hn hxy hp hno hE hF hd j hj
  have one (B : Finset Good) (hB : B ⊆ pureGoods x y) (hcB : B.card = 2)
      (htB : t ∉ B) (hraw : value v j B < v j y) :
      HeadBound v j (insert t B) (v j y) := by
    apply head_insert_pair_le j hcB t htB (v j y) hraw.le
    intro a ha
    have hta : t ≠ a := fun he => htB (he.symm ▸ ha)
    have hs : ({t,a} : Finset Good) ⊆ pureGoods x y :=
      Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp ht).1,
        Finset.singleton_subset_iff.mpr (hB ha)⟩
    have hc : ({t,a} : Finset Good).card = 2 := by
      simp [Finset.card_insert_of_notMem,hta]
    have cap := staffed_opposite_exterior_pair_cap hn hxy hp hno hE hF hd j hj
      hs hc (Finset.mem_insert_self t {a}) ht
    simpa [value,hta] using cap.le
  exact ⟨one E hE.1 hE.2.1
      (fun he => (Finset.mem_sdiff.mp ht).2 (Finset.mem_union_left F he)) hrawE,
    one F hF.1 hF.2.1
      (fun hf => (Finset.mem_sdiff.mp ht).2 (Finset.mem_union_right E hf)) hrawF⟩

/-- Bare opposite rows also buy the physical native-x/exterior/exterior
triple, by the foreign-pad and pure-exterior caps. -/
theorem staffed_opposite_mixed_triple_cap
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i)) (hno : ¬ HasCompleteEFX v)
    {E F : Finset Good}
    (hE : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 E)
    (hF : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 F)
    (hd : Disjoint E F) (j : Agent) (hj : j = 2 ∨ j = 3)
    {S : Finset Good} (hS : S ⊆ bankExterior x y E F) (hcS : S.card = 2) :
    HeadBound v j (insert x S) (v j y) := by
  have hpure : S ⊆ pureGoods x y := fun _ hs => (Finset.mem_sdiff.mp (hS hs)).1
  have hxS : x ∉ S := fun hs => (mem_pureGoods.mp (hpure hs)).1 rfl
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (by rw [hcS]; decide : 0 < S.card)
  apply head_insert_pair_le j hcS x hxS (v j y)
  · exact (staffed_opposite_exterior_pair_cap hn hxy hp hno hE hF hd j hj
      hpure hcS ht (hS ht)).le
  · intro a ha
    exact (staffed_opposite_foreign_pad_cap hn hxy hp hno hE hF hd j hj (hS ha)).le

/-- Pareto maximality gives the hand proof's physical bank-atom ranking. -/
theorem pareto_staffed_atom_ge_spare
    {v : Valuation} {p : Agent → Good} {L E F : Finset Good} {i j : Agent}
    (h : ParetoStaffedBanks v p L i j E F)
    {t a : Good} (ht : t ∈ L) (htE : t ∉ E) (htF : t ∉ F) (ha : a ∈ E) :
    v i t ≤ v i a := by
  classical
  by_contra! hbad
  let U := insert t (E.erase a)
  have htErase : t ∉ E.erase a := fun hh => htE (Finset.mem_of_mem_erase hh)
  have hUcard : U.card = 2 := by
    rw [Finset.card_insert_of_notMem htErase,Finset.card_erase_of_mem ha,h.1.2.1]
  have hUL : U ⊆ L := Finset.insert_subset_iff.mpr
    ⟨ht,(Finset.erase_subset _ _).trans h.1.1⟩
  have hUval : value v i E < value v i U := by
    have hOld := value_erase v i a E ha
    have hNew := value_insert v i t (E.erase a) htErase
    change value v i E < value v i (insert t (E.erase a))
    linarith
  have hPaid : NativePaidPair v p L i U := ⟨hUL,hUcard,h.1.2.2.trans hUval.le⟩
  have hDis : Disjoint U F := by
    apply Finset.disjoint_left.mpr
    intro g hg hg'
    rcases Finset.mem_insert.mp hg with he | he
    · exact htF (he ▸ hg')
    · exact Finset.disjoint_left.mp h.2.2.1 (Finset.mem_of_mem_erase he) hg'
  have he := (h.2.2.2 U F hPaid h.2.1 hDis hUval.le (le_refl _)).1
  exact (ne_of_lt hUval) he.symm

theorem ParetoStaffedBanks.swap
    {v : Valuation} {p : Agent → Good} {L E F : Finset Good} {i j : Agent}
    (h : ParetoStaffedBanks v p L i j E F) : ParetoStaffedBanks v p L j i F E := by
  refine ⟨h.2.1,h.1,h.2.2.1.symm,?_⟩
  intro C D hC hD hCD hFC hED
  have hh := h.2.2.2 D C hD hC hCD.symm hED hFC
  exact ⟨hh.2,hh.1⟩

/-- A native pair whose two actual atoms dominate the pad has its raw
pair value as a valid bound for every padded physical deletion head. -/
theorem native_pair_pad_heads
    {v : Valuation} (i : Agent) {E : Finset Good} (hE : E.card = 2)
    (t : Good) (ht : t ∉ E) (hprice : ∀ a ∈ E, v i t ≤ v i a) :
    HeadBound v i (insert t E) (value v i E) := by
  apply head_insert_pair_le i hE t ht (value v i E) (le_refl _)
  intro a ha
  have hcard : (E.erase a).card = 1 := by rw [Finset.card_erase_of_mem ha,hE]
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hcard
  have hbE : b ∈ E := Finset.mem_of_mem_erase (by rw [hb]; simp)
  have hv := value_erase v i a E ha
  rw [hb] at hv
  simp only [value,Finset.sum_singleton] at hv
  change value v i E = v i a + v i b at hv
  have htb := hprice b hbE
  linarith

/-- If the first row strictly covets the mate bank, the second cannot
improve to any disjoint pure pair: give the coveted bank to the first row
and the candidate to the second in the Pareto comparison. -/
theorem pareto_mate_disjoint_pair_cap
    {v : Valuation} {p : Agent → Good} {L E F : Finset Good} {i j : Agent}
    (h : ParetoStaffedBanks v p L i j E F)
    (hmate : value v i E < value v i F)
    {T : Finset Good} (hT : T ⊆ L) (hcT : T.card = 2) (hdT : Disjoint T F) :
    value v j T < value v j F := by
  by_contra! hpay
  have hFi : NativePaidPair v p L i F :=
    ⟨h.2.1.1,h.2.1.2.1,h.1.2.2.trans hmate.le⟩
  have hTj : NativePaidPair v p L j T := ⟨hT,hcT,h.2.1.2.2.trans hpay⟩
  have he := (h.2.2.2 F T hFi hTj hdT.symm hmate.le hpay).1
  exact (ne_of_lt hmate) he.symm

/-- The three exterior labels can be padded onto the two native banks
and the free physical x anchor without changing the assigned stock. -/
theorem staffed_padded_split_partition
    {x y : Good} (hxy : x ≠ y) {E F : Finset Good}
    (hE : E ⊆ pureGoods x y) (hF : F ⊆ pureGoods x y)
    (hcE : E.card = 2) (hcF : F.card = 2) (hd : Disjoint E F)
    {t u w : Good} (ht : t ∈ bankExterior x y E F)
    (hu : u ∈ bankExterior x y E F) (hw : w ∈ bankExterior x y E F)
    (htu : t ≠ u) (htw : t ≠ w) (huw : u ≠ w)
    (hO : bankExterior x y E F = {t,u,w}) :
    Complete (![insert u E,insert w F,{x,t},{y}] : Agent → Finset Good) := by
  classical
  have hux : u ≠ x := (mem_pureGoods.mp (Finset.mem_sdiff.mp hu).1).1
  have hwx : w ≠ x := (mem_pureGoods.mp (Finset.mem_sdiff.mp hw).1).1
  have htx : t ≠ x := (mem_pureGoods.mp (Finset.mem_sdiff.mp ht).1).1
  have old := staffed_bank_partition hxy hE hF hcE hcF hd
  have step1 := complete_swap_first (complete_move_middle_atom
    (complete_swap_first old) (Finset.mem_insert_of_mem hu))
  have hw1 : w ∈ (insert x (bankExterior x y E F)).erase u :=
    Finset.mem_erase.mpr ⟨huw.symm,Finset.mem_insert_of_mem hw⟩
  have step2 := complete_move_middle_atom step1 hw1
  have hrest : ((insert x (bankExterior x y E F)).erase u).erase w =
      ({x,t} : Finset Good) := by
    rw [hO]
    ext a
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    aesop
  simpa only [hrest] using step2

/-- Put two exterior labels with the first native bank and leave the
remaining exterior on the x anchor. -/
theorem staffed_wide_split_partition
    {x y : Good} (hxy : x ≠ y) {E F : Finset Good}
    (hE : E ⊆ pureGoods x y) (hF : F ⊆ pureGoods x y)
    (hcE : E.card = 2) (hcF : F.card = 2) (hd : Disjoint E F)
    {t u w : Good} (ht : t ∈ bankExterior x y E F)
    (hu : u ∈ bankExterior x y E F) (hw : w ∈ bankExterior x y E F)
    (htu : t ≠ u) (htw : t ≠ w) (huw : u ≠ w)
    (hO : bankExterior x y E F = {t,u,w}) :
    Complete (![F,insert u (insert w E),{x,t},{y}] : Agent → Finset Good) := by
  classical
  have hux : u ≠ x := (mem_pureGoods.mp (Finset.mem_sdiff.mp hu).1).1
  have hwx : w ≠ x := (mem_pureGoods.mp (Finset.mem_sdiff.mp hw).1).1
  have htx : t ≠ x := (mem_pureGoods.mp (Finset.mem_sdiff.mp ht).1).1
  have old := complete_swap_first (staffed_bank_partition hxy hE hF hcE hcF hd)
  have step1 := complete_move_middle_atom old (Finset.mem_insert_of_mem hw)
  have hu1 : u ∈ (insert x (bankExterior x y E F)).erase w :=
    Finset.mem_erase.mpr ⟨huw,Finset.mem_insert_of_mem hu⟩
  have step2 := complete_move_middle_atom step1 hu1
  have hrest : ((insert x (bankExterior x y E F)).erase w).erase u =
      ({x,t} : Finset Good) := by
    rw [hO]
    ext a
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    aesop
  simpa only [hrest] using step2

/-- Native Pareto rank buys every actual three-head after two exterior
labels are added to a native pair. -/
theorem native_pair_double_pad_heads
    {v : Valuation} (i : Agent) {E : Finset Good} {u w : Good}
    (hu : u ∉ E) (hw : w ∉ E) (huw : u ≠ w)
    (hprice : ∀ a ∈ E, v i u ≤ v i a) :
    HeadBound v i (insert u (insert w E))
      (value v i E + max (v i u) (v i w)) := by
  have hu' : u ∉ insert w E := by simp [huw,hu]
  have hval : value v i (insert u (insert w E)) =
      v i u + v i w + value v i E := by
    rw [value_insert v i u _ hu',value_insert v i w _ hw]
    ring
  intro a ha
  have he := value_erase v i a (insert u (insert w E)) ha
  rw [hval] at he
  rcases Finset.mem_insert.mp ha with hau | ha
  · subst a
    linarith [le_max_right (v i u) (v i w)]
  rcases Finset.mem_insert.mp ha with haw | ha
  · subst a
    linarith [le_max_left (v i u) (v i w)]
  · linarith [hprice a ha,le_max_right (v i u) (v i w)]

/-- Every pure pair disjoint from either native staffed bank is below
the opposite row's native floor; otherwise the checked paid-pair exit applies. -/
theorem staffed_opposite_disjoint_pair_cap
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i)) (hno : ¬ HasCompleteEFX v)
    {E F : Finset Good}
    (hE : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 0 E)
    (hF : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) 1 F)
    (j : Agent) (hj : j = 2 ∨ j = 3) {T : Finset Good}
    (hT : T ⊆ pureGoods x y) (hTc : T.card = 2)
    (hd : Disjoint T E ∨ Disjoint T F) : value v j T < v j y := by
  have hpj : twoClanAnchors x y j = y := by rcases hj with rfl | rfl <;> rfl
  by_contra! hpay
  have hpT : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j T :=
    ⟨hT,hTc,by simpa only [hpj] using hpay⟩
  have hh := staffed_opposite_intersection hn hxy hp hno hE hF j hj hpT
  rcases hd with hd | hd
  · obtain ⟨a,ha,haT⟩ := hh.1
    exact Finset.disjoint_left.mp hd haT ha
  · obtain ⟨a,ha,haT⟩ := hh.2
    exact Finset.disjoint_left.mp hd haT ha

/-- Any actual pair in an enlarged bank either lies in the old bank,
or contains a physical pad whose favorite-plus-pad margin buys it. -/
theorem pair_cap_of_bank_and_pad_margins
    {v : Valuation} (hn : Nonnegative v) (i : Agent) (x : Good)
    (hx : Favorite v i x) {E Q : Finset Good} (b : ℝ)
    (hE : value v i E ≤ b)
    (hpad : ∀ a ∈ Q, a ∉ E → v i x + v i a ≤ b)
    {T : Finset Good} (hT : T ⊆ Q) (hTc : T.card = 2) : value v i T ≤ b := by
  classical
  by_cases hTE : T ⊆ E
  · exact (value_subset_monotone hn i hTE).trans hE
  · have hsome : ∃ a ∈ T, a ∉ E := by
      by_contra! h
      exact hTE (fun a ha => h a ha)
    obtain ⟨a,ha,haE⟩ := hsome
    have hrem : (T.erase a).card = 1 := by rw [Finset.card_erase_of_mem ha,hTc]
    obtain ⟨c,hc⟩ := Finset.card_eq_one.mp hrem
    have he := value_erase v i a T ha
    rw [hc] at he
    simp only [value,Finset.sum_singleton] at he
    change value v i T = v i a + v i c at he
    linarith [hx c,hpad a (hT ha) haE]

/-- The actual one-core/exterior triple stocks used after a quartet
head debt. The other core atom goes to x; t is either attached to x
or attached to the mate bank. -/
theorem staffed_core_triple_stocks
    {x y : Good} (hxy : x ≠ y) {E F : Finset Good}
    (hE : E ⊆ pureGoods x y) (hF : F ⊆ pureGoods x y)
    (hcE : E.card = 2) (hcF : F.card = 2) (hd : Disjoint E F)
    {a b t u w : Good} (hab : a ≠ b) (hEeq : E = {a,b})
    (ht : t ∈ bankExterior x y E F) (hu : u ∈ bankExterior x y E F)
    (hw : w ∈ bankExterior x y E F)
    (htu : t ≠ u) (htw : t ≠ w) (huw : u ≠ w)
    (hO : bankExterior x y E F = {t,u,w}) :
    Complete (![({a,u,w} : Finset Good),insert t F,{x,b},{y}] : Agent → Finset Good) ∧
    Complete (![F,({a,u,w} : Finset Good),{x,b,t},{y}] : Agent → Finset Good) := by
  classical
  let Q := insert u (insert w E)
  let N : Finset Good := {x,t}
  have ha : a ∈ E := by simp [hEeq]
  have hb : b ∈ E := by simp [hEeq]
  have huE : u ∉ E := fun hh => (Finset.mem_sdiff.mp hu).2 (Finset.mem_union_left F hh)
  have hwE : w ∉ E := fun hh => (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left F hh)
  have hau : a ≠ u := fun he => huE (he ▸ ha)
  have haw : a ≠ w := fun he => hwE (he ▸ ha)
  have hbu : b ≠ u := fun he => huE (he ▸ hb)
  have hbw : b ≠ w := fun he => hwE (he ▸ hb)
  have htx : t ≠ x := (mem_pureGoods.mp (Finset.mem_sdiff.mp ht).1).1
  have hR : Q.erase b = ({a,u,w} : Finset Good) := by
    change (insert u (insert w E)).erase b = {a,u,w}
    rw [hEeq]
    ext c
    simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
    aesop
  have hbQ : b ∈ Q := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hb)
  have hstock : Complete (![F,Q,N,{y}] : Agent → Finset Good) :=
    staffed_wide_split_partition hxy hE hF hcE hcF hd ht hu hw htu htw huw hO
  constructor
  · have htN : t ∈ N := by simp [N]
    have first := complete_move_middle_atom (complete_swap_first hstock) htN
    have nrest : N.erase t = {x} := by
      change (insert x ({t} : Finset Good)).erase t = {x}
      simp only [Finset.erase_insert_of_ne (Ne.symm htx), Finset.erase_singleton] <;> rfl
    rw [nrest] at first
    have second := complete_move_middle_atom (complete_cycle_three first) hbQ
    have third := complete_cycle_three (complete_cycle_three second)
    simpa [hR,Finset.pair_comm] using third
  · have moved := complete_swap_middle
      (complete_move_middle_atom (complete_swap_middle hstock) hbQ)
    have hM : insert b N = ({x,b,t} : Finset Good) := by
      ext c
      simp only [N,Finset.mem_insert,Finset.mem_singleton]
      aesop
    simpa only [hR,hM] using moved

/-- A Pareto staffed assignment forbids a strict improvement at both
rows by exchanging one physical core atom. -/
theorem pareto_no_improving_core_exchange
    {v : Valuation} {p : Agent → Good} {L E F : Finset Good} {i j : Agent}
    (h : ParetoStaffedBanks v p L i j E F)
    {e f : Good} (he : e ∈ E) (hf : f ∈ F)
    (hi : v i e < v i f) (hj : v j f < v j e) : False := by
  classical
  let C := insert f (E.erase e)
  let D := insert e (F.erase f)
  have hfE : f ∉ E := fun hh => Finset.disjoint_left.mp h.2.2.1 hh hf
  have heF : e ∉ F := fun hh => Finset.disjoint_left.mp h.2.2.1 he hh
  have hef : e ≠ f := fun hh => heF (hh.symm ▸ hf)
  have hfErase : f ∉ E.erase e := fun hh => hfE (Finset.mem_of_mem_erase hh)
  have heErase : e ∉ F.erase f := fun hh => heF (Finset.mem_of_mem_erase hh)
  have hCc : C.card = 2 := by
    rw [Finset.card_insert_of_notMem hfErase,Finset.card_erase_of_mem he,h.1.2.1]
  have hDc : D.card = 2 := by
    rw [Finset.card_insert_of_notMem heErase,Finset.card_erase_of_mem hf,h.2.1.2.1]
  have hCL : C ⊆ L := Finset.insert_subset_iff.mpr
    ⟨h.2.1.1 hf,(Finset.erase_subset _ _).trans h.1.1⟩
  have hDL : D ⊆ L := Finset.insert_subset_iff.mpr
    ⟨h.1.1 he,(Finset.erase_subset _ _).trans h.2.1.1⟩
  have hCi : value v i E < value v i C := by
    have hold := value_erase v i e E he
    have hnew := value_insert v i f (E.erase e) hfErase
    change value v i E < value v i (insert f (E.erase e))
    linarith
  have hDj : value v j F < value v j D := by
    have hold := value_erase v j f F hf
    have hnew := value_insert v j e (F.erase f) heErase
    change value v j F < value v j (insert e (F.erase f))
    linarith
  have hCD : Disjoint C D := by
    apply Finset.disjoint_left.mpr
    intro a ha ha'
    rcases Finset.mem_insert.mp ha with ha | ha <;>
      rcases Finset.mem_insert.mp ha' with ha' | ha'
    · exact hef (ha'.symm.trans ha)
    · exact (Finset.mem_erase.mp ha').1 ha
    · exact (Finset.mem_erase.mp ha).1 ha'
    · exact Finset.disjoint_left.mp h.2.2.1 (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase ha')
  have hC : NativePaidPair v p L i C := ⟨hCL,hCc,h.1.2.2.trans hCi.le⟩
  have hD : NativePaidPair v p L j D := ⟨hDL,hDc,h.2.1.2.2.trans hDj.le⟩
  have heq := (h.2.2.2 C D hC hD hCD hCi.le hDj.le).1
  exact (ne_of_lt hCi) heq.symm

/-- If every atom of a native pair dominates a pad, each physical
core-plus-pad pair is paid by that native pair. -/
theorem native_pair_mixed_pad_le
    {v : Valuation} (i : Agent) {E : Finset Good} (hc : E.card = 2)
    (w : Good) (hrank : ∀ a ∈ E, v i w ≤ v i a)
    (e : Good) (he : e ∈ E) : v i e + v i w ≤ value v i E := by
  have hcard : (E.erase e).card = 1 := by rw [Finset.card_erase_of_mem he,hc]
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hcard
  have haE : a ∈ E := Finset.mem_of_mem_erase (by rw [ha]; simp)
  have hvalue := value_erase v i e E he
  rw [ha] at hvalue
  simp only [value,Finset.sum_singleton] at hvalue
  change value v i E = v i e + v i a at hvalue
  linarith [hrank a haE]

end Pro22TwoClans
