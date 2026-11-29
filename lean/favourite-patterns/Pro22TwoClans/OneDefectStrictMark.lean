import Pro22TwoClans.OneDefectDirectional

/-!
Strict-singleton scalar restoration at original prices. The only
three-cap hypothesis is the proved restricted outside cap at A, B, D;
no pure-pair cap at C is used. Every C native receipt below faces only
outside heads or physical atoms. UNCHECKED pending the pinned replay.
-/

set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird

namespace OneDefect
open PairCaps (CapAt FourRank exists_four_rank)

private theorem pure_not_native {x y : Good} {T : Finset Good}
    (hT : T ⊆ pureGoods x y) : x ∉ T ∧ y ∉ T :=
  ⟨pure_not_x hT,pure_not_y hT⟩

private theorem pair_head {v : Valuation} (i : Agent) {a b : Good}
    (hab : a ≠ b) {r : ℝ} (ha : v i a ≤ r) (hb : v i b ≤ r) :
    HeadBound v i {a,b} r := SoleInternal.pair_head_bound i hab ha hb

structure StrictMark (v : Valuation) (x y m : Good) : Prop where
  pure : m ∈ pureGoods x y
  dominant : ∀ t ∈ (pureGoods x y).erase m,
    value v 2 (((pureGoods x y).erase m).erase t) < v 2 m
  outside_caps : ∀ i, i = 0 ∨ i = 1 ∨ i = 3 →
    CapAt v i ((pureGoods x y).erase m) 3 (v i (twoClanAnchors x y i))

theorem StrictMark.card {v : Valuation} {x y m : Good}
    (h : Context v x y) (hm : StrictMark v x y m) :
    ((pureGoods x y).erase m).card = 6 := by
  rw [Finset.card_erase_of_mem hm.pure,pureGoods_card h.distinct]

theorem StrictMark.subset {v : Valuation} {x y m : Good}
    (h : Context v x y) (hm : StrictMark v x y m)
    (T : Finset Good) (hT : T ⊆ (pureGoods x y).erase m) (hc : T.card ≤ 5) :
    value v 2 T < v 2 m :=
  dominant_singleton_subset h.nonnegative 2 (pureGoods x y)
    (pureGoods_card h.distinct) m hm.pure hm.dominant T hT hc

theorem StrictMark.scalar {v : Valuation} {x y m : Good}
    (h : Context v x y) (hm : StrictMark v x y m) :
    ScalarCut v 2 (pureGoods x y) {m} ((pureGoods x y).erase m) := by
  have hs := PairCaps.sdiff_stock (Finset.singleton_subset_iff.mpr hm.pure)
  have hs' : ScalarStock (pureGoods x y) {m} ((pureGoods x y).erase m) := by
    simpa only [Finset.sdiff_singleton_eq_erase] using hs
  refine ⟨hs'.disjoint,hs'.union_eq,?_,?_⟩
  · intro g hg
    have he : g = m := Finset.mem_singleton.mp hg
    subst g
    simpa using value_nonnegative v h.nonnegative 2 ((pureGoods x y).erase m)
  · intro g hg
    simpa [value] using (hm.dominant g hg).le

theorem StrictMark.caps {v : Valuation} {x y m : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v) (hm : StrictMark v x y m)
    (i : Agent) (hi : i = 0 ∨ i = 1 ∨ i = 3) :
    CapAt v i ((pureGoods x y).erase m) 3 (v i (twoClanAnchors x y i)) :=
  hm.outside_caps i hi

theorem StrictMark.swapX {v : Valuation} {x y m : Good}
    (hm : StrictMark v x y m) :
    StrictMark (fun i g => v ((Equiv.swap 0 1 : Equiv.Perm Agent) i) g) x y m := by
  refine ⟨hm.pure,?_,?_⟩
  · simpa [value,Equiv.swap_apply_def] using hm.dominant
  · intro i hi S hS hc
    rcases hi with rfl | rfl | rfl
    · simpa [value,twoClanAnchors,Equiv.swap_apply_def] using hm.outside_caps 1 (Or.inr (Or.inl rfl)) S hS hc
    · simpa [value,twoClanAnchors,Equiv.swap_apply_def] using hm.outside_caps 0 (Or.inl rfl) S hS hc
    · simpa [value,twoClanAnchors,Equiv.swap_apply_def] using hm.outside_caps 3 (Or.inr (Or.inr rfl)) S hS hc

private theorem marked_complement_stock {x y m : Good}
    (hm : m ∈ pureGoods x y) {Q : Finset Good}
    (hQ : Q ⊆ (pureGoods x y).erase m) :
    ScalarStock (pureGoods x y) Q (insert m (((pureGoods x y).erase m) \ Q)) := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro g hg hg'
    rcases Finset.mem_insert.mp hg' with he | he
    · exact (Finset.mem_erase.mp (hQ hg)).1 he
    · exact (Finset.mem_sdiff.mp he).2 hg
  · ext g
    simp only [Finset.mem_union,Finset.mem_insert,Finset.mem_sdiff,Finset.mem_erase]
    constructor
    · intro hg
      rcases hg with hg | rfl | hg
      · exact Finset.mem_of_mem_erase (hQ hg)
      · exact hm
      · exact hg.1.2
    · intro hg
      by_cases hgm : g = m
      · exact Or.inr (Or.inl hgm)
      by_cases hgQ : g ∈ Q
      · exact Or.inl hgQ
      · exact Or.inr (Or.inr ⟨⟨hgm,hg⟩,hgQ⟩)

private theorem strict_mark_trial {v : Valuation} {x y m : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v) (hm : StrictMark v x y m)
    {Q : Finset Good} (hQ : Q ⊆ (pureGoods x y).erase m) (hQc : Q.card = 4)
    (haccept : HeadBound v 1 (insert m (((pureGoods x y).erase m) \ Q)) (value v 1 Q)) :
    HasCompleteEFX v := by
  let R := (pureGoods x y).erase m
  let K := R \ Q
  have hKc : K.card = 2 := by
    rw [Finset.card_sdiff_of_subset hQ,hm.card h,hQc]
  have hmR : m ∉ R := by simp [R]
  have hmK : m ∉ K := fun hg => hmR (Finset.mem_sdiff.mp hg).1
  have hVc : (insert m K).card = 3 := by rw [Finset.card_insert_of_notMem hmK,hKc]
  have hs := marked_complement_stock hm.pure hQ
  have hfloor : v 2 m ≤ value v 2 (insert m K) := atom_le h.nonnegative 2 (by simp)
  exact complete_pure_cut h.nonnegative h.distinct hs
    ((hm.caps h hno 0 (Or.inl rfl)).head hQ (by omega))
    ((h.pairCap 0 (by decide)).head hs.right_subset (by change (insert m K).card ≤ 3; omega)) haccept
    (fun g hg => (hm.subset h (Q.erase g)
      ((Finset.erase_subset _ _).trans hQ) (by rw [Finset.card_erase_of_mem hg,hQc]; decide)).le.trans hfloor)
    ((hm.caps h hno 3 (Or.inr (Or.inr rfl))).head hQ (by omega))
    ((h.pairCap 3 (by decide)).head hs.right_subset (by change (insert m K).card ≤ 3; omega))

private theorem strict_mark_trial_at {v : Valuation} {x y m : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v) (hm : StrictMark v x y m)
    {Q : Finset Good} (hQ : Q ⊆ (pureGoods x y).erase m) (hQc : Q.card = 4)
    (i : Agent) (hi : i = 0 ∨ i = 1)
    (haccept : HeadBound v i (insert m (((pureGoods x y).erase m) \ Q)) (value v i Q)) :
    HasCompleteEFX v := by
  rcases hi with rfl | rfl
  · let e : Equiv.Perm Agent := Equiv.swap 0 1
    have he : ∀ k, twoClanAnchors x y (e k) = twoClanAnchors x y k := by
      intro k; fin_cases k <;> simp [e,twoClanAnchors,Equiv.swap_apply_def]
    have hnew := h.swapX
    have hno' : ¬ HasCompleteEFX (fun k g => v (e k) g) :=
      fun hh => hno (unpermute_rows_complete_efx e hh)
    have hm' : StrictMark (fun k g => v (e k) g) x y m := hm.swapX
    apply unpermute_rows_complete_efx e
    apply strict_mark_trial hnew hno' hm' hQ hQc
    simpa [HeadBound,value,e,Equiv.swap_apply_def] using haccept
  · exact strict_mark_trial h hno hm hQ hQc haccept

/-- Both failed four-good trials yield the strict fifth-price margin
used by every subsequent singleton endgame recut. -/
theorem strict_mark_margin {v : Valuation} {x y m : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v) (hm : StrictMark v x y m)
    (i : Agent) (hi : i = 0 ∨ i = 1) {Q : Finset Good} {f : Good}
    (hrank : FourRank v i ((pureGoods x y).erase m) Q f) :
    value v i Q < v i m + v i f := by
  classical
  let R := (pureGoods x y).erase m
  let K := R \ Q
  have hKc : K.card = 2 := by
    rw [Finset.card_sdiff_of_subset hrank.top.subset,hm.card h,hrank.top.card]
  have hmK : m ∉ K := by
    intro hg
    exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hg).1).1 rfl
  have hbad : ¬ HeadBound v i (insert m K) (value v i Q) :=
    fun ha => hno (strict_mark_trial_at h hno hm hrank.top.subset hrank.top.card i hi ha)
  obtain ⟨g,hg,hdebt⟩ := (not_headBound_iff v i _ _).mp hbad
  rcases Finset.mem_insert.mp hg with hgm | hgK
  · subst g
    have hprice : value v i K ≤ value v i Q :=
      hrank.top.maximum K Finset.sdiff_subset (by rw [hKc]; decide)
    have he : (insert m K).erase m = K := by simp [hmK]
    rw [he] at hdebt
    exact False.elim ((not_lt_of_ge hprice) hdebt)
  · have hgm : g ≠ m := by intro he; exact hmK (he ▸ hgK)
    have hcard : (K.erase g).card = 1 := by rw [Finset.card_erase_of_mem hgK,hKc]
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hcard
    have haK : a ∈ K := Finset.mem_of_mem_erase (by rw [ha]; simp)
    have hmax := hrank.upper a haK
    have hset : (insert m K).erase g = insert m (K.erase g) := by
      ext b
      simp only [Finset.mem_erase,Finset.mem_insert]
      aesop
    have hnot : m ∉ K.erase g := fun hh => hmK (Finset.mem_of_mem_erase hh)
    rw [hset,value_insert v i m (K.erase g) hnot,ha] at hdebt
    rw [show value v i ({a} : Finset Good) = v i a by simp [value]] at hdebt
    linarith

private theorem split_pair_max (v : Valuation) (i : Agent)
    (K : Finset Good) (hK : K.card = 2) :
    ∃ t u : Good, t ≠ u ∧ K = {t,u} ∧ v i u ≤ v i t := by
  classical
  obtain ⟨t,ht,hmax⟩ := Finset.exists_max_image K (v i)
    (Finset.card_pos.mp (by rw [hK]; decide))
  have hc : (K.erase t).card = 1 := by rw [Finset.card_erase_of_mem ht,hK]
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp hc
  have hum : u ∈ K.erase t := by rw [hu]; simp
  refine ⟨t,u,(Finset.mem_erase.mp hum).1.symm,?_,hmax u (Finset.mem_of_mem_erase hum)⟩
  have hh := Finset.insert_erase ht
  rw [hu] at hh
  exact hh.symm

/-- A four-set paid by the y-mate closes the strict-mark branch. The
only exposed foreign native price is repaired by the second literal layout. -/
theorem strict_mark_paid_four_D {v : Valuation} {x y m : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v) (hm : StrictMark v x y m)
    {Q : Finset Good} (hQ : Q ⊆ (pureGoods x y).erase m) (hQc : Q.card = 4)
    (hpaid : v 3 y < value v 3 Q) : HasCompleteEFX v := by
  classical
  let R := (pureGoods x y).erase m
  let K := R \ Q
  have hKc : K.card = 2 := by
    rw [Finset.card_sdiff_of_subset hQ,hm.card h,hQc]
  obtain ⟨t,u,htu,hK,htuprice⟩ := split_pair_max v 1 K hKc
  have htK : t ∈ K := by rw [hK]; simp
  have huK : u ∈ K := by rw [hK]; simp
  have htR := (Finset.mem_sdiff.mp htK).1
  have huR := (Finset.mem_sdiff.mp huK).1
  have htQ := (Finset.mem_sdiff.mp htK).2
  have huQ := (Finset.mem_sdiff.mp huK).2
  have htm := (Finset.mem_erase.mp htR).1
  have hum := (Finset.mem_erase.mp huR).1
  have hmQ : m ∉ Q := fun hg => (Finset.mem_erase.mp (hQ hg)).1 rfl
  have hQL : Q ⊆ pureGoods x y := hQ.trans (Finset.erase_subset _ _)
  have hxQ := (pure_not_native hQL).1
  have hyQ := (pure_not_native hQL).2
  have hmx := (mem_pureGoods.mp hm.pure).1
  have hmy := (mem_pureGoods.mp hm.pure).2
  have htx := (mem_pureGoods.mp (Finset.mem_of_mem_erase htR)).1
  have hty := (mem_pureGoods.mp (Finset.mem_of_mem_erase htR)).2
  have hux := (mem_pureGoods.mp (Finset.mem_of_mem_erase huR)).1
  have huy := (mem_pureGoods.mp (Finset.mem_of_mem_erase huR)).2
  obtain ⟨B,f,hrank⟩ := exists_four_rank h.nonnegative 1 R (hm.card h)
  have hmargin := strict_mark_margin h hno hm 1 (Or.inr rfl) hrank
  obtain ⟨a,ha,hfa⟩ := hrank.fifth_pair (hm.card h) K Finset.sdiff_subset hKc
  have hat : v 1 a ≤ v 1 t := by
    rw [hK] at ha
    simp only [Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact le_rfl
    · exact htuprice
  have hfund : value v 1 B < v 1 m + v 1 t := by linarith
  have hQprice : value v 1 Q ≤ value v 1 B := hrank.top.maximum Q hQ (by omega)
  have huprice : v 1 u ≤ value v 1 B := by
    have hh := hrank.top.maximum {u} (Finset.singleton_subset_iff.mpr huR) (by simp)
    simpa [value] using hh
  have cap0 := hm.caps h hno 0 (Or.inl rfl)
  have hCQ : HeadBound v 2 Q (v 2 m) := by
    intro g hg
    exact (hm.subset h (Q.erase g) ((Finset.erase_subset _ _).trans hQ)
      (by rw [Finset.card_erase_of_mem hg,hQc]; decide)).le
  by_cases hyB : v 1 y ≤ v 1 m + v 1 t
  · let X : Agent → Finset Good := ![{x},{m,t},{y,u},Q]
    have hc : Complete X := by
      apply complete_of_disjoint_card
      · intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp_all [X,Finset.disjoint_insert_left,Finset.disjoint_insert_right,
            h.distinct,h.distinct.symm,hmx.symm,hmy.symm,htx.symm,hty.symm,
            hux.symm,huy.symm,hum.symm,htu.symm]
      · rw [Fin.sum_univ_four]
        simp [X,Finset.card_insert_of_notMem,htm.symm,huy.symm,hQc]
    have hf : ∀ i, i ≠ 1 → v i (twoClanAnchors x y i) ≤ value v i (X i) := by
      intro i hi
      fin_cases i
      · simp [X,twoClanAnchors,value]
      · exact False.elim (hi rfl)
      · exact atom_le h.nonnegative 2 (by simp [X])
      · exact hpaid.le
    refine ⟨X,hc,?_⟩
    intro i j g hg
    fin_cases j
    · have he : g = x := Finset.mem_singleton.mp hg
      subst g
      change value v i (({x} : Finset Good).erase x) ≤ value v i (X i)
      simpa using value_nonnegative v h.nonnegative i (X i)
    · by_cases hi : i = 1
      · subst i
        exact value_erase_le v h.nonnegative 1 (X 1) g hg
      · exact (small_bundle_head_le_favorite v h.nonnegative i _ (h.favorite i)
          (X 1) (by simp [X,Finset.card_insert_of_notMem,htm.symm]) g hg).trans (hf i hi)
    · by_cases hi : i = 1
      · subst i
        have huB : v 1 u ≤ v 1 m + v 1 t := huprice.trans hfund.le
        have hh := pair_head 1 huy.symm hyB huB g hg
        simpa [X,value,htm.symm] using hh
      · exact (small_bundle_head_le_favorite v h.nonnegative i _ (h.favorite i)
          (X 2) (by simp [X,Finset.card_insert_of_notMem,huy.symm]) g hg).trans (hf i hi)
    · fin_cases i
      · simpa [X,value,twoClanAnchors] using cap0.head hQ (by omega) g hg
      · have hh := (value_erase_le v h.nonnegative 1 Q g hg).trans (hQprice.trans hfund.le)
        simpa [X,value,htm.symm] using hh
      · exact (hCQ g hg).trans ((h.favorite 2 m).trans (hf 2 (by decide)))
      · exact value_erase_le v h.nonnegative 3 Q g hg
  · have hyhigh : v 1 m + v 1 t < v 1 y := lt_of_not_ge hyB
    let V := insert m K
    have hs : ScalarStock (pureGoods x y) Q V := marked_complement_stock hm.pure hQ
    have hmK : m ∉ K := fun hg => (Finset.mem_erase.mp (Finset.mem_sdiff.mp hg).1).1 rfl
    have hVc : V.card = 3 := by rw [Finset.card_insert_of_notMem hmK,hKc]
    let X : Agent → Finset Good := ![{x},{y},V,Q]
    have hc0 := complete_row_permutation (pure_partition_complete h.distinct hs) (Equiv.swap 1 3)
    have hc : Complete X := by
      convert hc0 using 1
      funext i; fin_cases i <;> simp [X,Equiv.swap_apply_def]
    have hBV : HeadBound v 1 V (v 1 y) := by
      intro g hg
      have hVeq : V = {m,t,u} := by simp [V,hK]
      rw [hVeq] at hg ⊢
      simp only [Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with he | he | he
      · subst g
        have hKprice := hrank.top.maximum K Finset.sdiff_subset (by rw [hKc]; decide)
        have hh := hKprice.trans (hfund.le.trans hyhigh.le)
        have hp : ({m,t,u} : Finset Good).erase m = {t,u} := by
          rw [Finset.erase_insert_eq_erase,Finset.erase_insert_of_ne htm,
            Finset.erase_eq_of_notMem (by simpa using hum.symm)]
        rw [hp]
        simpa only [hK,value,Finset.sum_pair htu] using hh
      · subst g
        have hp : ({m,t,u} : Finset Good).erase t = {m,u} := by
          rw [Finset.erase_insert_of_ne htm.symm,Finset.erase_insert_eq_erase,
            Finset.erase_eq_of_notMem (by simpa using htu)]
        rw [hp]
        have hh : v 1 m + v 1 u ≤ v 1 y := by linarith
        simpa only [value,Finset.sum_pair hum.symm] using hh
      · subst g
        have hp : ({m,t,u} : Finset Good).erase u = {m,t} := by
          rw [Finset.erase_insert_of_ne hum.symm, Finset.erase_insert_of_ne htu,
            Finset.erase_singleton,Finset.insert_empty]
        rw [hp]
        simpa only [value,Finset.sum_pair htm.symm] using hyhigh.le
    apply complete_of_two_pure_heads h.nonnegative x y V Q X hc
    · intro i; fin_cases i <;> simp [X]
    · intro i g hg
      fin_cases i
      · simpa [X,value,twoClanAnchors] using (h.pairCap 0 (by decide)).head hs.right_subset (by omega) g hg
      · simpa [X,value] using hBV g hg
      · exact value_erase_le v h.nonnegative 2 V g hg
      · exact ((h.pairCap 3 (by decide)).head hs.right_subset (by omega) g hg).trans hpaid.le
    · intro i g hg
      fin_cases i
      · simpa [X,value,twoClanAnchors] using cap0.head hQ (by omega) g hg
      · have hh := (value_erase_le v h.nonnegative 1 Q g hg).trans
          (hQprice.trans (hfund.le.trans hyhigh.le))
        simpa [X,value] using hh
      · exact (hCQ g hg).trans (atom_le h.nonnegative 2 (by simp [X,V]))
      · exact value_erase_le v h.nonnegative 3 Q g hg

/-- A paid four at one x-row leaves a top-five atom for the other x-row.
C keeps the dearer physical singleton among x and its strict pure mark. -/
theorem strict_mark_paid_four_X {v : Valuation} {x y m : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v) (hm : StrictMark v x y m)
    (capD : CapAt v 3 ((pureGoods x y).erase m) 4 (v 3 y))
    {Q : Finset Good} (hQ : Q ⊆ (pureGoods x y).erase m) (hQc : Q.card = 4)
    (hpaid : v 1 x < value v 1 Q) : HasCompleteEFX v := by
  classical
  let R := (pureGoods x y).erase m
  obtain ⟨A,f,hrank⟩ := exists_four_rank h.nonnegative 0 R (hm.card h)
  have hmargin := strict_mark_margin h hno hm 0 (Or.inl rfl) hrank
  have hfA := (Finset.mem_sdiff.mp hrank.fifth).2
  have hfR := (Finset.mem_sdiff.mp hrank.fifth).1
  have hFcard : (insert f A).card = 5 := by
    rw [Finset.card_insert_of_notMem hfA,hrank.top.card]
  have hFsub : insert f A ⊆ R := Finset.insert_subset_iff.mpr ⟨hfR,hrank.top.subset⟩
  have hex : ∃ t ∈ insert f A, t ∉ Q := by
    by_contra! hh
    have hs : insert f A ⊆ Q := fun g hg => hh g hg
    have hc := Finset.card_le_card hs
    rw [hFcard,hQc] at hc
    omega
  obtain ⟨t,htF,htQ⟩ := hex
  have htR := hFsub htF
  have htm := (Finset.mem_erase.mp htR).1
  have htL := Finset.mem_of_mem_erase htR
  have htx := (mem_pureGoods.mp htL).1
  have hty := (mem_pureGoods.mp htL).2
  have hmx := (mem_pureGoods.mp hm.pure).1
  have hmy := (mem_pureGoods.mp hm.pure).2
  have hmarginT : value v 0 A < v 0 m + v 0 t := by
    have hh := hrank.lower t htF
    linarith
  let W := R.erase t
  have hWc : W.card = 5 := by rw [Finset.card_erase_of_mem htR,hm.card h]
  have hQW : Q ⊆ W := by
    intro g hg
    refine Finset.mem_erase.mpr ⟨?_,hQ hg⟩
    intro he
    exact htQ (he ▸ hg)
  have hBfloor : v 1 x ≤ value v 1 W :=
    hpaid.le.trans (value_subset_monotone h.nonnegative 1 hQW)
  obtain ⟨c,d,hform,hcm,hcdprice⟩ : ∃ c d : Good,
      ((c = x ∧ d = m) ∨ (c = m ∧ d = x)) ∧
      v 2 m ≤ v 2 c ∧ v 2 d ≤ v 2 c := by
    rcases le_total (v 2 x) (v 2 m) with hh | hh
    · exact ⟨m,x,Or.inr ⟨rfl,rfl⟩,le_rfl,hh⟩
    · exact ⟨x,m,Or.inl ⟨rfl,rfl⟩,hh,hh⟩
  have hcd : c ≠ d := by
    rcases hform with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hmx.symm
    · exact hmx
  have hcy : c ≠ y := by
    rcases hform with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact h.distinct
    · exact hmy
  have hdy : d ≠ y := by
    rcases hform with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact hmy
    · exact h.distinct
  have hct : c ≠ t := by
    rcases hform with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact htx.symm
    · exact htm.symm
  have hdt : d ≠ t := by
    rcases hform with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact htm.symm
    · exact htx.symm
  have hAd : v 0 m ≤ v 0 d := by
    rcases hform with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact le_rfl
    · exact h.favorite 0 m
  have hxW : x ∉ W := by
    intro hg
    exact (mem_pureGoods.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg))).1 rfl
  have hyW : y ∉ W := by
    intro hg
    exact (mem_pureGoods.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hg))).2 rfl
  have hmW : m ∉ W := fun hg => (Finset.mem_erase.mp (Finset.mem_of_mem_erase hg)).1 rfl
  have htW : t ∉ W := by simp [W]
  have hcW : c ∉ W := by rcases hform with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> assumption
  have hdW : d ∉ W := by rcases hform with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> assumption
  let X : Agent → Finset Good := ![{d,t},W,{c},{y}]
  have hc : Complete X := by
    apply complete_of_disjoint_card
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        simp_all [X,Finset.disjoint_insert_left,Finset.disjoint_insert_right,
          Ne.symm hdy,Ne.symm hty,Ne.symm hcy]
    · rw [Fin.sum_univ_four]
      simp [X,Finset.card_insert_of_notMem,hdt,hWc]
  have hCt : v 2 t ≤ v 2 c := by
    have hh := hm.subset h {t} (Finset.singleton_subset_iff.mpr htR) (by simp)
    have hh' : v 2 t ≤ v 2 m := by simpa [value] using hh.le
    exact hh'.trans hcm
  apply complete_of_two_pure_heads h.nonnegative c y {d,t} W X hc
  · intro i; fin_cases i <;> simp [X]
  · intro i g hg
    fin_cases i
    · exact value_erase_le v h.nonnegative 0 {d,t} g hg
    · exact pair_head 1 hdt ((h.favorite 1 d).trans hBfloor)
        ((h.favorite 1 t).trans hBfloor) g hg
    · simpa [X,value] using pair_head 2 hdt hcdprice hCt g hg
    · simpa [X,value,twoClanAnchors] using pair_head 3 hdt (h.favorite 3 d) (h.favorite 3 t) g hg
  · intro i g hg
    fin_cases i
    · have hsmall : (W.erase g).card ≤ 4 := by rw [Finset.card_erase_of_mem hg,hWc]
      have hh := hrank.top.maximum (W.erase g)
        ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) hsmall
      have hb : value v 0 (W.erase g) ≤ v 0 d + v 0 t := by linarith
      simpa [X,value,hdt] using hb
    · exact value_erase_le v h.nonnegative 1 W g hg
    · have hh := (hm.subset h (W.erase g)
        ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _))
        (by rw [Finset.card_erase_of_mem hg,hWc]; decide)).le.trans hcm
      simpa [X,value] using hh
    · simpa [X,value] using capD.head (Finset.erase_subset _ _) (by change W.card ≤ 5; omega) g hg

private theorem strict_mark_paid_four_X_at {v : Valuation} {x y m : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v) (hm : StrictMark v x y m)
    (capD : CapAt v 3 ((pureGoods x y).erase m) 4 (v 3 y))
    {Q : Finset Good} (hQ : Q ⊆ (pureGoods x y).erase m) (hQc : Q.card = 4)
    (i : Agent) (hi : i = 0 ∨ i = 1) (hpaid : v i x < value v i Q) :
    HasCompleteEFX v := by
  rcases hi with rfl | rfl
  · let e : Equiv.Perm Agent := Equiv.swap 0 1
    have he : ∀ k, twoClanAnchors x y (e k) = twoClanAnchors x y k := by
      intro k; fin_cases k <;> simp [e,twoClanAnchors,Equiv.swap_apply_def]
    have hnew := h.swapX
    have hno' : ¬ HasCompleteEFX (fun k g => v (e k) g) :=
      fun hh => hno (unpermute_rows_complete_efx e hh)
    have hm' : StrictMark (fun k g => v (e k) g) x y m := hm.swapX
    apply unpermute_rows_complete_efx e
    exact strict_mark_paid_four_X hnew hno' hm'
      (by simpa [CapAt,value,e,Equiv.swap_apply_def] using capD) hQ hQc
      (by simpa [value,e,Equiv.swap_apply_def] using hpaid)
  · exact strict_mark_paid_four_X h hno hm capD hQ hQc hpaid

/-- After the four-good spends, all three noncutters cap every actual
four-subset of the six-label remainder. -/
theorem strict_mark_caps_four {v : Valuation} {x y m : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v) (hm : StrictMark v x y m)
    (i : Agent) (hi : i = 0 ∨ i = 1 ∨ i = 3) :
    CapAt v i ((pureGoods x y).erase m) 4 (v i (twoClanAnchors x y i)) := by
  have capD : CapAt v 3 ((pureGoods x y).erase m) 4 (v 3 y) := by
    intro Q hQ hc
    by_cases hc3 : Q.card ≤ 3
    · exact hm.caps h hno 3 (Or.inr (Or.inr rfl)) Q hQ hc3
    · by_contra! hpaid
      exact hno (strict_mark_paid_four_D h hno hm hQ (by omega) hpaid)
  intro Q hQ hc
  by_cases hc3 : Q.card ≤ 3
  · exact hm.caps h hno i hi Q hQ hc3
  rcases hi with rfl | rfl | rfl
  · by_contra! hpaid
    exact hno (strict_mark_paid_four_X_at h hno hm capD hQ (by omega) 0 (Or.inl rfl) hpaid)
  · by_contra! hpaid
    exact hno (strict_mark_paid_four_X_at h hno hm capD hQ (by omega) 1 (Or.inr rfl) hpaid)
  · exact capD Q hQ hc

theorem strict_mark_caps_four_all {v : Valuation} {x y m : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v) (hm : StrictMark v x y m) :
    PureCap v (twoClanAnchors x y) ((pureGoods x y).erase m) 4 := by
  intro i T hT hc
  fin_cases i
  · exact strict_mark_caps_four h hno hm 0 (Or.inl rfl) T hT hc
  · exact strict_mark_caps_four h hno hm 1 (Or.inr (Or.inl rfl)) T hT hc
  · exact (hm.subset h T hT (by omega)).le.trans (h.favorite 2 m)
  · exact strict_mark_caps_four h hno hm 3 (Or.inr (Or.inr rfl)) T hT hc

private theorem five_remainder {v : Valuation} {x y m : Good}
    (h : Context v x y) (hm : StrictMark v x y m)
    {Q : Finset Good} (hQ : Q ⊆ (pureGoods x y).erase m) (hQc : Q.card = 5) :
    ∃ t : Good, t ∈ (pureGoods x y).erase m ∧ t ∉ Q ∧
      ScalarStock (pureGoods x y) Q {m,t} := by
  have hrem : (((pureGoods x y).erase m) \ Q).card = 1 := by
    rw [Finset.card_sdiff_of_subset hQ,hm.card h,hQc]
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp hrem
  have htm : t ∈ ((pureGoods x y).erase m) \ Q := by rw [ht]; simp
  refine ⟨t,(Finset.mem_sdiff.mp htm).1,(Finset.mem_sdiff.mp htm).2,?_⟩
  simpa only [ht] using marked_complement_stock hm.pure hQ

/-- A five-set paid by an x-row and the strict mark plus its physical
omission form the complete five/pair endgame. -/
theorem strict_mark_paid_five_X {v : Valuation} {x y m : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v) (hm : StrictMark v x y m)
    {Q : Finset Good} (hQ : Q ⊆ (pureGoods x y).erase m) (hQc : Q.card = 5)
    (i : Agent) (hi : i = 0 ∨ i = 1) (hpaid : v i x < value v i Q) :
    HasCompleteEFX v := by
  obtain ⟨t,htR,htQ,hs⟩ := five_remainder h hm hQ hQc
  have htm : t ≠ m := (Finset.mem_erase.mp htR).1
  have hpair : ({m,t} : Finset Good).card = 2 := by simp [htm.symm]
  have hx : x ∉ ({m,t} : Finset Good) ∪ Q :=
    (pure_not_native (Finset.union_subset hs.right_subset hs.left_subset)).1
  have hy : y ∉ ({m,t} : Finset Good) ∪ Q :=
    (pure_not_native (Finset.union_subset hs.right_subset hs.left_subset)).2
  have cap := strict_mark_caps_four_all h hno hm
  have hQhead : ∀ j, HeadBound v j Q (v j (twoClanAnchors x y j)) :=
    fun j => cap.head j Q hQ (by omega)
  have hPhead : ∀ j, HeadBound v j {m,t} (v j (twoClanAnchors x y j)) :=
    fun j => small_bundle_head_le_favorite v h.nonnegative j _ (h.favorite j) {m,t} (by omega)
  have hC : HeadBound v 2 Q (value v 2 {m,t}) := by
    intro g hg
    exact (hm.subset h (Q.erase g) ((Finset.erase_subset _ _).trans hQ)
      (by rw [Finset.card_erase_of_mem hg,hQc]; decide)).le.trans
      (atom_le h.nonnegative 2 (by simp))
  rcases hi with rfl | rfl
  · exact complete_two_bare_banks h.nonnegative h.favorite
      (a := 2) (b := 0) (c := 1) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      {m,t} Q (by rw [hpair,hQc]) hs.disjoint.symm hpaid.le hx hy h.distinct hPhead hQhead hC
  · exact complete_two_bare_banks h.nonnegative h.favorite
      (a := 2) (b := 1) (c := 0) (d := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      {m,t} Q (by rw [hpair,hQc]) hs.disjoint.symm hpaid.le hx hy h.distinct hPhead hQhead hC

/-- If D pays a five-set, either B accepts its head from mark plus
omission, or B takes the five-set and C keeps mark plus omission. -/
theorem strict_mark_paid_five_D {v : Valuation} {x y m : Good}
    (h : Context v x y) (hno : ¬ HasCompleteEFX v) (hm : StrictMark v x y m)
    {Q : Finset Good} (hQ : Q ⊆ (pureGoods x y).erase m) (hQc : Q.card = 5)
    (hpaid : v 3 y < value v 3 Q) : HasCompleteEFX v := by
  classical
  obtain ⟨t,htR,htQ,hs⟩ := five_remainder h hm hQ hQc
  have htm : t ≠ m := (Finset.mem_erase.mp htR).1
  have hpair : ({m,t} : Finset Good).card = 2 := by simp [htm.symm]
  have hx : x ∉ ({m,t} : Finset Good) ∪ Q :=
    (pure_not_native (Finset.union_subset hs.right_subset hs.left_subset)).1
  have hy : y ∉ ({m,t} : Finset Good) ∪ Q :=
    (pure_not_native (Finset.union_subset hs.right_subset hs.left_subset)).2
  have cap := strict_mark_caps_four_all h hno hm
  have hQhead : ∀ j, HeadBound v j Q (v j (twoClanAnchors x y j)) :=
    fun j => cap.head j Q hQ (by omega)
  have hPhead : ∀ j, HeadBound v j {m,t} (v j (twoClanAnchors x y j)) :=
    fun j => small_bundle_head_le_favorite v h.nonnegative j _ (h.favorite j) {m,t} (by omega)
  by_cases hB : HeadBound v 1 Q (value v 1 {m,t})
  · exact complete_two_bare_banks h.nonnegative h.favorite
      (a := 1) (b := 3) (c := 0) (d := 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      {m,t} Q (by rw [hpair,hQc]) hs.disjoint.symm hpaid.le hx hy h.distinct hPhead hQhead hB
  · obtain ⟨g,hg,hdebt⟩ := (not_headBound_iff v 1 Q (value v 1 {m,t})).mp hB
    have hwhole : value v 1 {m,t} < value v 1 Q :=
      hdebt.trans_le (value_erase_le v h.nonnegative 1 Q g hg)
    have hBpair : HeadBound v 1 {m,t} (value v 1 Q) :=
      fun a ha => (value_erase_le v h.nonnegative 1 {m,t} a ha).trans hwhole.le
    have hC : HeadBound v 2 Q (value v 2 {m,t}) := by
      intro a ha
      exact (hm.subset h (Q.erase a) ((Finset.erase_subset _ _).trans hQ)
        (by rw [Finset.card_erase_of_mem ha,hQc]; decide)).le.trans
        (atom_le h.nonnegative 2 (by simp))
    exact complete_pure_cut h.nonnegative h.distinct hs
      (hQhead 0) (hPhead 0) hBpair hC (hQhead 3) (hPhead 3)

/-- All strict-singleton endgames: four-good spends, five-good spends,
and the final six-good remainder. This is a complete literal allocation. -/
theorem strict_mark_complete {v : Valuation} {x y m : Good}
    (h : Context v x y) (hm : StrictMark v x y m) : HasCompleteEFX v := by
  classical
  by_contra hno
  have cap4 := strict_mark_caps_four_all h hno hm
  have cap5 (i : Agent) (hi : i = 0 ∨ i = 1 ∨ i = 3) :
      CapAt v i ((pureGoods x y).erase m) 5 (v i (twoClanAnchors x y i)) := by
    intro Q hQ hc
    by_cases hc4 : Q.card ≤ 4
    · exact cap4 i Q hQ hc4
    · by_contra! hpaid
      rcases hi with rfl | rfl | rfl
      · exact hno (strict_mark_paid_five_X h hno hm hQ (by omega) 0 (Or.inl rfl) hpaid)
      · exact hno (strict_mark_paid_five_X h hno hm hQ (by omega) 1 (Or.inr rfl) hpaid)
      · exact hno (strict_mark_paid_five_D h hno hm hQ (by omega) hpaid)
  let R := (pureGoods x y).erase m
  have hc := hm.scalar h
  have hs : ScalarStock (pureGoods x y) R {m} :=
    ⟨hc.1.symm,by rw [Finset.union_comm]; exact hc.2.1⟩
  have single (i : Agent) (b : ℝ) (hb : 0 ≤ b) : HeadBound v i {m} b := by
    intro g hg
    have he : g = m := Finset.mem_singleton.mp hg
    subst g
    simpa using hb
  apply hno
  exact complete_pure_cut h.nonnegative h.distinct hs
    ((cap5 0 (Or.inl rfl)).head (fun _ hg => hg) (by rw [hm.card h]))
    (single 0 (v 0 x) (h.nonnegative 0 x))
    (single 1 (value v 1 R) (value_nonnegative v h.nonnegative 1 R))
    (fun g hg => by simpa [value] using (hm.dominant g hg).le)
    ((cap5 3 (Or.inr (Or.inr rfl))).head (fun _ hg => hg) (by rw [hm.card h]))
    (single 3 (v 3 y) (h.nonnegative 3 y))


end OneDefect
end Pro22TwoClans
