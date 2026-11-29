import Pro4AllShared.ThresholdScalar

/-!
# Minimum-four bank geometry

The pinned same-row-four-paid case: one marked cutter, its greatest four
physical pure marks, and the exact outside one-bank pair caps.
UNCHECKED SOURCE for the prescribed Lean / Mathlib versions.
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem threshold_value_union {v : Valuation} (i : Agent)
    {P Q : Finset Good} (hd : Disjoint P Q) :
    value v i (P ∪ Q) = value v i P + value v i Q := by
  unfold value
  rw [Finset.sum_union hd]

def MarkedFour (v : Valuation) (f : Agent → ℝ) (L : Finset Good) (a : Agent) : Prop :=
  ∃ P Q, PaidBanks v f L a a P Q ∧ P.card = 2 ∧ Q.card = 2

/-- A physical two-set meeting two disjoint sets lies in their union. -/
theorem two_hits_subset_union {P Q U : Finset Good}
    (hd : Disjoint P Q) (hU : U.card = 2)
    (hp : ¬ Disjoint U P) (hq : ¬ Disjoint U Q) : U ⊆ P ∪ Q := by
  classical
  have exP : ∃ p, p ∈ U ∧ p ∈ P := by
    by_contra he
    apply hp
    exact Finset.disjoint_left.mpr (fun x hu hp => he ⟨x, hu, hp⟩)
  have exQ : ∃ q, q ∈ U ∧ q ∈ Q := by
    by_contra he
    apply hq
    exact Finset.disjoint_left.mpr (fun x hu hq => he ⟨x, hu, hq⟩)
  obtain ⟨p, hpU, hpP⟩ := exP
  obtain ⟨q, hqU, hqQ⟩ := exQ
  have hpq : p ≠ q := by
    intro he
    exact Finset.disjoint_left.mp hd hpP (he.symm ▸ hqQ)
  have hsub : ({p, q} : Finset Good) ⊆ U := by
    intro z hz
    rcases Finset.mem_insert.mp hz with hzp | hzq
    · exact hzp.symm ▸ hpU
    · exact (Finset.mem_singleton.mp hzq).symm ▸ hqU
  have heq : ({p, q} : Finset Good) = U :=
    Finset.eq_of_subset_of_card_le hsub (by simp [hU, hpq])
  intro z hz
  rw [← heq] at hz
  rcases Finset.mem_insert.mp hz with hzp | hzq
  · exact Finset.mem_union.mpr (Or.inl (hzp.symm ▸ hpP))
  · exact Finset.mem_union.mpr (Or.inr ((Finset.mem_singleton.mp hzq).symm ▸ hqQ))

theorem markedFour_unique
    {v : Valuation} {f : Agent → ℝ} {L : Finset Good}
    (hcross : ∀ i j P Q, PaidBanks v f L i j P Q →
      P.card = 2 → Q.card = 2 → i = j)
    {a b : Agent} (ha : MarkedFour v f L a) (hb : MarkedFour v f L b) :
    a = b := by
  classical
  by_contra hab
  obtain ⟨P, Q, hPQ, hP, hQ⟩ := ha
  obtain ⟨U, V, hUV, hU, hV⟩ := hb
  obtain ⟨hUP, hUQ⟩ := outside_paid_pair_meets_banks hcross (Ne.symm hab)
    hPQ hP hQ hUV.1 hU hUV.2.2.2.1
  obtain ⟨hVP, hVQ⟩ := outside_paid_pair_meets_banks hcross (Ne.symm hab)
    hPQ hP hQ hUV.2.1 hV hUV.2.2.2.2
  have hsubU := two_hits_subset_union hPQ.2.2.1 hU hUP hUQ
  have hsubV := two_hits_subset_union hPQ.2.2.1 hV hVP hVQ
  have hsub : U ∪ V ⊆ P ∪ Q := by
    intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hsubU hz
    · exact hsubV hz
  have hcard : (P ∪ Q).card ≤ (U ∪ V).card := by
    rw [Finset.card_union_of_disjoint hPQ.2.2.1,
      Finset.card_union_of_disjoint hUV.2.2.1, hP, hQ, hU, hV]
  have hunion : U ∪ V = P ∪ Q := Finset.eq_of_subset_of_card_le hsub hcard
  have heq : value v a U + value v a V = value v a P + value v a Q := by
    rw [← threshold_value_union a hUV.2.2.1, hunion,
      threshold_value_union a hPQ.2.2.1]
  by_cases hpayU : StrictPaid v f a U
  · exact hab (hcross a b U V
      ⟨hUV.1, hUV.2.1, hUV.2.2.1, hpayU, hUV.2.2.2.2⟩ hU hV)
  · have hUcap : value v a U ≤ f a := le_of_not_gt hpayU
    have hpayV : StrictPaid v f a V := by
      have hPP : f a < value v a P := hPQ.2.2.2.1
      have hQQ : f a < value v a Q := hPQ.2.2.2.2
      dsimp [StrictPaid]
      linarith
    exact hab (hcross a b V U
      ⟨hUV.2.1, hUV.1, hUV.2.2.1.symm, hpayV, hUV.2.2.2.1⟩ hV hU)

/-- No two outside paid pairs are disjoint, even when their sponsors agree:
agreement would create a second internally marked row. -/
theorem markedFour_outside_pair_intersection
    {v : Valuation} {f : Agent → ℝ} {L : Finset Good}
    (hcross : ∀ i j P Q, PaidBanks v f L i j P Q →
      P.card = 2 → Q.card = 2 → i = j)
    {A i j : Agent} (hA : MarkedFour v f L A) (hiA : i ≠ A) (hjA : j ≠ A)
    {P Q : Finset Good} (hP : P ⊆ L) (hQ : Q ⊆ L)
    (hcP : P.card = 2) (hcQ : Q.card = 2)
    (hpaidP : StrictPaid v f i P) (hpaidQ : StrictPaid v f j Q) :
    ¬ Disjoint P Q := by
  intro hd
  have banks : PaidBanks v f L i j P Q := ⟨hP, hQ, hd, hpaidP, hpaidQ⟩
  have hij : i = j := hcross i j P Q banks hcP hcQ
  subst j
  exact hiA (markedFour_unique hcross ⟨P, Q, banks, hcP, hcQ⟩ hA)

/-- Select native pair banks covering the greatest four pure marks in the
cutter's row. Equal prices remain weak; replacement is used only for a
strictly larger unused physical good. -/
theorem exists_top_four_banks
    {v : Valuation} {f : Agent → ℝ} {L : Finset Good} {A : Agent}
    (hA : MarkedFour v f L A) :
    ∃ P Q, PaidBanks v f L A A P Q ∧ P.card = 2 ∧ Q.card = 2 ∧
      ∀ x ∈ P ∪ Q, ∀ z ∈ L \ (P ∪ Q), v A z ≤ v A x := by
  classical
  let D := Finset Good × Finset Good
  letI : Fintype D := Fintype.ofFinite D
  let E : Finset D := Finset.univ.filter (fun c =>
    PaidBanks v f L A A c.1 c.2 ∧ c.1.card = 2 ∧ c.2.card = 2)
  have he (c : D) : c ∈ E ↔
      PaidBanks v f L A A c.1 c.2 ∧ c.1.card = 2 ∧ c.2.card = 2 := by
    simp [E]
  have hEn : E.Nonempty := by
    obtain ⟨P, Q, hb, hP, hQ⟩ := hA
    exact ⟨(P, Q), (he _).mpr ⟨hb, hP, hQ⟩⟩
  obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image E
    (fun c => value v A (c.1 ∪ c.2)) hEn
  obtain ⟨hb, hP, hQ⟩ := (he c).mp hc
  have maxBank (U V : Finset Good) (hUV : PaidBanks v f L A A U V)
      (hUc : U.card = 2) (hVc : V.card = 2) :
      value v A (U ∪ V) ≤ value v A (c.1 ∪ c.2) :=
    hmax (U, V) ((he _).mpr ⟨hUV, hUc, hVc⟩)
  have replace {P Q : Finset Good}
      (hb : PaidBanks v f L A A P Q) (hPc : P.card = 2) (hQc : Q.card = 2)
      (hm : ∀ U V, PaidBanks v f L A A U V → U.card = 2 → V.card = 2 →
        value v A (U ∪ V) ≤ value v A (P ∪ Q))
      (x : Good) (hx : x ∈ P) (z : Good) (hz : z ∈ L \ (P ∪ Q)) :
      v A z ≤ v A x := by
    by_contra hprice
    have hprice' : v A x < v A z := lt_of_not_ge hprice
    have hzL := (Finset.mem_sdiff.mp hz).1
    have hzP : z ∉ P := fun hp => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union.mpr (Or.inl hp))
    have hzQ : z ∉ Q := fun hq => (Finset.mem_sdiff.mp hz).2 (Finset.mem_union.mpr (Or.inr hq))
    let P' := insert z (P.erase x)
    have hzE : z ∉ P.erase x := fun hp => hzP (Finset.mem_of_mem_erase hp)
    have hP'L : P' ⊆ L := by
      intro t ht
      rcases Finset.mem_insert.mp ht with htz | ht
      · exact htz.symm ▸ hzL
      · exact hb.1 (Finset.mem_of_mem_erase ht)
    have hP'Q : Disjoint P' Q := by
      apply Finset.disjoint_left.mpr
      intro t ht htQ
      rcases Finset.mem_insert.mp ht with htz | ht
      · exact hzQ (htz ▸ htQ)
      · exact Finset.disjoint_left.mp hb.2.2.1 (Finset.mem_of_mem_erase ht) htQ
    have hP'c : P'.card = 2 := by
      dsimp [P']
      rw [Finset.card_insert_of_notMem hzE, Finset.card_erase_of_mem hx, hPc]
    have hOld := value_erase v A x P hx
    have hNew : value v A P' = v A z + value v A (P.erase x) :=
      value_insert v A z (P.erase x) hzE
    have hP'paid : StrictPaid v f A P' := by
      have hold : f A < value v A P := hb.2.2.2.1
      dsimp [StrictPaid]
      linarith
    have hnew := hm P' Q ⟨hP'L, hb.2.1, hP'Q, hP'paid, hb.2.2.2.2⟩ hP'c hQc
    rw [threshold_value_union A hP'Q, threshold_value_union A hb.2.2.1] at hnew
    linarith
  refine ⟨c.1, c.2, hb, hP, hQ, ?_⟩
  intro x hx z hz
  rcases Finset.mem_union.mp hx with hx | hx
  · exact replace hb hP hQ maxBank x hx z hz
  · have maxSwap : ∀ U V, PaidBanks v f L A A U V → U.card = 2 → V.card = 2 →
        value v A (U ∪ V) ≤ value v A (c.2 ∪ c.1) := by
      intro U V hUV hU hV
      simpa only [Finset.union_comm] using maxBank U V hUV hU hV
    exact replace (paidBanks_swap hb) hQ hP maxSwap x hx z
      (by simpa only [Finset.union_comm] using hz)

/-- Outside pairs contained in one bank and the spare set are capped.
A strict charge would be disjoint from the other cutter's native pair. -/
theorem same4_one_bank_pair_cap
    {v : Valuation} {f : Agent → ℝ} {L P Q U : Finset Good} {A i : Agent}
    (hcross : ∀ i j S T, PaidBanks v f L i j S T →
      S.card = 2 → T.card = 2 → i = j)
    (hb : PaidBanks v f L A A P Q) (hQ : Q.card = 2)
    (hiA : i ≠ A) (hU : U ⊆ P ∪ (L \ (P ∪ Q))) (hUc : U.card = 2) :
    value v i U ≤ f i := by
  by_contra hcap
  have hUL : U ⊆ L := by
    intro z hz
    rcases Finset.mem_union.mp (hU hz) with hz | hz
    · exact hb.1 hz
    · exact (Finset.mem_sdiff.mp hz).1
  have hUQ : Disjoint U Q := by
    apply Finset.disjoint_left.mpr
    intro z hz hzQ
    rcases Finset.mem_union.mp (hU hz) with hzP | hzR
    · exact Finset.disjoint_left.mp hb.2.2.1 hzP hzQ
    · exact (Finset.mem_sdiff.mp hzR).2 (Finset.mem_union.mpr (Or.inr hzQ))
  exact hiA (hcross i A U Q
    ⟨hUL, hb.2.1, hUQ, lt_of_not_ge hcap, hb.2.2.2.2⟩ hUc hQ)

end Pro4AllShared
