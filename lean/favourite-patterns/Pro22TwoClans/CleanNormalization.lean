import Pro22TwoClans.CleanPools
import Pro22TwoClans.RowReindex

/-!
Clean-pool four-head normalization when both physical favourite clans
have paid support and the global support intersects.
This is the pinned same-route replacement: a row funding its own
complementary pair can replace the dearer missing endpoint into its
four-set, exposing an actual opposite-funded pair.
                                         
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird


/-- Each of the two physical native clans has at least one actual paid pair. -/
def BothClansPaid (v : Valuation) (x y : Good) : Prop :=
  (∃ i : Agent, (i = 0 ∨ i = 1) ∧ ∃ E : Finset Good,
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i E) ∧
  (∃ j : Agent, (j = 2 ∨ j = 3) ∧ ∃ F : Finset Good,
    NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j F)

theorem both_clans_paid_opposite_supply
    {v : Valuation} {x y : Good} (hxy : x ≠ y) (h : BothClansPaid v x y) :
    ∀ i : Agent, ∃ j : Agent, ∃ F : Finset Good,
      twoClanAnchors x y i ≠ twoClanAnchors x y j ∧
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j F := by
  obtain ⟨⟨a,ha,A,hA⟩,⟨b,hb,B,hB⟩⟩ := h
  have hpa : twoClanAnchors x y a = x := by
    rcases ha with rfl | rfl <;> rfl
  have hpb : twoClanAnchors x y b = y := by
    rcases hb with rfl | rfl <;> rfl
  intro i
  fin_cases i
  · exact ⟨b,B,by rw [hpb]; change x ≠ y; exact hxy,hB⟩
  · exact ⟨b,B,by rw [hpb]; change x ≠ y; exact hxy,hB⟩
  · exact ⟨a,A,by rw [hpa]; change y ≠ x; exact hxy.symm,hA⟩
  · exact ⟨a,A,by rw [hpa]; change y ≠ x; exact hxy.symm,hA⟩

def SupportThreeCaps (v : Valuation) (x y : Good) : Prop :=
  ∀ E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
    ∀ i (T : Finset Good), T ⊆ pureGoods x y \ E → T.card ≤ 3 →
      value v i T ≤ v i (twoClanAnchors x y i)

/-- Two distinct intersecting physical pairs have a common atom and
one distinct private atom each. -/
theorem intersecting_pair_atoms {E F : Finset Good}
    (hE : E.card = 2) (hF : F.card = 2) (hne : E ≠ F)
    (hi : ∃ c, c ∈ E ∧ c ∈ F) :
    ∃ c d z : Good, c ≠ d ∧ c ≠ z ∧ d ≠ z ∧ E = {c,d} ∧ F = {c,z} := by
  obtain ⟨c,hcE,hcF⟩ := hi
  have he : (E.erase c).card = 1 := by rw [Finset.card_erase_of_mem hcE,hE]
  have hf : (F.erase c).card = 1 := by rw [Finset.card_erase_of_mem hcF,hF]
  obtain ⟨d,hd⟩ := Finset.card_eq_one.mp he
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp hf
  have hdmem : d ∈ E.erase c := by rw [hd]; simp
  have hzmem : z ∈ F.erase c := by rw [hz]; simp
  have hcd : c ≠ d := (Finset.mem_erase.mp hdmem).1.symm
  have hcz : c ≠ z := (Finset.mem_erase.mp hzmem).1.symm
  have hEE : E = {c,d} := by
    calc
      E = insert c (E.erase c) := (Finset.insert_erase hcE).symm
      _ = {c,d} := by rw [hd]
  have hFF : F = {c,z} := by
    calc
      F = insert c (F.erase c) := (Finset.insert_erase hcF).symm
      _ = {c,z} := by rw [hz]
  have hdz : d ≠ z := by
    intro heq
    apply hne
    rw [hEE,hFF,heq]
  exact ⟨c,d,z,hcd,hcz,hdz,hEE,hFF⟩

/-- Complete any paid clean four-set under global clean-three caps.
The same-clan case is the full scalar/pair market, and the self-funded
complement case is repaired by a literal one-good replacement. -/
theorem clean_pool_paid_four_complete
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (hinter : ∀ E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
      ∀ F ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
        ∃ g, g ∈ E ∧ g ∈ F)
    (hcommon : ¬ CommonPaidEdge v x y)
    (hopposite : ∀ i : Agent, ∃ j : Agent, ∃ F : Finset Good,
      twoClanAnchors x y i ≠ twoClanAnchors x y j ∧
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j F)
    (hcap : SupportThreeCaps v x y)
    (i : Agent) (T E : Finset Good)
    (hT : T ⊆ pureGoods x y \ E) (hTc : T.card = 4)
    (hpay : v i (twoClanAnchors x y i) ≤ value v i T)
    (hE : E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y)) :
    HasCompleteEFX v := by
  classical
  have opposite (j : Agent) (F Q : Finset Good)
      (hj : NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j F)
      (hij : twoClanAnchors x y i ≠ twoClanAnchors x y j)
      (hQ : Q ⊆ pureGoods x y \ F) (hQc : Q.card = 4)
      (hQpay : v i (twoClanAnchors x y i) ≤ value v i Q) :
      HasCompleteEFX v := by
    have hFsupport : F ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y) :=
      mem_paidSupport.mpr ⟨j,hj⟩
    have hQL : Q ⊆ pureGoods x y := fun _ hg => (Finset.mem_sdiff.mp (hQ hg)).1
    have hd : Disjoint Q F := by
      apply Finset.disjoint_left.mpr
      intro g hg hgF
      exact (Finset.mem_sdiff.mp (hQ hg)).2 hgF
    have hPure : Q ∪ F ⊆ pureGoods x y := Finset.union_subset hQL hj.1
    obtain ⟨hab,hac,had,hbc,hbd,hcd⟩ := opposite_clan_roles hij
    apply complete_two_funded_banks hn hp hab hac had hbc hbd hcd Q F
      (by rw [hQc,hj.2.1]; decide) hd hQpay hj.2.2
      (native_not_in_pure (clanMate i) hPure)
      (native_not_in_pure (clanMate j) hPure)
      (by simpa only [clanMate_native] using hij)
    · intro k g hg
      exact hcap F hFsupport k (Q.erase g) ((Finset.erase_subset _ _).trans hQ)
        (by rw [Finset.card_erase_of_mem hg,hQc])
    · intro k
      exact small_bundle_head_le_favorite v hn k _ (hp k) F (by rw [hj.2.1])
  obtain ⟨j,hj⟩ := mem_paidSupport.mp hE
  by_cases hdiff : twoClanAnchors x y i ≠ twoClanAnchors x y j
  · exact opposite j E T hj hdiff hT hTc hpay
  have hsame : twoClanAnchors x y i = twoClanAnchors x y j := not_not.mp hdiff
  by_cases hij : i = j
  · subst j
    obtain ⟨k,F,hik,hF⟩ := hopposite i
    have hFs : F ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y) :=
      mem_paidSupport.mpr ⟨k,hF⟩
    have hFnative : value v i F < v i (twoClanAnchors x y i) := by
      by_contra! hpaid
      exact hcommon (common_edge_of_opposite_funders hik
        ⟨hF.1,hF.2.1,hpaid⟩ hF)
    have hEF : E ≠ F := by
      intro heq
      apply hcommon
      exact common_edge_of_opposite_funders hik (by simpa [heq] using hj) hF
    obtain ⟨c,d,z,hcd,hcz,hdz,hEE,hFF⟩ :=
      intersecting_pair_atoms hj.2.1 hF.2.1 hEF (hinter E hE F hFs)
    have hprice : v i z < v i d := by
      have hpE := hj.2.2
      rw [hEE] at hpE
      rw [hFF] at hFnative
      simp only [value,Finset.sum_pair hcd,Finset.sum_pair hcz] at hpE hFnative
      linarith
    have hcE : c ∈ E := by simp [hEE]
    have hdE : d ∈ E := by simp [hEE]
    have hcT : c ∉ T := fun hh => (Finset.mem_sdiff.mp (hT hh)).2 hcE
    have hdT : d ∉ T := fun hh => (Finset.mem_sdiff.mp (hT hh)).2 hdE
    have hdL : d ∈ pureGoods x y := hj.1 hdE
    by_cases hzT : z ∈ T
    · let Q := insert d (T.erase z)
      have hQ : Q ⊆ pureGoods x y \ F := by
        intro g hg
        rcases Finset.mem_insert.mp hg with rfl | hg
        · refine Finset.mem_sdiff.mpr ⟨hdL,?_⟩
          simp [hFF,hcd.symm,hdz]
        · have hgT := Finset.mem_of_mem_erase hg
          refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hT hgT)).1,?_⟩
          intro hgF
          rw [hFF,Finset.mem_insert,Finset.mem_singleton] at hgF
          rcases hgF with heq | heq
          · exact hcT (heq ▸ hgT)
          · exact (Finset.mem_erase.mp hg).1 heq
      have hQc : Q.card = 4 := by
        rw [Finset.card_insert_of_notMem
          (fun hh => hdT (Finset.mem_of_mem_erase hh)),
          Finset.card_erase_of_mem hzT,hTc]
      have hQpay : v i (twoClanAnchors x y i) ≤ value v i Q := by
        have ht := value_erase v i z T hzT
        rw [value_insert v i d (T.erase z)
          (fun hh => hdT (Finset.mem_of_mem_erase hh))]
        linarith
      exact opposite k F Q hF hik hQ hQc hQpay
    · have hTF : T ⊆ pureGoods x y \ F := by
        intro g hg
        refine Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hT hg)).1,?_⟩
        intro hgF
        rw [hFF,Finset.mem_insert,Finset.mem_singleton] at hgF
        rcases hgF with heq | heq
        · exact hcT (heq ▸ hg)
        · exact hzT (heq ▸ hg)
      exact opposite k F T hF hik hTF hTc hpay
  · have hmate : j = clanMate i := same_clan_mate hxy hij hsame
    have hmatePaid : NativePaidPair v (twoClanAnchors x y) (pureGoods x y)
        (clanMate i) E := hmate ▸ hj
    have hTL : T ⊆ pureGoods x y := fun _ hg => (Finset.mem_sdiff.mp (hT hg)).1
    have hd : Disjoint T E := by
      apply Finset.disjoint_left.mpr
      intro g hg hgE
      exact (Finset.mem_sdiff.mp (hT hg)).2 hgE
    apply same_clan_paid_four_pair_at hn hxy hp i T E hTL hj.1 hTc hj.2.1 hd
      hpay hmatePaid.2.2
    intro k g hg
    exact hcap E hE k (T.erase g) ((Finset.erase_subset _ _).trans hT)
      (by rw [Finset.card_erase_of_mem hg,hTc])

/-- In a surviving both-nonempty input, clean-three caps force all clean
four-caps. This statement uses no scalar-existence or completion callback. -/
theorem clean_four_caps_of_clean_three
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (hinter : ∀ E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
      ∀ F ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
        ∃ g, g ∈ E ∧ g ∈ F)
    (hcommon : ¬ CommonPaidEdge v x y)
    (hopposite : ∀ i : Agent, ∃ j : Agent, ∃ F : Finset Good,
      twoClanAnchors x y i ≠ twoClanAnchors x y j ∧
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j F)
    (hcap : SupportThreeCaps v x y) (hno : ¬ HasCompleteEFX v) :
    ∀ E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
      CleanFourCap v x y E := by
  intro E hE i T hT hc
  by_cases hsmall : T.card ≤ 3
  · exact hcap E hE i T hT hsmall
  · by_contra! hbad
    exact hno (clean_pool_paid_four_complete hn hxy hp hinter hcommon hopposite hcap
      i T E hT (by omega) hbad.le hE)

/-- Full no-paid-clean-triple sector of the zero-common triangle:
this includes the hand proof's entire minimum-funded-size-four regime. -/
theorem paid_triangle_clean_three_caps_complete
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    (hinter : ∀ E ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
      ∀ F ∈ paidSupport v (twoClanAnchors x y) (pureGoods x y),
        ∃ g, g ∈ E ∧ g ∈ F)
    (hcommon : ¬ CommonPaidEdge v x y)
    (hopposite : ∀ i : Agent, ∃ j : Agent, ∃ F : Finset Good,
      twoClanAnchors x y i ≠ twoClanAnchors x y j ∧
      NativePaidPair v (twoClanAnchors x y) (pureGoods x y) j F)
    (hcap : SupportThreeCaps v x y)
    (a b c : Good) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ pureGoods x y) (hb : b ∈ pureGoods x y) (hc : c ∈ pureGoods x y)
    (hpab : ∃ i, NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i {a,b})
    (hpac : ∃ i, NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i {a,c})
    (hpbc : ∃ i, NativePaidPair v (twoClanAnchors x y) (pureGoods x y) i {b,c}) :
    HasCompleteEFX v := by
  classical
  by_contra hno
  have hfour := clean_four_caps_of_clean_three hn hxy hp hinter hcommon hopposite hcap hno
  exact hno (paid_triangle_clean_caps_complete hn hxy hp a b c hab hac hbc ha hb hc
    hpab hpac hpbc
    (hfour {a,b} (mem_paidSupport.mpr hpab))
    (hfour {a,c} (mem_paidSupport.mpr hpac))
    (hfour {b,c} (mem_paidSupport.mpr hpbc)))

end Pro22TwoClans

