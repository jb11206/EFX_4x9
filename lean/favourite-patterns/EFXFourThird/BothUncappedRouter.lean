import EFXFourThird.SharedPureAtom

/-! Physical pad selection in the both-detached-uncapped router of
three-anchors-all-2plus1plus1-complete.md. The padded theorem and the
remaining common-native theorem are not proved in this file. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

structure TopTwo (v : Valuation) (i : Agent) (L : Finset Good)
    (a b : Good) : Prop where
  a_mem : a ∈ L
  b_mem : b ∈ L
  distinct : a ≠ b
  first : ∀ t ∈ L, v i t ≤ v i a
  second : ∀ t ∈ L.erase a, v i t ≤ v i b

theorem exists_top_two
    (v : Valuation) (i : Agent) (L : Finset Good) (hL : 2 ≤ L.card) :
    ∃ a b, TopTwo v i L a b := by
  classical
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image L (v i) (Finset.card_pos.mp (by omega))
  have hrest : (L.erase a).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem ha]; omega)
  obtain ⟨b,hb,hnext⟩ := Finset.exists_max_image (L.erase a) (v i) hrest
  exact ⟨a,b,ha,Finset.mem_of_mem_erase hb,(Finset.mem_erase.mp hb).1.symm,hmax,hnext⟩

theorem TopTwo.value_maximal
    {v : Valuation} {i : Agent} {L T : Finset Good} {a b : Good}
    (h : TopTwo v i L a b) (hT : T ⊆ L) (hTc : T.card = 2) :
    value v i T ≤ value v i ({a,b} : Finset Good) := by
  classical
  rw [value_physical_pair v i h.distinct]
  by_cases ha : a ∈ T
  · have hcard : (T.erase a).card = 1 := by rw [Finset.card_erase_of_mem ha,hTc]
    obtain ⟨c,hc⟩ := Finset.card_eq_one.mp hcard
    have hcm : c ∈ T.erase a := by simp [hc]
    have hcle : v i c ≤ v i b := h.second c (Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp hcm).1,hT (Finset.mem_of_mem_erase hcm)⟩)
    have hv := value_erase v i a T ha
    rw [hc] at hv
    rw [show value v i ({c} : Finset Good) = v i c by simp [value]] at hv
    linarith
  · exact two_atom_budgets i T hTc _ _ (fun t ht => h.first t (hT ht))
      (fun t ht => h.second t (Finset.mem_erase.mpr ⟨fun he => ha (he ▸ ht),hT ht⟩))

theorem TopTwo.pair_size
    {v : Valuation} {i : Agent} {L : Finset Good} {a b : Good}
    (h : TopTwo v i L a b) : ({a,b} : Finset Good).card = 2 := by
  simp [Finset.card_insert_of_notMem,h.distinct]

theorem TopTwo.pair_subset
    {v : Valuation} {i : Agent} {L : Finset Good} {a b : Good}
    (h : TopTwo v i L a b) : ({a,b} : Finset Good) ⊆ L :=
  Finset.insert_subset_iff.mpr ⟨h.a_mem,Finset.singleton_subset_iff.mpr h.b_mem⟩

structure PaddedNative (v : Valuation) (L : Finset Good) (y z r : Good)
    (P : Finset Good) : Prop where
  pad_mem : r ∈ L
  pair_sub : P ⊆ L.erase r
  pair_size : P.card = 2
  c_paid : v 2 y ≤ value v 2 P
  c_greatest_pair : ∀ T : Finset Good, T ⊆ L.erase r → T.card = 2 → value v 2 T ≤ value v 2 P
  d_two_head : ∀ T : Finset Good, T ⊆ L.erase r → T.card = 2 → value v 3 T ≤ v 3 z + v 3 r
  d_atom_head : ∀ t ∈ L \ insert r P, v 3 t ≤ v 3 r

structure CommonNativeLarge (v : Valuation) (L : Finset Good) (y z d e : Good) : Prop where
  d_top : TopTwo v 3 L d e
  c_paid : v 2 y ≤ value v 2 ({d,e} : Finset Good)
  c_unique : ∀ T : Finset Good, T ⊆ L → T.card = 2 →
    v 2 y ≤ value v 2 T → T = {d,e}
  d_above : v 3 z < value v 3 ({d,e} : Finset Good)
  d_large : ∀ t ∈ L \ ({d,e} : Finset Good),
    v 3 z + v 3 t < value v 3 ({d,e} : Finset Good)

/-- Faithful physical routing: D's first/second paid-pair avoidance permits
a pad, or the C-paid pair is uniquely the D-top pair. In the latter case
compare the real D surplus to a physical greatest outside atom. -/
theorem three_anchors_both_uncapped_pad_or_large
    (v : Valuation) (L : Finset Good) (hL : L.card = 6) (y z : Good)
    (hz : Favorite v 3 z)
    (hc : ∃ T : Finset Good, T ⊆ L ∧ T.card = 2 ∧ v 2 y < value v 2 T)
    (hd : ∃ T : Finset Good, T ⊆ L ∧ T.card = 2 ∧ v 3 z < value v 3 T) :
    (∃ r P, PaddedNative v L y z r P) ∨
      ∃ d e, CommonNativeLarge v L y z d e := by
  classical
  obtain ⟨d,e,htop⟩ := exists_top_two v 3 L (by omega)
  let Paid (T : Finset Good) : Prop := T ⊆ L ∧ T.card = 2 ∧ v 2 y ≤ value v 2 T
  have extend (r : Good) (hr : r ∈ L) (T : Finset Good) (ht : Paid T) (hn : r ∉ T) :
      ∃ P : Finset Good, P ⊆ L.erase r ∧ P.card = 2 ∧ v 2 y ≤ value v 2 P ∧
        ∀ K : Finset Good, K ⊆ L.erase r → K.card = 2 → value v 2 K ≤ value v 2 P := by
    have hc : (L.erase r).card = 5 := by rw [Finset.card_erase_of_mem hr,hL]
    have hTe : T ⊆ L.erase r := by
      intro a ha
      exact Finset.mem_erase.mpr ⟨fun h => hn (h ▸ ha),ht.1 ha⟩
    obtain ⟨a,b,hP⟩ := exists_top_two v 2 (L.erase r) (by omega)
    exact ⟨{a,b},hP.pair_subset,hP.pair_size,
      ht.2.2.trans (hP.value_maximal hTe ht.2.1),fun K hK hc => hP.value_maximal hK hc⟩
  by_cases hfirst : ∃ T : Finset Good, Paid T ∧ d ∉ T
  · left
    obtain ⟨T,hT,hno⟩ := hfirst
    obtain ⟨P,hP,hPc,hpay,hmax⟩ := extend d htop.a_mem T hT hno
    refine ⟨d,P,htop.a_mem,hP,hPc,hpay,hmax,?_,?_⟩
    · intro K hK hKc
      exact two_atom_budgets 3 K hKc _ _ (fun t _ => hz t)
        (fun t ht => htop.first t (Finset.mem_of_mem_erase (hK ht)))
    · intro t ht
      exact htop.first t (Finset.mem_sdiff.mp ht).1
  have hContainsD (T : Finset Good) (hT : Paid T) : d ∈ T := by
    by_contra h
    exact hfirst ⟨T,hT,h⟩
  by_cases hsecond : ∃ T : Finset Good, Paid T ∧ e ∉ T
  · left
    obtain ⟨T,hT,hno⟩ := hsecond
    obtain ⟨P,hP,hPc,hpay,hmax⟩ := extend e htop.b_mem T hT hno
    have hdm : d ∈ P := hContainsD P ⟨hP.trans (Finset.erase_subset _ _),hPc,hpay⟩
    refine ⟨e,P,htop.b_mem,hP,hPc,hpay,hmax,?_,?_⟩
    · intro K hK hKc
      have hKtop := htop.value_maximal (hK.trans (Finset.erase_subset _ _)) hKc
      rw [value_physical_pair v 3 htop.distinct] at hKtop
      linarith [hz d]
    · intro t ht
      obtain ⟨htL,hto⟩ := Finset.mem_sdiff.mp ht
      have htd : t ≠ d := fun he => hto (Finset.mem_insert_of_mem (he.symm ▸ hdm))
      exact htop.second t (Finset.mem_erase.mpr ⟨htd,htL⟩)
  let P : Finset Good := {d,e}
  have hUnique (T : Finset Good) (hT : Paid T) : T = P := by
    have he : e ∈ T := by by_contra h; exact hsecond ⟨T,hT,h⟩
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
      ⟨hContainsD T hT,Finset.singleton_subset_iff.mpr he⟩)
    rw [hT.2.1,htop.pair_size]
  obtain ⟨TC,hTC,hTCc,hTCp⟩ := hc
  obtain ⟨TD,hTD,hTDc,hTDp⟩ := hd
  have hCpay : v 2 y ≤ value v 2 P := by
    have ht := hUnique TC ⟨hTC,hTCc,hTCp.le⟩
    exact ht ▸ hTCp.le
  have hDpay : v 3 z < value v 3 P := hTDp.trans_le (htop.value_maximal hTD hTDc)
  let S := L \ P
  have hcS : S.card = 4 := by
    rw [Finset.card_sdiff_of_subset htop.pair_subset,hL,htop.pair_size]
  obtain ⟨r,hr,hmax⟩ := Finset.exists_max_image S (v 3) (Finset.card_pos.mp (by omega))
  by_cases hPrice : value v 3 P ≤ v 3 z + v 3 r
  · left
    obtain ⟨hrL,hrP⟩ := Finset.mem_sdiff.mp hr
    have hPE : P ⊆ L.erase r := by
      intro a ha
      exact Finset.mem_erase.mpr ⟨fun h => hrP (h ▸ ha),htop.pair_subset ha⟩
    refine ⟨r,P,hrL,hPE,htop.pair_size,hCpay,?_,?_,?_⟩
    · intro T hT hTc
      by_cases hp : v 2 y ≤ value v 2 T
      · have hEq := hUnique T ⟨hT.trans (Finset.erase_subset _ _),hTc,hp⟩
        rw [hEq]
      · exact (le_of_not_ge hp).trans hCpay
    · intro T hT hTc
      exact (htop.value_maximal (hT.trans (Finset.erase_subset _ _)) hTc).trans hPrice
    · intro t ht
      obtain ⟨htL,htn⟩ := Finset.mem_sdiff.mp ht
      exact hmax _ (Finset.mem_sdiff.mpr ⟨htL,fun h => htn (Finset.mem_insert_of_mem h)⟩)
  · right
    refine ⟨d,e,htop,hCpay,fun T hs hc hv => hUnique T ⟨hs,hc,hv⟩,hDpay,?_⟩
    intro t ht
    linarith [hmax t ht]

end EFXFourThird
