import EFXFourThird.WeakBCutWidths

/-! The exhaustive physical second/third-pad split of the weak-B
low-five, with exact remaining y-quartet or mandatory-native record. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

def BStrictTripleAway (v : Valuation) (x y z p : Good) : Prop :=
  ∃ H : Finset Good, H ⊆ (threeTails x y z).erase p ∧ H.card = 3 ∧ v 1 y < value v 1 H

theorem no_B_strict_triple_away_caps_smaller
    {v : Valuation} {x y z p : Good} (ctx : OrientedThreeAnchors v x y z)
    (pL : p ∈ threeTails x y z)
    (no : ¬ BStrictTripleAway v x y z p)
    (T : Finset Good) (ts : T ⊆ (threeTails x y z).erase p)
    (tc : T.card ≤ 3) : value v 1 T ≤ v 1 y := by
  by_contra! h
  have fc : ((threeTails x y z).erase p).card = 5 := by
    rw [Finset.card_erase_of_mem pL,threeTails_card x y z ctx.xy ctx.xz ctx.yz]
  obtain ⟨Q,tq,qs,qc⟩ := Finset.exists_subsuperset_card_eq ts tc (by omega)
  exact no ⟨Q,qs,qc,h.trans_le (value_subset_monotone ctx.nonnegative 1 tq)⟩

theorem B_paid_requires_low_five_omitted
    {v : Valuation} {x y z r : Good} (ctx : OrientedThreeAnchors v x y z)
    (H : Finset Good) (hs : H ⊆ threeTails x y z) (hp : v 1 y < value v 1 H)
    (cap : ∀ Q : Finset Good, Q ⊆ (threeTails x y z).erase r →
      Q.card ≤ H.card → value v 1 Q ≤ v 1 y) : r ∈ H := by
  by_contra ho
  exact (not_lt_of_ge (cap H (fun g hg => Finset.mem_erase.mpr ⟨fun he => ho (he ▸ hg),hs hg⟩) le_rfl) hp)

theorem weak_cut_tail_avoids_mark
    {v : Valuation} {x y z p : Good} {M P K : Finset Good}
    (cut : WeakBProtectedCut v x y z p M P K)
    {a : Good} (h : a ∈ M) : a ∉ K :=
  fun ha => Finset.disjoint_left.mp cut.stock.disjoint (cut.markers h) (Finset.mem_insert_of_mem ha)

structure WeakBQuartetResidue
    (v : Valuation) (x y z p : Good) (M P K : Finset Good) : Prop where
  old : LowerCapYQuartet v x y z p P K
  markers : M ⊆ P
  dCheap : ∀ r ∈ K, v 3 r ≤ v 3 p

set_option maxHeartbeats 3500000 in
theorem weak_B_native_rank_router
    {v : Valuation} {x y z q : Good} (ctx : OrientedThreeAnchors v x y z)
    (dCap : NativePurePairCap v 3 z (threeTails x y z))
    (front : LowerCapUnfinished v x y z q)
    (strict : ∃ H : Finset Good, H ⊆ threeTails x y z ∧ H.card = 3 ∧ v 1 y < value v 1 H) :
    HasCompleteEFX v ∨
      ∃ m n : Good,
        m ∈ (threeTails x y z).erase q ∧ n ∈ ((threeTails x y z).erase q).erase m ∧
        (∀ a ∈ (threeTails x y z).erase q, v 3 a ≤ v 3 m) ∧
        (∀ a ∈ ((threeTails x y z).erase q).erase m, v 3 a ≤ v 3 n) ∧
        LowerCapLegalPad v x y z m ∧ LowerCapLegalPad v x y z n ∧
        ((∃ P K : Finset Good, WeakBQuartetResidue v x y z m {q} P K) ∨
          (¬ BStrictTripleAway v x y z m ∧
            ((∃ P K : Finset Good, WeakBQuartetResidue v x y z n {q,m} P K) ∨
             (¬ BStrictTripleAway v x y z n ∧ v 1 y < value v 1 ({q,m,n} : Finset Good))))) := by
  let L := threeTails x y z
  obtain ⟨m,n,hm,hn,mMax,nMax,ml,nl⟩ := lower_cap_legal_second_and_third ctx dCap front.qPure
  have mL := Finset.mem_of_mem_erase hm
  have nL := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hn)
  have nqm := (Finset.mem_erase.mp hm).1.symm
  have nqn := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hn)).1.symm
  have nmn := (Finset.mem_erase.mp hn).1.symm
  have sz : value v 1 (L.erase q) < v 1 y :=
    front.low.2.2.2.1.trans_le (max_le ctx.anchor_order (ctx.pure_ceiling q front.qPure))
  have qM (H : Finset Good) (hs : H ⊆ L) (paid : v 1 y < value v 1 H) : q ∈ H :=
    B_paid_requires_low_five_omitted ctx H hs paid
      (fun T tS _ => (value_subset_monotone ctx.nonnegative 1 tS).trans sz.le)
  by_cases second : BStrictTripleAway v x y z m
  · obtain ⟨H,hF,hc,hPay⟩ := second
    have qs := qM H (hF.trans (Finset.erase_subset _ _)) hPay
    have screen (g : Good) (hg : g ∈ ({q} : Finset Good)) (gn : g ≠ q) :
        ∀ W : Finset Good, W ⊆ (L.erase g) → W.card ≤ 3 → value v 1 W ≤ v 1 y :=
      (gn (Finset.mem_singleton.mp hg)).elim
    obtain ⟨P,K,cut⟩ := weak_B_protected_y_cut ctx mL {q} (Finset.mem_singleton_self _)
      sz screen H hF hc (Finset.singleton_subset_iff.mpr qs) hPay.le
    have lowK : ∀ r ∈ K, v 3 r ≤ v 3 m := by
      intro r hr
      have notq : r ≠ q := fun eq => weak_cut_tail_avoids_mark cut (Finset.mem_singleton_self q) (eq ▸ hr)
      exact mMax r (Finset.mem_erase.mpr ⟨notq,Finset.mem_of_mem_erase (cut.kTail hr)⟩)
    rcases weak_B_protected_small_y_widths ctx mL dCap ml.pays cut lowK with h | h
    · exact Or.inl h
    · exact Or.inr ⟨m,n,hm,hn,mMax,nMax,ml,nl,Or.inl ⟨P,K,h,cut.markers,lowK⟩⟩
  have capm (H : Finset Good) (hs : H ⊆ L) (hc : H.card = 3) (paid : v 1 y < value v 1 H) : m ∈ H :=
    B_paid_requires_low_five_omitted ctx H hs paid (fun W ws wc =>
      no_B_strict_triple_away_caps_smaller ctx mL second W ws (wc.trans hc.le))
  by_cases third : BStrictTripleAway v x y z n
  · obtain ⟨H,hF,hc,hPay⟩ := third
    have hl := hF.trans (Finset.erase_subset _ _)
    have qs := qM H hl hPay
    have ms := capm H hl hc hPay
    have screen (g : Good) (hg : g ∈ ({q,m} : Finset Good)) (gn : g ≠ q) :
        ∀ W : Finset Good, W ⊆ (L.erase g) → W.card ≤ 3 → value v 1 W ≤ v 1 y := by
      have he := (Finset.mem_insert.mp hg).resolve_left gn
      rw [Finset.mem_singleton.mp he]
      exact no_B_strict_triple_away_caps_smaller ctx mL second
    have hs : ({q,m} : Finset Good) ⊆ H := Finset.insert_subset qs (Finset.singleton_subset_iff.mpr ms)
    obtain ⟨P,K,cut⟩ := weak_B_protected_y_cut ctx nL {q,m} (Finset.mem_insert_self _ _)
      sz screen H hF hc hs hPay.le
    have lowK : ∀ r ∈ K, v 3 r ≤ v 3 n := by
      intro r hr
      have notq : r ≠ q := fun eq => weak_cut_tail_avoids_mark cut (Finset.mem_insert_self _ _) (eq ▸ hr)
      have notm : r ≠ m := fun eq => weak_cut_tail_avoids_mark cut
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) (eq ▸ hr)
      exact nMax r (Finset.mem_erase.mpr ⟨notm,Finset.mem_erase.mpr ⟨notq,Finset.mem_of_mem_erase (cut.kTail hr)⟩⟩)
    rcases weak_B_protected_small_y_widths ctx nL dCap nl.pays cut lowK with h | h
    · exact Or.inl h
    · exact Or.inr ⟨m,n,hm,hn,mMax,nMax,ml,nl,Or.inr ⟨second,Or.inl ⟨P,K,h,cut.markers,lowK⟩⟩⟩
  obtain ⟨H,hL,hc,hp⟩ := strict
  have qs := qM H hL hp
  have ms := capm H hL hc hp
  have ns := B_paid_requires_low_five_omitted ctx H hL hp (fun W ws wc =>
    no_B_strict_triple_away_caps_smaller ctx nL third W ws (wc.trans hc.le))
  have same : ({q,m,n} : Finset Good) = H :=
    Finset.eq_of_subset_of_card_le (Finset.insert_subset qs (Finset.insert_subset ms
      (Finset.singleton_subset_iff.mpr ns))) (by simp [Finset.card_insert_of_notMem,nqm,nqn,nmn,hc])
  refine Or.inr ⟨m,n,hm,hn,mMax,nMax,ml,nl,Or.inr ⟨second,Or.inr ⟨third,?_⟩⟩⟩
  rwa [same]

end EFXFourThird
