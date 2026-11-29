import Pro4AllShared.ThresholdFourCore

/-!
# Anchored scalar cut for the greatest-four-bank case

The actual remaining pads are inserted in decreasing price order, with
each current cheapest pad assigned to a lighter side. The checkpoint's
literal scalar insertion lemma includes zero-priced deletions. The intact
bank marks dominate every pad, so neither native pair is split.
                 
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem threshold_anchored_pad_scalar
    {v : Valuation} (hn : Nonnegative v) (A : Agent)
    (P Q R : Finset Good) (hPQ : Disjoint P Q)
    (base : ScalarIsEFX v A P Q)
    (hPR : Disjoint P R) (hQR : Disjoint Q R)
    (hdom : ∀ x ∈ P ∪ Q, ∀ z ∈ R, v A z ≤ v A x) :
    ∃ S T, ScalarStock (P ∪ Q ∪ R) S T ∧
      P ⊆ S ∧ Q ⊆ T ∧ S ⊆ P ∪ R ∧ T ⊆ Q ∪ R ∧
      ScalarIsEFX v A S T := by
  classical
  revert hPR hQR hdom
  refine Finset.strongInductionOn R ?_
  intro R ih hPR hQR hdom
  by_cases hRn : R.Nonempty
  · obtain ⟨z, hz, hzmin⟩ := Finset.exists_min_image R (v A) hRn
    have hPR' : Disjoint P (R.erase z) := by
      apply Finset.disjoint_left.mpr
      intro x hx hxR
      exact Finset.disjoint_left.mp hPR hx (Finset.mem_of_mem_erase hxR)
    have hQR' : Disjoint Q (R.erase z) := by
      apply Finset.disjoint_left.mpr
      intro x hx hxR
      exact Finset.disjoint_left.mp hQR hx (Finset.mem_of_mem_erase hxR)
    obtain ⟨S, T, stock, hPS, hQT, hSR, hTR, scalar⟩ :=
      ih (R.erase z) (Finset.erase_ssubset hz) hPR' hQR'
        (fun x hx t ht => hdom x hx t (Finset.mem_of_mem_erase ht))
    have hzP : z ∉ P := fun hzP => Finset.disjoint_left.mp hPR hzP hz
    have hzQ : z ∉ Q := fun hzQ => Finset.disjoint_left.mp hQR hzQ hz
    have hzS : z ∉ S := by
      intro hs
      rcases Finset.mem_union.mp (hSR hs) with hp | hr
      · exact hzP hp
      · exact (Finset.mem_erase.mp hr).1 rfl
    have hzT : z ∉ T := by
      intro ht
      rcases Finset.mem_union.mp (hTR ht) with hq | hr
      · exact hzQ hq
      · exact (Finset.mem_erase.mp hr).1 rfl
    have minS : ∀ x ∈ S, v A z ≤ v A x := by
      intro x hx
      rcases Finset.mem_union.mp (hSR hx) with hp | hr
      · exact hdom x (Finset.mem_union.mpr (Or.inl hp)) z hz
      · exact hzmin x (Finset.mem_of_mem_erase hr)
    have minT : ∀ x ∈ T, v A z ≤ v A x := by
      intro x hx
      rcases Finset.mem_union.mp (hTR hx) with hq | hr
      · exact hdom x (Finset.mem_union.mpr (Or.inr hq)) z hz
      · exact hzmin x (Finset.mem_of_mem_erase hr)
    have cover : insert z (S ∪ T) = P ∪ Q ∪ R := by
      rw [stock.union_eq]
      ext x
      by_cases hxz : x = z
      · subst x
        simp [hz]
      · simp [hxz, or_assoc]
    have liftS : S ⊆ P ∪ R := by
      intro x hx
      rcases Finset.mem_union.mp (hSR hx) with hp | hr
      · exact Finset.mem_union.mpr (Or.inl hp)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_of_mem_erase hr))
    have liftT : T ⊆ Q ∪ R := by
      intro x hx
      rcases Finset.mem_union.mp (hTR hx) with hq | hr
      · exact Finset.mem_union.mpr (Or.inl hq)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_of_mem_erase hr))
    by_cases hle : value v A S ≤ value v A T
    · have hd : Disjoint (insert z S) T := by
        apply Finset.disjoint_left.mpr
        intro x hx ht
        rcases Finset.mem_insert.mp hx with hxz | hs
        · exact hzT (hxz ▸ ht)
        · exact Finset.disjoint_left.mp stock.disjoint hs ht
      have hu : insert z S ∪ T = P ∪ Q ∪ R := by
        calc
          insert z S ∪ T = insert z (S ∪ T) := by ext x; simp [or_assoc]
          _ = P ∪ Q ∪ R := cover
      refine ⟨insert z S, T, ⟨hd, hu⟩,
        (fun x hx => Finset.mem_insert_of_mem (hPS hx)), hQT, ?_, liftT, ?_⟩
      · intro x hx
        rcases Finset.mem_insert.mp hx with hxz | hx
        · exact Finset.mem_union.mpr (Or.inr (hxz.symm ▸ hz))
        · exact liftS hx
      · exact scalarEFX_insert_cheapest v hn A S T z hzS minS hle scalar
    · have hd : Disjoint S (insert z T) := by
        apply Finset.disjoint_left.mpr
        intro x hs hx
        rcases Finset.mem_insert.mp hx with hxz | ht
        · exact hzS (hxz ▸ hs)
        · exact Finset.disjoint_left.mp stock.disjoint hs ht
      have hu : S ∪ insert z T = P ∪ Q ∪ R := by
        calc
          S ∪ insert z T = insert z (S ∪ T) := by ext x; simp [or_assoc, or_comm, or_left_comm]
          _ = P ∪ Q ∪ R := cover
      have scalar' : ScalarIsEFX v A (insert z T) S :=
        scalarEFX_insert_cheapest v hn A T S z hzT minT (le_of_not_ge hle) scalar.symm
      refine ⟨S, insert z T, ⟨hd, hu⟩, hPS,
        (fun x hx => Finset.mem_insert_of_mem (hQT hx)), liftS, ?_, scalar'.symm⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with hxz | hx
      · exact Finset.mem_union.mpr (Or.inr (hxz.symm ▸ hz))
      · exact liftT hx
  · have hR : R = ∅ := Finset.not_nonempty_iff_eq_empty.mp hRn
    refine ⟨P, Q, ⟨hPQ, by simp [hR]⟩, ?_, ?_, ?_, ?_, base⟩ <;>
      intro x hx <;> simpa [hR] using hx

theorem top_four_native_scalar
    {v : Valuation} {e h : Good} {o A : Agent} {f : Agent → ℝ}
    (ctx : AsymmetricContext v e h o f)
    {P Q : Finset Good}
    (hb : PaidBanks v f (thresholdResidue e h) A A P Q)
    (hP : P.card = 2) (hQ : Q.card = 2)
    (hdom : ∀ x ∈ P ∪ Q, ∀ z ∈ thresholdResidue e h \ (P ∪ Q), v A z ≤ v A x) :
    ∃ S T, ScalarStock (thresholdResidue e h) S T ∧
      P ⊆ S ∧ Q ⊆ T ∧
      S ⊆ P ∪ (thresholdResidue e h \ (P ∪ Q)) ∧
      T ⊆ Q ∪ (thresholdResidue e h \ (P ∪ Q)) ∧
      ScalarIsEFX v A S T := by
  let R := thresholdResidue e h \ (P ∪ Q)
  have hPR : Disjoint P R := by
    apply Finset.disjoint_left.mpr
    intro x hp hr
    exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_union.mpr (Or.inl hp))
  have hQR : Disjoint Q R := by
    apply Finset.disjoint_left.mpr
    intro x hq hr
    exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_union.mpr (Or.inr hq))
  have heP : e ∉ P := fun hp => ((mem_thresholdResidue e h e).mp (hb.1 hp)).1 rfl
  have heQ : e ∉ Q := fun hq => ((mem_thresholdResidue e h e).mp (hb.2.1 hq)).1 rfl
  have base : ScalarIsEFX v A P Q := by
    constructor
    · intro x hx
      exact (threshold_small_head ctx A P heP (by omega) x hx).trans
        (show f A < value v A Q from hb.2.2.2.2).le
    · intro x hx
      exact (threshold_small_head ctx A Q heQ (by omega) x hx).trans
        (show f A < value v A P from hb.2.2.2.1).le
  have union_eq : P ∪ Q ∪ R = thresholdResidue e h := by
    ext x
    have hPL : x ∈ P → x ∈ thresholdResidue e h := fun hp => hb.1 hp
    have hQL : x ∈ Q → x ∈ thresholdResidue e h := fun hq => hb.2.1 hq
    by_cases hp : x ∈ P
    · simp [hp, hPL hp, R]
    by_cases hq : x ∈ Q
    · simp [hq, hQL hq, R]
    · simp [hp, hq, R]
  obtain ⟨S, T, stock, hPS, hQT, hSR, hTR, scalar⟩ :=
    threshold_anchored_pad_scalar ctx.nonnegative A P Q R hb.2.2.1 base hPR hQR hdom
  exact ⟨S, T, ⟨stock.disjoint, stock.union_eq.trans union_eq⟩,
    hPS, hQT, hSR, hTR, scalar⟩

end Pro4AllShared
