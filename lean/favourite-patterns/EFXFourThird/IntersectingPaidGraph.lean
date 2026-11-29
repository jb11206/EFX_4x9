import EFXFourThird.BothUncappedRouter

/-! Physical star/triangle geometry of the intersecting paid graph in the
exact two-clan and all-shared proof branches. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

private theorem pair_eq_of_mem {A : Finset Good} (hA : A.card = 2)
    {a b : Good} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    A = {a,b} := by
  symm
  apply Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr ⟨ha,Finset.singleton_subset_iff.mpr hb⟩)
  simp [hA,Finset.card_insert_of_notMem,hab]

/-- A nonempty pairwise-intersecting physical pair family is a star or the
three physical edges of a single triangle; no price tie is an extra vertex. -/
theorem intersecting_paid_pairs_star_or_triangle
    (F : Finset (Finset Good)) (hF : F.Nonempty)
    (hpair : ∀ A ∈ F, A.card = 2)
    (hinter : ∀ A ∈ F, ∀ B ∈ F, ∃ t, t ∈ A ∧ t ∈ B) :
    (∃ a : Good, ∀ A ∈ F, a ∈ A) ∨
      ∃ a b c : Good, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        F = ({({a,b} : Finset Good),{b,c},{a,c}} : Finset (Finset Good)) := by
  classical
  by_cases hs : ∃ a : Good, ∀ A ∈ F, a ∈ A
  · exact Or.inl hs
  right
  have misses (a : Good) : ∃ A ∈ F, a ∉ A := by
    by_contra! h
    exact hs ⟨a,h⟩
  obtain ⟨A,hA⟩ := hF
  obtain ⟨a,b,hab,hAB⟩ := Finset.card_eq_two.mp (hpair A hA)
  have habF : ({a,b} : Finset Good) ∈ F := hAB ▸ hA
  obtain ⟨B,hB,hBnoA⟩ := misses a
  have bB : b ∈ B := by
    obtain ⟨t,ht1,ht2⟩ := hinter {a,b} habF B hB
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht1
    rcases ht1 with he | he
    · exact False.elim (hBnoA (he ▸ ht2))
    · exact he ▸ ht2
  have hrem : (B.erase b).card = 1 := by rw [Finset.card_erase_of_mem bB,hpair B hB]
  obtain ⟨c,hc⟩ := Finset.card_eq_one.mp hrem
  have hcM : c ∈ B.erase b := by simp [hc]
  have hbc : b ≠ c := (Finset.mem_erase.mp hcM).1.symm
  have hac : a ≠ c := fun he => hBnoA (he.symm ▸ Finset.mem_of_mem_erase hcM)
  have hBC : B = {b,c} := pair_eq_of_mem (hpair B hB) bB (Finset.mem_of_mem_erase hcM) hbc
  have hbcF : ({b,c} : Finset Good) ∈ F := hBC ▸ hB
  have forceOther (x y : Good) (hFxy : ({x,y} : Finset Good) ∈ F)
      (K : Finset Good) (hK : K ∈ F) (hx : x ∉ K) : y ∈ K := by
    obtain ⟨t,ht,hK'⟩ := hinter {x,y} hFxy K hK
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with he | he
    · exact False.elim (hx (he ▸ hK'))
    · exact he ▸ hK'
  have flipped {x y : Good} (h : ({x,y} : Finset Good) ∈ F) : ({y,x} : Finset Good) ∈ F := by
    convert h using 1
    ext t
    simp [or_comm]
  obtain ⟨C,hC,hCnoB⟩ := misses b
  have aC := forceOther b a (flipped habF) C hC hCnoB
  have cC := forceOther b c hbcF C hC hCnoB
  have hAC : C = {a,c} := pair_eq_of_mem (hpair C hC) aC cC hac
  have hacF : ({a,c} : Finset Good) ∈ F := hAC ▸ hC
  refine ⟨a,b,c,hab,hac,hbc,?_⟩
  ext K
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro hK
    by_cases ka : a ∈ K
    · by_cases kb : b ∈ K
      · exact Or.inl (pair_eq_of_mem (hpair K hK) ka kb hab)
      · exact Or.inr (Or.inr (pair_eq_of_mem (hpair K hK) ka (forceOther b c hbcF K hK kb) hac))
    · have kb := forceOther a b habF K hK ka
      have kc := forceOther a c hacF K hK ka
      exact Or.inr (Or.inl (pair_eq_of_mem (hpair K hK) kb kc hbc))
  · intro hK
    rcases hK with h | h | h
    · rw [h]; exact habF
    · rw [h]; exact hbcF
    · rw [h]; exact hacF

def NativePaidPair (v : Valuation) (p : Agent → Good)
    (L : Finset Good) (i : Agent) (A : Finset Good) : Prop :=
  A ⊆ L ∧ A.card = 2 ∧ v i (p i) ≤ value v i A

def OwnInternalMatching (v : Valuation) (p : Agent → Good)
    (L : Finset Good) (i : Agent) : Prop :=
  ∃ A B : Finset Good, NativePaidPair v p L i A ∧
    NativePaidPair v p L i B ∧ Disjoint A B

/-- Once no two distinct rows can staff disjoint paid pairs, at most one
row has an internal disjoint matching. Its two packets and a hypothetical
second matching would be different exact physical partitions of four labels. -/
theorem sole_internal_matching_row
    (v : Valuation) (p : Agent → Good) (L : Finset Good)
    (noCross : ∀ i j : Agent, i ≠ j → ∀ A B : Finset Good,
      NativePaidPair v p L i A → NativePaidPair v p L j B → ¬ Disjoint A B)
    {i j : Agent} (hij : i ≠ j) (hi : OwnInternalMatching v p L i) :
    ¬ OwnInternalMatching v p L j := by
  intro hj
  obtain ⟨A,B,hA,hB,hd⟩ := hi
  obtain ⟨C,D,hC,hD,he⟩ := hj
  have covered (T : Finset Good) (hT : NativePaidPair v p L j T) : T ⊆ A ∪ B := by
    obtain ⟨a,ha,ht⟩ := Finset.not_disjoint_iff.mp (noCross i j hij A T hA hT)
    obtain ⟨b,hb,hu⟩ := Finset.not_disjoint_iff.mp (noCross i j hij B T hB hT)
    have hab : a ≠ b := fun he => Finset.disjoint_left.mp hd ha (he.symm ▸ hb)
    have hb' := pair_eq_of_mem hT.2.1 ht hu hab
    rw [hb']
    exact Finset.insert_subset_iff.mpr
      ⟨Finset.mem_union_left _ ha,Finset.singleton_subset_iff.mpr (Finset.mem_union_right _ hb)⟩
  have heq : C ∪ D = A ∪ B := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset (covered C hC) (covered D hD))
    rw [Finset.card_union_of_disjoint he,Finset.card_union_of_disjoint hd,
      hA.2.1,hB.2.1,hC.2.1,hD.2.1]
  have underA : value v j A < v j (p j) := by
    by_contra! h
    exact (noCross i j hij B A hB ⟨hA.1,hA.2.1,h⟩) hd.symm
  have underB : value v j B < v j (p j) := by
    by_contra! h
    exact (noCross i j hij A B hA ⟨hB.1,hB.2.1,h⟩) hd
  have hsum : value v j C + value v j D = value v j A + value v j B := by
    have stock := congrArg (value v j) heq
    simpa only [value,Finset.sum_union he,Finset.sum_union hd] using stock
  linarith [hC.2.2,hD.2.2]

end EFXFourThird
