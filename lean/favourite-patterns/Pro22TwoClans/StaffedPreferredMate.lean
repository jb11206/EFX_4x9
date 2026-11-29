import Pro22TwoClans.StaffedSetup

/-!
The literal preferred-mate staffed markets in the pinned two-low route.
No claim of the full staffed sector is made by a partial endpoint here.
                                                
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

/-- Entire distinct-top branch of the two-low preferred-mate hand proof.
The three physical exterior labels are placed in E+t, F+r, and x+s;
all three whole-chooser outcomes are proved, without a Y-order premise. -/
theorem staffed_preferred_mate_distinct_tops
    {v : Valuation} (hn : Nonnegative v) {x y : Good} (hxy : x ≠ y)
    (hp : ∀ i, Favorite v i (twoClanAnchors x y i))
    {E F : Finset Good}
    (h : ParetoStaffedBanks v (twoClanAnchors x y) (pureGoods x y) 0 1 E F)
    (hmate : value v 0 E < value v 0 F)
    (t s : Good) (ht : t ∈ bankExterior x y E F) (hs : s ∈ bankExterior x y E F)
    (hts : t ≠ s)
    (htop : ∀ u ∈ bankExterior x y E F, v 0 u ≤ v 0 t)
    (hstop : ∀ u ∈ bankExterior x y E F, v 1 u ≤ v 1 s)
    (hcoveted : value v 0 F ≤ v 0 x + v 0 t)
    (hlow : value v 1 F ≤ v 1 x + v 1 s) : HasCompleteEFX v := by
  classical
  by_contra hno
  have hE := h.1
  have hF := h.2.1
  have hd := h.2.2.1
  let O := bankExterior x y E F
  have hOc : O.card = 3 := staffed_exterior_card hxy hE.1 hF.1 hE.2.1 hF.2.1 hd
  have htsO : ({t,s} : Finset Good) ⊆ O :=
    Finset.insert_subset_iff.mpr ⟨ht,Finset.singleton_subset_iff.mpr hs⟩
  have hRcard : (O \ {t,s}).card = 1 := by
    rw [Finset.card_sdiff_of_subset htsO,hOc]
    simp [Finset.card_insert_of_notMem,hts]
  obtain ⟨r,hrSet⟩ := Finset.card_eq_one.mp hRcard
  have hrR : r ∈ O \ {t,s} := by rw [hrSet]; simp
  have hr : r ∈ O := (Finset.mem_sdiff.mp hrR).1
  have hrt : r ≠ t := fun he => (Finset.mem_sdiff.mp hrR).2 (by simp [he])
  have hrs : r ≠ s := fun he => (Finset.mem_sdiff.mp hrR).2 (by simp [he])
  have hOeq : O = {t,s,r} := by
    ext g
    by_cases hgt : g = t
    · subst g
      change t ∈ O at ht
      simp [ht]
    by_cases hgs : g = s
    · subst g
      change s ∈ O at hs
      simp [hs]
    have he : g ∈ O ↔ g = r := by
      have hm : g ∈ O ↔ g ∈ O \ {t,s} := by simp [hgt,hgs]
      simpa [hrSet] using hm
    simp [hgt,hgs,he]
  have hOS : O ⊆ pureGoods x y := fun _ hh => (Finset.mem_sdiff.mp hh).1
  have hxO : x ∉ O := fun hh => (mem_pureGoods.mp (hOS hh)).1 rfl
  have htx : t ≠ x := (mem_pureGoods.mp (hOS ht)).1
  have hsx : s ≠ x := (mem_pureGoods.mp (hOS hs)).1
  have hrx : r ≠ x := (mem_pureGoods.mp (hOS hr)).1
  have outsideE (a : Good) (ha : a ∈ O) : a ∉ E :=
    fun hh => (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_left F hh)
  have outsideF (a : Good) (ha : a ∈ O) : a ∉ F :=
    fun hh => (Finset.mem_sdiff.mp ha).2 (Finset.mem_union_right E hh)
  let P := insert t E
  let Q := insert r F
  let N : Finset Good := {x,s}
  have pvalue (i : Agent) : value v i P = v i t + value v i E :=
    value_insert v i t E (outsideE t ht)
  have qvalue (i : Agent) : value v i Q = v i r + value v i F :=
    value_insert v i r F (outsideF r hr)
  have nvalue (i : Agent) : value v i N = v i x + v i s := by simp [N,value,hsx.symm]
  have hp0 : Favorite v 0 x := hp 0
  have hp1 : Favorite v 1 x := hp 1
  have hp3 : Favorite v 3 y := hp 3
  have hEP : value v 0 E ≤ value v 0 P := by rw [pvalue]; linarith [hn 0 t]
  have hFQ0 : value v 0 F ≤ value v 0 Q := by rw [qvalue]; linarith [hn 0 r]
  have hFQ1 : value v 1 F ≤ value v 1 Q := by rw [qvalue]; linarith [hn 1 r]
  have hPfloor : v 0 x ≤ value v 0 P := hE.2.2.trans hEP
  have hQfloor0 : v 0 x ≤ value v 0 Q := (hE.2.2.trans hmate.le).trans hFQ0
  have hQfloor1 : v 1 x ≤ value v 1 Q := hF.2.2.trans hFQ1
  have hNfloor1 : v 1 x ≤ value v 1 N := by rw [nvalue]; linarith [hn 1 s]
  have hc : Complete (![P,Q,N,{y}] : Agent → Finset Good) := by
    have old := staffed_bank_partition hxy hE.1 hF.1 hE.2.1 hF.2.1 hd
    have step1 := complete_swap_first (complete_move_middle_atom
      (complete_swap_first old) (Finset.mem_insert_of_mem ht))
    have hr1 : r ∈ (insert x O).erase t :=
      Finset.mem_erase.mpr ⟨hrt,Finset.mem_insert_of_mem hr⟩
    have step2 := complete_move_middle_atom step1 hr1
    have hrest : ((insert x O).erase t).erase r = ({x,s} : Finset Good) := by
      ext g
      simp only [Finset.mem_erase,Finset.mem_insert,Finset.mem_singleton]
      rw [hOeq]
      simp only [Finset.mem_insert,Finset.mem_singleton]
      aesop
    change ((insert x (bankExterior x y E F)).erase t).erase r = {x,s} at hrest
    simpa only [P,Q,N,hrest] using step2
  have hE0 : v 0 x ≤ value v 0 E := hE.2.2
  have h0PQ : Buys v 0 P Q := by
    apply head_insert_pair_le 0 hF.2.1 r (outsideF r hr) (value v 0 P)
    · rw [pvalue]
      linarith [hE0]
    · intro a ha
      rw [pvalue]
      linarith [hp0 a,htop r hr,hE0]
  have hPhead0 : HeadBound v 0 P (value v 0 E) :=
    native_pair_pad_heads 0 hE.2.1 t (outsideE t ht)
      (fun a ha => pareto_staffed_atom_ge_spare h (hOS ht)
        (outsideE t ht) (outsideF t ht) ha)
  have h0QP : Buys v 0 Q P :=
    fun g hg => (hPhead0 g hg).trans (hmate.le.trans hFQ0)
  have hPhead1 : HeadBound v 1 P (value v 1 F) := by
    intro g hg
    have hpure : P ⊆ pureGoods x y := Finset.insert_subset_iff.mpr ⟨hOS ht,hE.1⟩
    have hPcard : P.card = 3 := by rw [Finset.card_insert_of_notMem (outsideE t ht),hE.2.1]
    have hcHead : (P.erase g).card = 2 := by rw [Finset.card_erase_of_mem hg,hPcard]
    have hdHead : Disjoint (P.erase g) F := by
      apply Finset.disjoint_left.mpr
      intro a ha haF
      rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase ha) with he | he
      · exact outsideF t ht (he ▸ haF)
      · exact Finset.disjoint_left.mp hd he haF
    exact (pareto_mate_disjoint_pair_cap h hmate
      ((Finset.erase_subset _ _).trans hpure) hcHead hdHead).le
  have hQhead1 : HeadBound v 1 Q (value v 1 F) :=
    native_pair_pad_heads 1 hF.2.1 r (outsideF r hr)
      (fun a ha => pareto_staffed_atom_ge_spare h.swap (hOS hr)
        (outsideF r hr) (outsideE r hr) ha)
  have h1QP : Buys v 1 Q P := fun g hg => (hPhead1 g hg).trans hFQ1
  have hFN : value v 1 F ≤ value v 1 N := by simpa only [nvalue] using hlow
  have h1NP : Buys v 1 N P := fun g hg => (hPhead1 g hg).trans hFN
  have h1NQ : Buys v 1 N Q := fun g hg => (hQhead1 g hg).trans hFN
  have hNc : N.card = 2 := by simp [N,Finset.card_insert_of_notMem,hsx.symm]
  have h0PN := buys_pair_from_native_floor hn 0 x hp0 (le_of_eq hNc) hPfloor
  have h0QN := buys_pair_from_native_floor hn 0 x hp0 (le_of_eq hNc) hQfloor0
  have h1QN := buys_pair_from_native_floor hn 1 x hp1 (le_of_eq hNc) hQfloor1
  have hDP : HeadBound v 3 P (v 3 y) :=
    (staffed_opposite_padded_bank_caps hn hxy hp hno hE hF hd 3 (Or.inr rfl) ht).1
  have hDQ : HeadBound v 3 Q (v 3 y) :=
    (staffed_opposite_padded_bank_caps hn hxy hp hno hE hF hd 3 (Or.inr rfl) hr).2
  have hDN : HeadBound v 3 N (v 3 y) :=
    small_bundle_head_le_favorite v hn 3 y hp3 N (le_of_eq hNc)
  exact hno (three_packet_market hn P Q N y hc
    (Or.inl ⟨h0QN,h0QP,h1NQ,h1NP⟩)
    (Or.inl ⟨h0PN,h0PQ,h1NP,h1NQ⟩)
    (Or.inl ⟨h0PQ,h0PN,h1QP,h1QN⟩) hDP hDQ hDN)

end Pro22TwoClans
