import EFXFourThird.CommonDominance

/-! Complete formal port of three-anchors-shared-pure-atom-complete.md.
Both row relabelings are physical permutations; no tied label is reselected. -/

namespace EFXFourThird
open EFXThirdMethod.Foundation

theorem pairSeed_unpermute_rows
    {v : Valuation} {p q : Agent → Good} (e : Equiv.Perm Agent)
    (hq : ∀ i, q i = p (e i)) {P : Agent → Finset Good} {g : Good}
    (h : PairSeed (fun i a => v (e i) a) q P g) :
    PairSeed v p (fun i => P (e.symm i)) g := by
  apply h.reindex_with_floors e.symm
  intro i
  have hfloor := h.native (e.symm i)
  change v (e (e.symm i)) (q (e.symm i)) ≤ value (fun i a => v (e i) a) (e.symm i) (P (e.symm i)) at hfloor
  simpa only [hq, value, Equiv.apply_symm_apply] using hfloor

theorem caps_last_swap
    (x y z : Good) (i : Agent) :
    threeAnchors x z y i = threeAnchors x y z (Equiv.swap (2 : Agent) 3 i) := by
  fin_cases i
  · change x = threeAnchors x y z (Equiv.swap (2 : Agent) 3 0)
    rw [show Equiv.swap (2 : Agent) 3 0 = 0 by decide]; rfl
  · change x = threeAnchors x y z (Equiv.swap (2 : Agent) 3 1)
    rw [show Equiv.swap (2 : Agent) 3 1 = 1 by decide]; rfl
  · change z = threeAnchors x y z (Equiv.swap (2 : Agent) 3 2)
    rw [show Equiv.swap (2 : Agent) 3 2 = 3 by decide]; rfl
  · change y = threeAnchors x y z (Equiv.swap (2 : Agent) 3 3)
    rw [show Equiv.swap (2 : Agent) 3 3 = 2 by decide]; rfl

private theorem caps_first_swap
    (x y z : Good) (i : Agent) :
    threeAnchors x y z i = threeAnchors x y z (Equiv.swap (0 : Agent) 1 i) := by
  fin_cases i
  · change x = threeAnchors x y z (Equiv.swap (0 : Agent) 1 0)
    rw [show Equiv.swap (0 : Agent) 1 0 = 1 by decide]; rfl
  · change x = threeAnchors x y z (Equiv.swap (0 : Agent) 1 1)
    rw [show Equiv.swap (0 : Agent) 1 1 = 0 by decide]; rfl
  · change y = threeAnchors x y z (Equiv.swap (0 : Agent) 1 2)
    rw [show Equiv.swap (0 : Agent) 1 2 = 2 by decide]; rfl
  · change z = threeAnchors x y z (Equiv.swap (0 : Agent) 1 3)
    rw [show Equiv.swap (0 : Agent) 1 3 = 3 by decide]; rfl

theorem same_tails_swap (x y z : Good) : threeTails x z y = threeTails x y z := by
  ext a
  simp [threeTails, or_comm]

/-- The complete shared-pure-atom sector with the shared private row B
already oriented to row 1. The premise is an actual pure max witness that
can buy both other anchor atoms, with arbitrary equality. -/
theorem three_anchors_shared_pure_atom_at_B
    {v : Valuation} (hn : Nonnegative v) (x y z : Good)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hp : ∀ i, Favorite v i (threeAnchors x y z i))
    (t : Good) (ht : t ∈ threeTails x y z) (hty : v 1 y ≤ v 1 t) (htz : v 1 z ≤ v 1 t) :
    HasCompleteEFX v := by
  classical
  by_cases hseed : ∃ X g, PairSeed v (threeAnchors x y z) X g
  · obtain ⟨_,_,hs⟩ := hseed
    exact complete_four_paid_pairs hn hp hs
  let L := threeTails x y z
  have hL : L.card = 6 := threeTails_card x y z hxy hxz hyz
  obtain ⟨p,hpL,hmax⟩ := Finset.exists_max_image L (v 1) ⟨t,ht⟩
  let M := L.erase p
  have hmC : M.card = 5 := by rw [Finset.card_erase_of_mem hpL,hL]
  obtain ⟨q,hqM,hsecond⟩ := Finset.exists_max_image M (v 1)
    (Finset.card_pos.mp (by omega))
  have hqL : q ∈ L := Finset.mem_of_mem_erase hqM
  have hpq : p ≠ q := (Finset.mem_erase.mp hqM).1.symm
  let P : Finset Good := {p,q}
  let R := L \ P
  have hP : P ⊆ L := Finset.insert_subset_iff.mpr ⟨hpL,Finset.singleton_subset_iff.mpr hqL⟩
  have hpC : P.card = 2 := by simp [P,Finset.card_insert_of_notMem,hpq]
  have hqmax (u : Good) (hu : u ∈ R) : v 1 u ≤ v 1 q := by
    obtain ⟨huL,huN⟩ := Finset.mem_sdiff.mp hu
    exact hsecond u (Finset.mem_erase.mpr ⟨fun he => huN (he.symm ▸ (Finset.mem_insert_self p {q})),huL⟩)
  have hpY := hty.trans (hmax t ht)
  have hpZ := htz.trans (hmax t ht)
  let Live (f : Good) : Prop := ∃ (i : Agent) (m : Good), (i = 0 ∨ i = 1) ∧
    m ∈ R ∧ v i x ≤ v i f + v i m
  have noMarket (f : Good) (h : ¬ Live f) :
      ∀ m ∈ R, v 0 f + v 0 m ≤ v 0 x := by
    intro m hm
    by_contra! he
    exact h ⟨0,m,Or.inl rfl,hm,he.le⟩
  by_cases hc : Live y
  · obtain ⟨a,m,ha,hm,hcPay⟩ := hc
    by_cases hd : Live z
    · obtain ⟨b,n,hb,hnR,hdPay⟩ := hd
      exact three_anchors_both_markets hn x y z hxy hxz hyz hp hseed
        P hP hpC (by simp [P]) hmax hpY hpZ ha hb hm hnR hcPay hdPay
    · exact three_anchors_exactly_one_market hn x y z p q hxy hxz hyz hpq hp hseed
        hpL hqL hmax hqmax hpY hpZ ha hm hcPay (noMarket z hd)
  by_cases hd : Live z
  · obtain ⟨a,m,ha,hm,hdPay⟩ := hd
    let e := Equiv.swap (2 : Agent) 3
    let w : Valuation := fun i g => v (e i) g
    have row0 : e 0 = 0 := by decide
    have row1 : e 1 = 1 := by decide
    have shared (i : Agent) (hi : i = 0 ∨ i = 1) : e i = i := by
      rcases hi with h | h
      · rw [h]; exact row0
      · rw [h]; exact row1
    have hwn : Nonnegative w := fun i g => hn (e i) g
    have hwf (i : Agent) : Favorite w i (threeAnchors x z y i) := by
      rw [caps_last_swap]
      exact hp (e i)
    have hwno : ¬ ∃ X g, PairSeed w (threeAnchors x z y) X g := by
      rintro ⟨X,g,hh⟩
      exact hseed ⟨_,g,pairSeed_unpermute_rows e (caps_last_swap x y z) hh⟩
    apply unpermute_rows_complete_efx e
    change HasCompleteEFX w
    refine three_anchors_exactly_one_market (m := m) hwn x z y p q hxz hxy hyz.symm hpq hwf hwno
      ?_ ?_ ?_ ?_ ?_ ?_ ha ?_ ?_ ?_
    · rw [same_tails_swap]; exact hpL
    · rw [same_tails_swap]; exact hqL
    · intro u hu
      change v (e 1) u ≤ v (e 1) p
      rw [row1]
      rw [same_tails_swap] at hu
      exact hmax u hu
    · intro u hu
      change v (e 1) u ≤ v (e 1) q
      rw [row1]
      rw [same_tails_swap] at hu
      exact hqmax u hu
    · change v (e 1) z ≤ v (e 1) p
      rwa [row1]
    · change v (e 1) y ≤ v (e 1) p
      rwa [row1]
    · rw [same_tails_swap]; exact hm
    · change v (e a) x ≤ v (e a) z + v (e a) m
      rwa [shared a ha]
    · intro u hu
      change v (e 0) y + v (e 0) u ≤ v (e 0) x
      rw [row0]
      rw [same_tails_swap] at hu
      exact noMarket y hc u hu
  have rC : R.card = 4 := by rw [Finset.card_sdiff_of_subset hP,hL,hpC]
  rcases tails_pair_split_or_common_strict hn R rC with hcut | hdominant
  · obtain ⟨U,V,hs⟩ := hcut
    exact three_anchors_neither_market_tail_lift hn x y z p q hxy hxz hyz hpq hp hseed hpL hqL
      hqmax (hmax q hqL) hpY hpZ (noMarket y hc) (noMarket z hd) U V hs
  · obtain ⟨d,hcP,hdP,hcDom,hdDom⟩ := hdominant
    exact three_anchors_neither_market_common_dominant hn x y z p q d hxy hxz hyz hpq hp hseed
      hpL hqL hmax hqmax hpY hpZ (noMarket z hd) hcP hdP hcDom hdDom

/-- Complete audited normalized x,x,y,z shared-pure-atom sector, with
either shared row allowed. No other 4×9 or general three-agent result. -/
theorem three_anchors_shared_pure_atom_complete
    {v : Valuation} (hn : Nonnegative v) (x y z : Good)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hp : ∀ i, Favorite v i (threeAnchors x y z i))
    (i : Agent) (hi : i = 0 ∨ i = 1) (t : Good) (ht : t ∈ threeTails x y z)
    (hy : v i y ≤ v i t) (hz : v i z ≤ v i t) :
    HasCompleteEFX v := by
  rcases hi with h | h
  · subst i
    let e := Equiv.swap (0 : Agent) 1
    let w : Valuation := fun i g => v (e i) g
    have h1 : e 1 = 0 := by decide
    have hwn : Nonnegative w := fun i g => hn (e i) g
    have hwf (j : Agent) : Favorite w j (threeAnchors x y z j) := by
      rw [caps_first_swap]
      exact hp (e j)
    apply unpermute_rows_complete_efx e
    change HasCompleteEFX w
    apply three_anchors_shared_pure_atom_at_B hwn x y z hxy hxz hyz hwf t ht
    · change v (e 1) y ≤ v (e 1) t
      rwa [h1]
    · change v (e 1) z ≤ v (e 1) t
      rwa [h1]
  · subst i
    exact three_anchors_shared_pure_atom_at_B hn x y z hxy hxz hyz hp t ht hy hz

end EFXFourThird
