import EFXFourThird.StrictPaid
import EFXFourThird.PairSeed

/-!
# The cold scalar-to-literal transfer for two clans

Port of the strict-native transfer lemma in the pinned hand proof
two-clans-one-bilateral-pair-scalar-transfer.md
(21ec19824fc1bc2f7b8c2d1597c4aaee30ecfc24).

This file proves a transfer from an existing complete one-core scalar allocation.
It does not assert that the remaining five-low scalar recuts have been proved.
All deletion predicates are the checkpoint's literal physical predicates.

REPLAY STATUS: unchecked in this environment; Lean 4.36.0 is unavailable.
-/

namespace Pro22TwoClans

open EFXThirdMethod.Foundation EFXFourThird

/-- Add the same rowwise cash amount to each physical core, leaving lows unchanged. -/
def coreShift (v : Valuation) (B : Finset Good) (z : Agent → ℝ) : Valuation :=
  fun i g => v i g + if g ∈ B then z i else 0

/-- Exactly one physical core in each packet. -/
def oneCore (B : Finset Good) (X : Agent → Finset Good) : Prop :=
  ∀ i, ∃! c, c ∈ B ∧ c ∈ X i

private theorem raw_value_mono (v : Valuation) (hn : Nonnegative v)
    (i : Agent) {S T : Finset Good} (h : S ⊆ T) :
    value v i S ≤ value v i T := by
  exact Finset.sum_le_sum_of_subset_of_nonneg h (fun g _ _ => hn i g)

private theorem raw_atom_le (v : Valuation) (hn : Nonnegative v)
    (i : Agent) {T : Finset Good} {g : Good} (hg : g ∈ T) :
    v i g ≤ value v i T := by
  simpa [value] using
    (raw_value_mono v hn i (Finset.singleton_subset_iff.mpr hg))

/-- The cash shift is exact on a packet with one physical core. -/
theorem coreShift_value (v : Valuation) (B : Finset Good) (z : Agent → ℝ)
    (i : Agent) (T : Finset Good) (hT : ∃! c, c ∈ B ∧ c ∈ T) :
    value (coreShift v B z) i T = value v i T + z i := by
  classical
  obtain ⟨c, hc, hu⟩ := hT
  unfold value coreShift
  rw [Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single c]
  · simp [hc.1]
  · intro g hg hgc
    have hgB : g ∉ B := fun hh => hgc (hu g ⟨hh, hg⟩)
    simp [hgB]
  · intro hno
    exact False.elim (hno hc.2)

private theorem one_core_erase_low {B T : Finset Good} {g : Good}
    (hT : ∃! c, c ∈ B ∧ c ∈ T) (hg : g ∉ B) :
    ∃! c, c ∈ B ∧ c ∈ T.erase g := by
  obtain ⟨c, hc, hu⟩ := hT
  refine ⟨c, ⟨hc.1, Finset.mem_erase.mpr ⟨?_, hc.2⟩⟩, ?_⟩
  · intro he
    exact hg (he ▸ hc.1)
  · intro d hd
    exact hu d ⟨hd.1, Finset.mem_of_mem_erase hd.2⟩

/-- No physical core means no cash term, including a head obtained by
deleting the packet's unique physical core. -/
theorem coreShift_value_no_core (v : Valuation) (B : Finset Good)
    (z : Agent → ℝ) (i : Agent) (T : Finset Good)
    (hno : ∀ g ∈ T, g ∉ B) :
    value (coreShift v B z) i T = value v i T := by
  classical
  unfold value coreShift
  apply Finset.sum_congr rfl
  intro g hg
  simp [hno g hg]

/-- A nonnegative core shift preserves every literal EFX comparison for a
one-core state, even when it is partial. This is useful for re-shifting an
eight-good strict improvement before an exact-four-used maximality argument. -/
theorem coreShift_preserves_literalEFX
    (v : Valuation) (B : Finset Good) (z : Agent → ℝ)
    (X : Agent → Finset Good) (hz : ∀ i, 0 ≤ z i)
    (ho : oneCore B X) (he : LiteralEFX v X) :
    LiteralEFX (coreShift v B z) X := by
  classical
  intro i j g hg
  by_cases hgB : g ∈ B
  · have hno : ∀ t ∈ (X j).erase g, t ∉ B := by
      intro t ht htB
      exact (Finset.mem_erase.mp ht).1
        ((ho j).unique ⟨htB, Finset.mem_of_mem_erase ht⟩ ⟨hgB, hg⟩)
    rw [coreShift_value_no_core v B z i ((X j).erase g) hno,
      coreShift_value v B z i (X i) (ho i)]
    exact (he i j g hg).trans (le_add_of_nonneg_right (hz i))
  · rw [coreShift_value v B z i ((X j).erase g)
        (one_core_erase_low (ho j) hgB),
      coreShift_value v B z i (X i) (ho i)]
    simpa only [add_comm] using add_le_add_right (he i j g hg) (z i)

/-- Every low deletion survives subtracting the common cash shift, including
deletion of a low worth zero to the observer. -/
theorem coreShift_low_deletion (v : Valuation) (B : Finset Good)
    (z : Agent → ℝ) (X : Agent → Finset Good)
    (hX : oneCore B X) (hE : LiteralEFX (coreShift v B z) X)
    (i j : Agent) (g : Good) (hg : g ∈ X j) (hgB : g ∉ B) :
    value v i ((X j).erase g) ≤ value v i (X i) := by
  have he := hE i j g hg
  rw [coreShift_value v B z i ((X j).erase g)
    (one_core_erase_low (hX j) hgB), coreShift_value v B z i (X i) (hX i)] at he
  linarith

/-- A padded physical core exposes its raw price through a physical low deletion. -/
theorem coreShift_padded_core_paid (v : Valuation) (hn : Nonnegative v)
    (B : Finset Good) (z : Agent → ℝ) (X : Agent → Finset Good)
    (hX : oneCore B X) (hE : LiteralEFX (coreShift v B z) X)
    (i j : Agent) (c : Good) (hcB : c ∈ B) (hc : c ∈ X j)
    (hpad : X j ≠ {c}) : v i c ≤ value v i (X i) := by
  classical
  have hex : ∃ g ∈ X j, g ≠ c := by
    by_contra! hh
    apply hpad
    ext g
    simp only [Finset.mem_singleton]
    exact ⟨hh g, fun he => he.symm ▸ hc⟩
  obtain ⟨g, hg, hgc⟩ := hex
  have hgB : g ∉ B := by
    intro hh
    exact hgc ((hX j).unique ⟨hh, hg⟩ ⟨hcB, hc⟩)
  exact (raw_atom_le v hn i (Finset.mem_erase.mpr ⟨hgc.symm, hc⟩)).trans
    (coreShift_low_deletion v B z X hX hE i j g hg hgB)

private theorem complete_permute {X : Agent → Finset Good} (hX : Complete X)
    (e : Equiv.Perm Agent) : Complete (fun i => X (e i)) := by
  intro g
  obtain ⟨i, hi, hu⟩ := hX g
  refine ⟨e.symm i, by simpa using hi, ?_⟩
  intro j hj
  apply e.injective
  simpa using hu (e j) hj

private theorem efx_permute {w : Valuation} {X : Agent → Finset Good}
    (hX : LiteralEFX w X) (e : Equiv.Perm Agent)
    (hgain : ∀ i, value w i (X i) ≤ value w i (X (e i))) :
    LiteralEFX w (fun i => X (e i)) := by
  intro i j g hg
  exact (hX i (e j) g hg).trans (hgain i)

private theorem one_core_permute {B : Finset Good} {X : Agent → Finset Good}
    (hX : oneCore B X) (e : Equiv.Perm Agent) :
    oneCore B (fun i => X (e i)) := fun i => hX (e i)

/-- A finite maximum among the actual complete scalar allocations; no
algorithmic oracle, positivity assumption, or generic scalar theorem is used. -/
theorem exists_maximal_core_scalar (v : Valuation) (B : Finset Good)
    (z : Agent → ℝ)
    (hseed : ∃ X, Complete X ∧ LiteralEFX (coreShift v B z) X ∧ oneCore B X) :
    ∃ X, Complete X ∧ LiteralEFX (coreShift v B z) X ∧ oneCore B X ∧
      ∀ Y, Complete Y → LiteralEFX (coreShift v B z) Y → oneCore B Y →
        totalReceipt v Y ≤ totalReceipt v X := by
  classical
  letI : Fintype (Agent → Finset Good) := Fintype.ofFinite _
  let F := (Finset.univ : Finset (Agent → Finset Good)).filter
    (fun X => Complete X ∧ LiteralEFX (coreShift v B z) X ∧ oneCore B X)
  have hn : F.Nonempty := by
    obtain ⟨X, hX⟩ := hseed
    exact ⟨X, by simpa [F] using hX⟩
  obtain ⟨X, hX, hm⟩ := Finset.exists_max_image F (totalReceipt v) hn
  have hdata : Complete X ∧ LiteralEFX (coreShift v B z) X ∧ oneCore B X :=
    by simpa [F] using hX
  refine ⟨X, hdata.1, hdata.2.1, hdata.2.2, ?_⟩
  intro Y hc he ho
  exact hm Y (by simp [F, hc, he, ho])

private theorem no_strict_core_swap (v : Valuation) (B : Finset Good)
    (z : Agent → ℝ) (X : Agent → Finset Good)
    (hc : Complete X) (he : LiteralEFX (coreShift v B z) X) (ho : oneCore B X)
    (hm : ∀ Y, Complete Y → LiteralEFX (coreShift v B z) Y → oneCore B Y →
      totalReceipt v Y ≤ totalReceipt v X)
    (i j : Agent) (hij : i ≠ j)
    (hi : value v i (X i) < value v i (X j))
    (hj : value v j (X j) ≤ value v j (X i)) : False := by
  classical
  let e := Equiv.swap i j
  let Y : Agent → Finset Good := fun k => X (e k)
  have hraw (k : Agent) : value v k (X k) ≤ value v k (Y k) := by
    by_cases hki : k = i
    · subst k
      simpa [Y, e] using hi.le
    by_cases hkj : k = j
    · subst k
      simpa [Y, e] using hj
    simp [Y, e, Equiv.swap_apply_of_ne_of_ne hki hkj]
  have hshift (k : Agent) :
      value (coreShift v B z) k (X k) ≤ value (coreShift v B z) k (X (e k)) := by
    rw [coreShift_value v B z k (X k) (ho k),
      coreShift_value v B z k (X (e k)) (ho (e k))]
    simpa only [Y, add_comm] using add_le_add_right (hraw k) (z k)
  have hle := hm Y (complete_permute hc e) (efx_permute he e hshift)
    (one_core_permute ho e)
  have hlt : totalReceipt v X < totalReceipt v Y := by
    unfold totalReceipt
    apply Finset.sum_lt_sum (fun k _ => hraw k)
    refine ⟨i, Finset.mem_univ i, ?_⟩
    simpa [Y, e] using hi
  exact (not_lt_of_ge hle) hlt

private theorem clan_hits_two (p : Agent → Good) (f : Good)
    (hf : ((Finset.univ : Finset Agent).filter (fun i => p i = f)).card = 2)
    (i r s : Agent) (hir : i ≠ r) (his : i ≠ s) (hrs : r ≠ s)
    (hi : p i ≠ f) : p r = f ∨ p s = f := by
  classical
  by_contra h
  have hr : p r ≠ f := fun hh => h (Or.inl hh)
  have hs : p s ≠ f := fun hh => h (Or.inr hh)
  let A := (Finset.univ : Finset Agent).filter (fun k => p k = f)
  let D : Finset Agent := {i, r, s}
  have hD : D.card = 3 := by
    simp [D, Finset.card_insert_of_notMem, hir, his, hrs]
  have hsub : A ⊆ (Finset.univ : Finset Agent) \ D := by
    intro k hk
    have hkf : p k = f := (Finset.mem_filter.mp hk).2
    apply Finset.mem_sdiff.mpr
    refine ⟨Finset.mem_univ k, ?_⟩
    intro hm
    simp only [D, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with hh | hh | hh
    · exact hi (hh ▸ hkf)
    · exact hr (hh ▸ hkf)
    · exact hs (hh ▸ hkf)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), hD] at hcard
  have hA : A.card = 2 := hf
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- A cold row forces the packet of every unaffordable core to be bare. -/
private theorem cold_core_bare (v : Valuation) (hn : Nonnegative v)
    (B : Finset Good) (z : Agent → ℝ) (X : Agent → Finset Good)
    (hc : Complete X) (ho : oneCore B X) (he : LiteralEFX (coreShift v B z) X)
    (i : Agent) (c : Good) (hcB : c ∈ B)
    (hprice : value v i (X i) < v i c) :
    ∃ j, i ≠ j ∧ X j = {c} := by
  obtain ⟨j, hj, _⟩ := hc c
  have hij : i ≠ j := by
    intro hh
    subst j
    exact (not_lt_of_ge (raw_atom_le v hn i hj)) hprice
  refine ⟨j, hij, ?_⟩
  by_contra hpad
  exact (not_lt_of_ge (coreShift_padded_core_paid v hn B z X ho he i j c hcB hj hpad))
    hprice

/-- A pair of bare packets meets a two-row clan whenever the observer is
outside that clan. This is the physical counting step in both cold repairs. -/
private theorem bare_clan_witness (p : Agent → Good) (f : Good)
    (hf : ((Finset.univ : Finset Agent).filter (fun i => p i = f)).card = 2)
    (X : Agent → Finset Good) (i r s : Agent) (u h : Good)
    (hir : i ≠ r) (his : i ≠ s) (hr : X r = {u}) (hs : X s = {h})
    (huh : u ≠ h) (hpi : p i ≠ f) :
    ∃ j, i ≠ j ∧ p j = f ∧ (X j = {u} ∨ X j = {h}) := by
  have hrs : r ≠ s := by
    intro hh
    have hm : u ∈ X r := by simp [hr]
    rw [hh, hs, Finset.mem_singleton] at hm
    exact huh hm
  rcases clan_hits_two p f hf i r s hir his hrs hpi with hh | hh
  · exact ⟨r, hir, hh, Or.inl hr⟩
  · exact ⟨s, his, hh, Or.inr hs⟩

private theorem high_mark (v : Valuation) (i : Agent) (a b : Good) :
    ∃ h : Good, (h = a ∨ h = b) ∧ max (v i a) (v i b) = v i h := by
  rcases le_total (v i a) (v i b) with hab | hba
  · exact ⟨b, Or.inr rfl, max_eq_right hab⟩
  · exact ⟨a, Or.inl rfl, max_eq_left hba⟩

/-- Full strict-native cold transfer. Scalar existence is an explicit input,
and the returned allocation is complete and literal EFX at the original prices.
No shared paid edge is required. The rowwise cash shift need not be positive:
only its exact one-core cancellation is used in this transfer. -/
theorem complete_of_one_core_scalar
    (v : Valuation) (p : Agent → Good) (x y a b : Good) (z : Agent → ℝ)
    (hxy : x ≠ y) (hxa : x ≠ a) (hxb : x ≠ b)
    (hya : y ≠ a) (hyb : y ≠ b) (hab : a ≠ b)
    (hn : Nonnegative v)
    (hp : ∀ i, p i = x ∨ p i = y)
    (hxcard : ((Finset.univ : Finset Agent).filter (fun i => p i = x)).card = 2)
    (hycard : ((Finset.univ : Finset Agent).filter (fun i => p i = y)).card = 2)
    (hstrict : ∀ i g, g ≠ p i → v i g < v i (p i))
    (hdom : ∀ i, value v i ((Finset.univ : Finset Good) \ {x,y,a,b}) ≤
      max (v i a) (v i b))
    (hscalar : ∃ X, Complete X ∧
      LiteralEFX (coreShift v {x,y,a,b} z) X ∧ oneCore {x,y,a,b} X) :
    HasCompleteEFX v := by
  classical
  let B : Finset Good := {x,y,a,b}
  obtain ⟨X, hc, he, ho, hm⟩ := exists_maximal_core_scalar v B z hscalar
  have hpB (i : Agent) : p i ∈ B := by
    rcases hp i with hh | hh <;> simp [B, hh]
  have pure_ne_native (i : Agent) (g : Good) (hg : g = a ∨ g = b) : g ≠ p i := by
    rcases hp i with hx | hy
    · rcases hg with ha | hb
      · simpa [hx, ha] using hxa.symm
      · simpa [hx, hb] using hxb.symm
    · rcases hg with ha | hb
      · simpa [hy, ha] using hya.symm
      · simpa [hy, hb] using hyb.symm
  have native_card (f : Good) (hf : f = x ∨ f = y) :
      ((Finset.univ : Finset Agent).filter (fun i => p i = f)).card = 2 := by
    rcases hf with hh | hh
    · simpa [hh] using hxcard
    · simpa [hh] using hycard
  have cold_data (i : Agent) (hi : value v i (X i) < max (v i a) (v i b)) :
      ∃ h r s, (h = a ∨ h = b) ∧ max (v i a) (v i b) = v i h ∧
        i ≠ r ∧ i ≠ s ∧ X r = {p i} ∧ X s = {h} ∧ p i ≠ h := by
    obtain ⟨h, hh, hval⟩ := high_mark v i a b
    have hhB : h ∈ B := by rcases hh with hh | hh <;> simp [B, hh]
    have hpH : v i h < v i (p i) := hstrict i h (pure_ne_native i h hh)
    have hiH : value v i (X i) < v i h := by simpa [hval] using hi
    obtain ⟨r, hir, hr⟩ := cold_core_bare v hn B z X hc ho he i (p i) (hpB i)
      (hiH.trans hpH)
    obtain ⟨s, his, hs⟩ := cold_core_bare v hn B z X hc ho he i h hhB hiH
    exact ⟨h, r, s, hh, hval, hir, his, hr, hs, (pure_ne_native i h hh).symm⟩
  have no_cold_native (i : Agent) (c : Good)
      (hi : value v i (X i) < max (v i a) (v i b))
      (hcX : c ∈ X i) (hcn : c = x ∨ c = y) : False := by
    obtain ⟨h, r, s, hh, hval, hir, his, hr, hs, hph⟩ := cold_data i hi
    have hpH : v i h < v i (p i) := hstrict i h (pure_ne_native i h hh)
    have hiH : value v i (X i) < v i h := by simpa [hval] using hi
    have hpi : p i ≠ c := by
      intro hpC
      have hf := raw_atom_le v hn i (hpC.symm ▸ hcX)
      linarith
    obtain ⟨j, hij, hpj, hj⟩ := bare_clan_witness p c (native_card c hcn)
      X i r s (p i) h hir his hr hs hph hpi
    have hcH : c ≠ h := by
      rcases hcn with hcN | hcN <;> rcases hh with hh | hh <;> simp_all
    have gain_i : value v i (X i) < value v i (X j) := by
      rcases hj with hj | hj
      · rw [hj]
        simpa [value] using hiH.trans hpH
      · rw [hj]
        simpa [value] using hiH
    have gain_j : value v j (X j) ≤ value v j (X i) := by
      have hcprice := raw_atom_le v hn j hcX
      rcases hj with hj | hj
      · have hprice := hstrict j (p i) (by simpa [hpj] using hpi)
        rw [hj]
        simp only [value, Finset.sum_singleton]
        rw [hpj] at hprice
        exact hprice.le.trans hcprice
      · have hprice := hstrict j h (by simpa [hpj] using hcH.symm)
        rw [hj]
        simp only [value, Finset.sum_singleton]
        rw [hpj] at hprice
        exact hprice.le.trans hcprice
    exact no_strict_core_swap v B z X hc he ho hm i j hij gain_i gain_j
  refine ⟨X, hc, ?_⟩
  intro i j g hg
  by_cases hwarm : max (v i a) (v i b) ≤ value v i (X i)
  · by_cases hgB : g ∈ B
    · have hlow : (X j).erase g ⊆ (Finset.univ : Finset Good) \ B := by
        intro t ht
        apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_univ t, ?_⟩
        intro htB
        exact (Finset.mem_erase.mp ht).1
          ((ho j).unique ⟨htB, Finset.mem_of_mem_erase ht⟩ ⟨hgB, hg⟩)
      exact (raw_value_mono v hn i hlow).trans ((hdom i).trans hwarm)
    · exact coreShift_low_deletion v B z X ho he i j g hg hgB
  · have hi : value v i (X i) < max (v i a) (v i b) := lt_of_not_ge hwarm
    by_cases hji : j = i
    · subst j
      exact value_erase_le v hn i (X i) g hg
    obtain ⟨h, r, s, hh, hval, hir, his, hr, hs, hph⟩ := cold_data i hi
    obtain ⟨c, hcC, _⟩ := ho i
    have hcPure : c = a ∨ c = b := by
      have hmem := hcC.1
      simp only [B, Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with hcN | hcN | hcP | hcP
      · exact False.elim (no_cold_native i c hi hcC.2 (Or.inl hcN))
      · exact False.elim (no_cold_native i c hi hcC.2 (Or.inr hcN))
      · exact Or.inl hcP
      · exact Or.inr hcP
    have hch : c ≠ h := by
      intro hch
      have hp := raw_atom_le v hn i hcC.2
      rw [hch, ← hval] at hp
      exact (not_lt_of_ge hp) hi
    obtain ⟨d, hdC, _⟩ := ho j
    have hdBare : X j = {d} := by
      by_contra hpad
      have hdpi : d ≠ p i := by
        intro hdp
        have hsame : j = r := (hc d).unique hdC.2 (by simp [hr, hdp])
        exact hpad (by simpa [hsame, hdp] using hr)
      have hdh : d ≠ h := by
        intro hdh
        have hsame : j = s := (hc d).unique hdC.2 (by simp [hs, hdh])
        exact hpad (by simpa [hsame, hdh] using hs)
      have hdc : d ≠ c := by
        intro hdc
        exact hji ((hc c).unique (hdc ▸ hdC.2) hcC.2)
      have hdn : d = x ∨ d = y := by
        have hmem := hdC.1
        simp only [B, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with hdx | hdy | hda | hdb
        · exact Or.inl hdx
        · exact Or.inr hdy
        · exfalso
          rcases hh with hha | hhb
          · exact hdh (hda.trans hha.symm)
          · rcases hcPure with hca | hcb
            · exact hdc (hda.trans hca.symm)
            · exact hch (hcb.trans hhb.symm)
        · exfalso
          rcases hh with hha | hhb
          · rcases hcPure with hca | hcb
            · exact hch (hca.trans hha.symm)
            · exact hdc (hdb.trans hcb.symm)
          · exact hdh (hdb.trans hhb.symm)
      obtain ⟨k, _, hpk, hk⟩ := bare_clan_witness p d (native_card d hdn)
        X i r s (p i) h hir his hr hs hph hdpi.symm
      have hpay := coreShift_padded_core_paid v hn B z X ho he k j d hdC.1 hdC.2 hpad
      rcases hk with hk | hk
      · have hprice := hstrict k (p i) (by simpa [hpk] using hdpi.symm)
        rw [hk] at hpay
        simp only [value, Finset.sum_singleton] at hpay
        rw [hpk] at hprice
        exact (not_lt_of_ge hpay) hprice
      · have hprice := hstrict k h (by simpa [hpk] using hdh.symm)
        rw [hk] at hpay
        simp only [value, Finset.sum_singleton] at hpay
        rw [hpk] at hprice
        exact (not_lt_of_ge hpay) hprice
    have hgd : g = d := by simpa [hdBare] using hg
    rw [hdBare, hgd]
    simp only [Finset.erase_singleton, value_empty]
    exact value_nonnegative v hn i (X i)

end Pro22TwoClans

