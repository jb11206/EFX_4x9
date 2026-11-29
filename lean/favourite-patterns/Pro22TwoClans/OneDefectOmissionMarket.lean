import Pro22TwoClans.OneDefectCross

/-!
The physical three-omission marked-market dichotomy in the pinned capped
mate own-disjoint proof. Strict gaps come from rejected literal markets;
weak rankings and all physical ties are retained. UNCHECKED.
-/

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

namespace Pro22TwoClans
open EFXThirdMethod.Foundation EFXFourThird

namespace OneDefect

def OmissionGuard (v : Valuation) (i : Agent) (G : Finset Good)
    (d : ℝ) (r : Good) : Prop :=
  ∀ g ∈ G.erase r, v i g ≤ d + v i r

theorem omission_max_guard
    {v : Valuation} {i : Agent} {G : Finset Good} {d : ℝ}
    (hd : 0 ≤ d) {w : Good}
    (hw : ∀ g ∈ G, v i g ≤ v i w) :
    OmissionGuard v i G d w := by
  intro g hg
  linarith [hw g (Finset.mem_of_mem_erase hg)]

theorem omission_all_guard
    {v : Valuation} (hn : Nonnegative v) (i : Agent) (G : Finset Good) (d : ℝ)
    (hceil : ∀ g ∈ G, v i g ≤ d) (r : Good) :
    OmissionGuard v i G d r := by
  intro g hg
  linarith [hceil g (Finset.mem_of_mem_erase hg),hn i r]

private theorem marked_omission_of_funded
    {v : Valuation} (hn : Nonnegative v) (i j : Agent) (G : Finset Good)
    (hc : 2 ≤ G.card) (d e : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hcross : ∀ r ∈ G, d ≤ value v i (G.erase r) →
      ¬ OmissionGuard v j G e r)
    (hcross' : ∀ r ∈ G, e ≤ value v j (G.erase r) →
      ¬ OmissionGuard v i G d r)
    (hfunded : ∃ r ∈ G, d ≤ value v i (G.erase r)) :
    ∃ w ∈ G, ∀ r ∈ G, r ≠ w →
      d + v i r < v i w ∧ e + v j r < v j w := by
  classical
  have hne : G.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨wi,hwi,hmaxi⟩ := Finset.exists_max_image G (v i) hne
  obtain ⟨wj,hwj,hmaxj⟩ := Finset.exists_max_image G (v j) hne
  have heg : e < v j wj := by
    by_contra! hh
    obtain ⟨r,hr,hpay⟩ := hfunded
    exact hcross r hr hpay
      (omission_all_guard hn j G e (fun g hg => (hmaxj g hg).trans hh) r)
  have hjfund (r : Good) (hr : r ∈ G) (hrw : r ≠ wj) :
      e ≤ value v j (G.erase r) := by
    have hm : wj ∈ G.erase r := Finset.mem_erase.mpr ⟨hrw.symm,hwj⟩
    exact heg.le.trans (atom_le hn j hm)
  have hjfunded : ∃ r ∈ G, e ≤ value v j (G.erase r) := by
    have hrem : (G.erase wj).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_erase_of_mem hwj]
      omega
    obtain ⟨r,hr⟩ := hrem
    exact ⟨r,Finset.mem_of_mem_erase hr,
      hjfund r (Finset.mem_of_mem_erase hr) (Finset.mem_erase.mp hr).1⟩
  have hdg : d < v i wi := by
    by_contra! hh
    obtain ⟨r,hr,hpay⟩ := hjfunded
    exact hcross' r hr hpay
      (omission_all_guard hn i G d (fun g hg => (hmaxi g hg).trans hh) r)
  have hijmax : wi = wj := by
    by_contra hneq
    exact hcross' wi hwi (hjfund wi hwi hneq)
      (omission_max_guard hd hmaxi)
  subst wj
  refine ⟨wi,hwi,?_⟩
  intro r hr hrw
  have hfi : d ≤ value v i (G.erase r) :=
    hdg.le.trans (atom_le hn i (Finset.mem_erase.mpr ⟨hrw.symm,hwi⟩))
  have hfj : e ≤ value v j (G.erase r) :=
    heg.le.trans (atom_le hn j (Finset.mem_erase.mpr ⟨hrw.symm,hwi⟩))
  constructor
  · by_contra! hh
    apply hcross' r hr hfj
    intro g hg
    exact (hmaxi g (Finset.mem_of_mem_erase hg)).trans hh
  · by_contra! hh
    apply hcross r hr hfi
    intro g hg
    exact (hmaxj g (Finset.mem_of_mem_erase hg)).trans hh

/-- Two rows either fund no omission at all, or their failed opposite
short guards force the same unique physical mark and both strict gaps. -/
theorem marked_omission_dichotomy
    {v : Valuation} (hn : Nonnegative v) (i j : Agent) (G : Finset Good)
    (hc : 2 ≤ G.card) (d e : ℝ) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hcross : ∀ r ∈ G, d ≤ value v i (G.erase r) →
      ¬ OmissionGuard v j G e r)
    (hcross' : ∀ r ∈ G, e ≤ value v j (G.erase r) →
      ¬ OmissionGuard v i G d r) :
    ((∀ r ∈ G, value v i (G.erase r) < d) ∧
      (∀ r ∈ G, value v j (G.erase r) < e)) ∨
    ∃ w ∈ G, ∀ r ∈ G, r ≠ w →
      d + v i r < v i w ∧ e + v j r < v j w := by
  by_cases hi : ∃ r ∈ G, d ≤ value v i (G.erase r)
  · exact Or.inr (marked_omission_of_funded hn i j G hc d e hd he hcross hcross' hi)
  by_cases hj : ∃ r ∈ G, e ≤ value v j (G.erase r)
  · obtain ⟨w,hw,hgap⟩ :=
      marked_omission_of_funded hn j i G hc e d he hd hcross' hcross hj
    exact Or.inr ⟨w,hw,fun r hr hrw => ⟨(hgap r hr hrw).2,(hgap r hr hrw).1⟩⟩
  · left
    constructor
    · intro r hr
      by_contra! hh
      exact hi ⟨r,hr,hh⟩
    · intro r hr
      by_contra! hh
      exact hj ⟨r,hr,hh⟩


theorem aligned_omission_has_funder
    {v : Valuation} (hn : Nonnegative v) (i : Agent) {G : Finset Good}
    (hc : 2 ≤ G.card) (d : ℝ) {w : Good} (hw : w ∈ G)
    (hgap : ∀ r ∈ G, r ≠ w → d + v i r < v i w) :
    ∃ r ∈ G, d ≤ value v i (G.erase r) := by
  have hne : (G.erase w).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hw]
    omega
  obtain ⟨r,hr⟩ := hne
  have hrG := Finset.mem_of_mem_erase hr
  have hrw := (Finset.mem_erase.mp hr).1
  have hwm : w ∈ G.erase r := Finset.mem_erase.mpr ⟨hrw.symm,hw⟩
  have hh := hgap r hrG hrw
  refine ⟨r,hrG,?_⟩
  have hval := atom_le hn i hwm
  linarith [hn i r]

/-- The two X-versus-C markets either cap every omission in all three
rows or force one common physical mark at all three rows. -/
theorem marked_three_omission_dichotomy
    {v : Valuation} (hn : Nonnegative v) (G : Finset Good)
    (hc : 2 ≤ G.card) (d : Agent → ℝ)
    (hd : ∀ i, i ≠ 3 → 0 ≤ d i)
    (hcross : ∀ i, i = 0 ∨ i = 1 → ∀ r ∈ G,
      d i ≤ value v i (G.erase r) → ¬ OmissionGuard v 2 G (d 2) r)
    (hcross' : ∀ i, i = 0 ∨ i = 1 → ∀ r ∈ G,
      d 2 ≤ value v 2 (G.erase r) → ¬ OmissionGuard v i G (d i) r) :
    (∀ i, i ≠ 3 → ∀ r ∈ G, value v i (G.erase r) < d i) ∨
    ∃ w ∈ G, ∀ i, i ≠ 3 → ∀ r ∈ G, r ≠ w →
      d i + v i r < v i w := by
  have h0 := marked_omission_dichotomy hn 0 2 G hc (d 0) (d 2)
    (hd 0 (by decide)) (hd 2 (by decide))
    (hcross 0 (Or.inl rfl)) (hcross' 0 (Or.inl rfl))
  have h1 := marked_omission_dichotomy hn 1 2 G hc (d 1) (d 2)
    (hd 1 (by decide)) (hd 2 (by decide))
    (hcross 1 (Or.inr rfl)) (hcross' 1 (Or.inr rfl))
  rcases h0 with ⟨h0,hC⟩ | ⟨w,hw,hgap⟩
  · rcases h1 with ⟨h1,hC'⟩ | ⟨w,hw,hgap⟩
    · left
      intro i hi
      fin_cases i
      · exact h0
      · exact h1
      · exact hC
      · exact False.elim (hi rfl)
    · obtain ⟨r,hr,hpay⟩ := aligned_omission_has_funder hn 2 hc (d 2) hw
        (fun r hr hrw => (hgap r hr hrw).2)
      exact False.elim (not_lt_of_ge hpay (hC r hr))
  · rcases h1 with ⟨h1,hC⟩ | ⟨z,hz,hgap'⟩
    · obtain ⟨r,hr,hpay⟩ := aligned_omission_has_funder hn 2 hc (d 2) hw
        (fun r hr hrw => (hgap r hr hrw).2)
      exact False.elim (not_lt_of_ge hpay (hC r hr))
    · have hwz : w = z := by
        by_contra hne
        have hgz := (hgap z hz (Ne.symm hne)).2
        have hgw := (hgap' w hw hne).2
        linarith [hd 2 (by decide)]
      subst z
      right
      refine ⟨w,hw,?_⟩
      intro i hi r hr hrw
      fin_cases i
      · exact (hgap r hr hrw).1
      · exact (hgap' r hr hrw).1
      · exact (hgap r hr hrw).2
      · exact False.elim (hi rfl)

end OneDefect
end Pro22TwoClans

