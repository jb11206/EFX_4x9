import Pro4AllShared.EightGraphPairs
import Pro4AllShared.EightRelabel
import Pro4AllShared.EightNonsourceGoodC

/-! Bijection normalization of the actual pair-source crossed graph.
The maps name the original physical labels; no favourite is reselected. -/

set_option maxHeartbeats 2500000
set_option maxRecDepth 3000

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

theorem strictWholeEnvy_relabel_iff
    (ρ : Equiv.Perm Agent) (γ : Equiv.Perm Good)
    (v : Valuation) (X : Agent → Finset Good) (i j : Agent) :
    StrictWholeEnvy (relabelValuation ρ γ v) (relabelAllocation ρ γ X) i j ↔
      StrictWholeEnvy v X (ρ i) (ρ j) := by
  unfold StrictWholeEnvy relabelAllocation
  rw [value_relabel_bundle, value_relabel_bundle]

theorem seedSource_relabel_iff
    (ρ : Equiv.Perm Agent) (γ : Equiv.Perm Good)
    (v : Valuation) (X : Agent → Finset Good) (s : Agent) :
    SeedSource (relabelValuation ρ γ v) (relabelAllocation ρ γ X) s ↔
      SeedSource v X (ρ s) := by
  constructor
  · intro hs i hi
    exact hs (ρ.symm i) ((strictWholeEnvy_relabel_iff ρ γ v X (ρ.symm i) s).mpr
      (by simpa using hi))
  · intro hs i hi
    exact hs (ρ i) ((strictWholeEnvy_relabel_iff ρ γ v X i s).mp hi)

theorem markDebt_relabel_iff
    (ρ : Equiv.Perm Agent) (γ : Equiv.Perm Good)
    (v : Valuation) (X : Agent → Finset Good) (g : Good) (s i : Agent) (a : Good) :
    MarkDebt (relabelValuation ρ γ v) (relabelAllocation ρ γ X) g s i a ↔
      MarkDebt v X (γ g) (ρ s) (ρ i) (γ a) := by
  unfold MarkDebt
  rw [value_relabel_receipt]
  change (i ≠ s ∧ a ∈ (X (ρ s)).image γ.symm ∧
    value v (ρ i) (X (ρ i)) <
      v (ρ i) (γ a) + v (ρ i) (γ g)) ↔
    (ρ i ≠ ρ s ∧ γ a ∈ X (ρ s) ∧
      value v (ρ i) (X (ρ i)) <
        v (ρ i) (γ a) + v (ρ i) (γ g))
  rw [mem_image_symm_iff]
  constructor
  · rintro ⟨his, ha, hv⟩
    exact ⟨fun h => his (ρ.injective h), ha, hv⟩
  · rintro ⟨his, ha, hv⟩
    exact ⟨fun h => his (congrArg ρ h), ha, hv⟩

theorem physical_triple_repr (T : Finset Good) (hT : T.card = 3) :
    ∃ c d k, c ≠ d ∧ c ≠ k ∧ d ≠ k ∧ T = {c,d,k} := by
  classical
  obtain ⟨c, hc⟩ := Finset.card_pos.mp (show 0 < T.card by rw [hT]; omega)
  have hrem : (T.erase c).card = 2 := by rw [Finset.card_erase_of_mem hc, hT]
  obtain ⟨d, hd⟩ := Finset.card_pos.mp (show 0 < (T.erase c).card by rw [hrem]; omega)
  obtain ⟨k, hdk, hpair⟩ := Seven.pair_repr (T.erase c) hrem hd
  have hk : k ∈ T.erase c := by simp [hpair]
  refine ⟨c, d, k, (Finset.mem_erase.mp hd).1.symm,
    (Finset.mem_erase.mp hk).1.symm, hdk, ?_⟩
  calc
    T = insert c (T.erase c) := (Finset.insert_erase hc).symm
    _ = {c,d,k} := by rw [hpair]

/-- The actual crossed source data produce the exact numerical Context
already closed by the cash argument. All physical goods are retained. -/
theorem EightMaximum.complete_of_pair_crossed_graph
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t s q : Agent} {x a b : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (gr : PairCrossedGraph v X r t x s q a b) : HasCompleteEFX v := by
  classical
  have hsCard : (X s).card = 2 := by
    simpa [gr.left_ne_triple] using hm.state.sizes s gr.left_ne_bare
  have hqCard : (X q).card = 2 := by
    simpa [gr.right_ne_triple] using hm.state.sizes q gr.right_ne_bare
  have htCard : (X t).card = 3 := by simpa using hm.state.sizes t hm.state.triple_ne
  have ha : a ∈ X s := gr.cashD.2.1
  have hb : b ∈ X q := gr.cashC.2.1
  obtain ⟨a', haa', hP⟩ := Seven.pair_repr (X s) hsCard ha
  obtain ⟨b', hbb', hQ⟩ := Seven.pair_repr (X q) hqCard hb
  obtain ⟨c, d, k, hcd, hck, hdk, hT⟩ := physical_triple_repr (X t) htCard
  have heX : e ∈ X r := by simp [hm.state.bare]
  have ha' : a' ∈ X s := by simp [hP]
  have hb' : b' ∈ X q := by simp [hQ]
  have hc : c ∈ X t := by simp [hT]
  have hd : d ∈ X t := by simp [hT]
  have hk : k ∈ X t := by simp [hT]
  have hroles := four_agent_roles_exhaust s q r t gr.sources_ne
    gr.left_ne_bare gr.left_ne_triple gr.right_ne_bare gr.right_ne_triple
    hm.state.triple_ne.symm
  let rowMap : Agent → Agent := ![s,q,r,t]
  have rowInj : Function.Injective rowMap := by
    intro i j hij
    have hsq := gr.sources_ne
    have hsr := gr.left_ne_bare
    have hst := gr.left_ne_triple
    have hqr := gr.right_ne_bare
    have hqt := gr.right_ne_triple
    have htr := hm.state.triple_ne
    fin_cases i <;> fin_cases j <;> simp_all [rowMap, ne_comm]
  have rowSurj : Function.Surjective rowMap := by
    intro j
    rcases hroles j with hj | hj | hj | hj
    · exact ⟨0, by simpa [rowMap] using hj.symm⟩
    · exact ⟨1, by simpa [rowMap] using hj.symm⟩
    · exact ⟨2, by simpa [rowMap] using hj.symm⟩
    · exact ⟨3, by simpa [rowMap] using hj.symm⟩
  let ρ : Equiv.Perm Agent := Equiv.ofBijective rowMap ⟨rowInj, rowSurj⟩
  have ρ0 : ρ 0 = s := rfl
  have ρ1 : ρ 1 = q := rfl
  have ρ2 : ρ 2 = r := rfl
  have ρ3 : ρ 3 = t := rfl
  have neq_0_1 : e ≠ a := by
    intro hh
    exact gr.left_ne_bare.symm
      (hm.state.inventory.owner_unique heX (hh.symm ▸ ha))
  have neq_0_2 : e ≠ a' := by
    intro hh
    exact gr.left_ne_bare.symm
      (hm.state.inventory.owner_unique heX (hh.symm ▸ ha'))
  have neq_0_3 : e ≠ b := by
    intro hh
    exact gr.right_ne_bare.symm
      (hm.state.inventory.owner_unique heX (hh.symm ▸ hb))
  have neq_0_4 : e ≠ b' := by
    intro hh
    exact gr.right_ne_bare.symm
      (hm.state.inventory.owner_unique heX (hh.symm ▸ hb'))
  have neq_0_5 : e ≠ x := by simpa using hm.state.inventory.not_free_of_mem heX
  have neq_0_6 : e ≠ c := by
    intro hh
    exact hm.state.triple_ne.symm
      (hm.state.inventory.owner_unique heX (hh.symm ▸ hc))
  have neq_0_7 : e ≠ d := by
    intro hh
    exact hm.state.triple_ne.symm
      (hm.state.inventory.owner_unique heX (hh.symm ▸ hd))
  have neq_0_8 : e ≠ k := by
    intro hh
    exact hm.state.triple_ne.symm
      (hm.state.inventory.owner_unique heX (hh.symm ▸ hk))
  have neq_1_2 : a ≠ a' := haa'
  have neq_1_3 : a ≠ b := by
    intro hh
    exact gr.sources_ne
      (hm.state.inventory.owner_unique ha (hh.symm ▸ hb))
  have neq_1_4 : a ≠ b' := by
    intro hh
    exact gr.sources_ne
      (hm.state.inventory.owner_unique ha (hh.symm ▸ hb'))
  have neq_1_5 : a ≠ x := by simpa using hm.state.inventory.not_free_of_mem ha
  have neq_1_6 : a ≠ c := by
    intro hh
    exact gr.left_ne_triple
      (hm.state.inventory.owner_unique ha (hh.symm ▸ hc))
  have neq_1_7 : a ≠ d := by
    intro hh
    exact gr.left_ne_triple
      (hm.state.inventory.owner_unique ha (hh.symm ▸ hd))
  have neq_1_8 : a ≠ k := by
    intro hh
    exact gr.left_ne_triple
      (hm.state.inventory.owner_unique ha (hh.symm ▸ hk))
  have neq_2_3 : a' ≠ b := by
    intro hh
    exact gr.sources_ne
      (hm.state.inventory.owner_unique ha' (hh.symm ▸ hb))
  have neq_2_4 : a' ≠ b' := by
    intro hh
    exact gr.sources_ne
      (hm.state.inventory.owner_unique ha' (hh.symm ▸ hb'))
  have neq_2_5 : a' ≠ x := by simpa using hm.state.inventory.not_free_of_mem ha'
  have neq_2_6 : a' ≠ c := by
    intro hh
    exact gr.left_ne_triple
      (hm.state.inventory.owner_unique ha' (hh.symm ▸ hc))
  have neq_2_7 : a' ≠ d := by
    intro hh
    exact gr.left_ne_triple
      (hm.state.inventory.owner_unique ha' (hh.symm ▸ hd))
  have neq_2_8 : a' ≠ k := by
    intro hh
    exact gr.left_ne_triple
      (hm.state.inventory.owner_unique ha' (hh.symm ▸ hk))
  have neq_3_4 : b ≠ b' := hbb'
  have neq_3_5 : b ≠ x := by simpa using hm.state.inventory.not_free_of_mem hb
  have neq_3_6 : b ≠ c := by
    intro hh
    exact gr.right_ne_triple
      (hm.state.inventory.owner_unique hb (hh.symm ▸ hc))
  have neq_3_7 : b ≠ d := by
    intro hh
    exact gr.right_ne_triple
      (hm.state.inventory.owner_unique hb (hh.symm ▸ hd))
  have neq_3_8 : b ≠ k := by
    intro hh
    exact gr.right_ne_triple
      (hm.state.inventory.owner_unique hb (hh.symm ▸ hk))
  have neq_4_5 : b' ≠ x := by simpa using hm.state.inventory.not_free_of_mem hb'
  have neq_4_6 : b' ≠ c := by
    intro hh
    exact gr.right_ne_triple
      (hm.state.inventory.owner_unique hb' (hh.symm ▸ hc))
  have neq_4_7 : b' ≠ d := by
    intro hh
    exact gr.right_ne_triple
      (hm.state.inventory.owner_unique hb' (hh.symm ▸ hd))
  have neq_4_8 : b' ≠ k := by
    intro hh
    exact gr.right_ne_triple
      (hm.state.inventory.owner_unique hb' (hh.symm ▸ hk))
  have neq_5_6 : x ≠ c := by
    have h : c ≠ x := by simpa using hm.state.inventory.not_free_of_mem hc
    exact h.symm
  have neq_5_7 : x ≠ d := by
    have h : d ≠ x := by simpa using hm.state.inventory.not_free_of_mem hd
    exact h.symm
  have neq_5_8 : x ≠ k := by
    have h : k ≠ x := by simpa using hm.state.inventory.not_free_of_mem hk
    exact h.symm
  have neq_6_7 : c ≠ d := hcd
  have neq_6_8 : c ≠ k := hck
  have neq_7_8 : d ≠ k := hdk

  let goodMap : Good → Good := ![e,a,a',b,b',x,c,d,k]
  have goodInj : Function.Injective goodMap := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [goodMap]
  have goodSurj : Function.Surjective goodMap := by
    intro g
    by_cases hgx : g = x
    · exact ⟨5, by simpa [goodMap] using hgx.symm⟩
    · obtain ⟨j, hj, _⟩ := hm.state.inventory.owned g (by simpa using hgx)
      rcases hroles j with hjr | hjr | hjr | hjr
      · subst j
        have hh : g = a ∨ g = a' := by simpa [hP] using hj
        rcases hh with hh | hh
        · exact ⟨1, by simpa [goodMap] using hh.symm⟩
        · exact ⟨2, by simpa [goodMap] using hh.symm⟩
      · subst j
        have hh : g = b ∨ g = b' := by simpa [hQ] using hj
        rcases hh with hh | hh
        · exact ⟨3, by simpa [goodMap] using hh.symm⟩
        · exact ⟨4, by simpa [goodMap] using hh.symm⟩
      · subst j
        have hh : g = e := by simpa [hm.state.bare] using hj
        exact ⟨0, by simpa [goodMap] using hh.symm⟩
      · subst j
        have hh : g = c ∨ g = d ∨ g = k := by simpa [hT] using hj
        rcases hh with hh | hh | hh
        · exact ⟨6, by simpa [goodMap] using hh.symm⟩
        · exact ⟨7, by simpa [goodMap] using hh.symm⟩
        · exact ⟨8, by simpa [goodMap] using hh.symm⟩
  let γ : Equiv.Perm Good := Equiv.ofBijective goodMap ⟨goodInj, goodSurj⟩
  have γ0 : γ 0 = e := rfl
  have γ1 : γ 1 = a := rfl
  have γ2 : γ 2 = a' := rfl
  have γ3 : γ 3 = b := rfl
  have γ4 : γ 4 = b' := rfl
  have γ5 : γ 5 = x := rfl
  have γ6 : γ 6 = c := rfl
  have γ7 : γ 7 = d := rfl
  have γ8 : γ 8 = k := rfl
  have γe : γ.symm e = 0 := by rw [← γ0]; simp
  have γx : γ.symm x = 5 := by rw [← γ5]; simp
  have ρr : ρ.symm r = 2 := by rw [← ρ2]; simp
  have ρt : ρ.symm t = 3 := by rw [← ρ3]; simp
  have hmaps : ∀ i, (NonsourceCross.old i).image γ = X (ρ i) := by
    intro i
    fin_cases i <;>
      simp [NonsourceCross.old, ρ0, ρ1, ρ2, ρ3, γ0, γ1, γ2, γ3, γ4,
        γ6, γ7, γ8, hP, hQ, hT, hm.state.bare]
  have hAlloc : relabelAllocation ρ γ X = NonsourceCross.old := by
    funext i
    ext g
    change g ∈ (X (ρ i)).image γ.symm ↔ g ∈ NonsourceCross.old i
    rw [mem_image_symm_iff, ← hmaps i]
    constructor
    · intro hg
      obtain ⟨z, hz, hzg⟩ := Finset.mem_image.mp hg
      simpa only [γ.injective hzg] using hz
    · intro hg
      exact Finset.mem_image.mpr ⟨g, hg, rfl⟩
  let w := relabelValuation ρ γ v
  let f' : Agent → ℝ := fun i => f (ρ i)
  have ctx : NonsourceCross.Context w f' := by
    constructor
    · exact relabel_nonnegative ρ γ hn
    · simpa only [γe] using relabel_common_favorite ρ γ he
    · simpa only [γe] using relabel_local_floor ρ γ hf
    · simpa only [γe, γx, ρr, ρt, hAlloc] using hm.relabel ρ γ
    · have hs' := (seedSource_relabel_iff ρ γ v X 0).mpr
        (by simpa only [ρ0] using gr.sourceP)
      simpa only [hAlloc] using hs'
    · have hq' := (seedSource_relabel_iff ρ γ v X 1).mpr
        (by simpa only [ρ1] using gr.sourceQ)
      simpa only [hAlloc] using hq'
    · have hp' := (strictWholeEnvy_relabel_iff ρ γ v X 0 2).mpr
        (by simpa only [ρ0, ρ2] using gr.pathP)
      simpa only [hAlloc] using hp'
    · have hp' := (strictWholeEnvy_relabel_iff ρ γ v X 1 3).mpr
        (by simpa only [ρ1, ρ3] using gr.pathQ)
      simpa only [hAlloc] using hp'
    · have hd' := (markDebt_relabel_iff ρ γ v X 5 1 2 3).mpr
        (by simpa only [ρ1, ρ2, γ3, γ5] using gr.cashC)
      simpa only [hAlloc] using hd'
    · have hd' := (markDebt_relabel_iff ρ γ v X 5 0 3 1).mpr
        (by simpa only [ρ0, ρ3, γ1, γ5] using gr.cashD)
      simpa only [hAlloc] using hd'
  exact unrelabel_complete_efx ρ γ ctx.complete

/-- Full nonsource-triple endpoint, including graph extraction and exact
physical normalization. The only premises are the original local problem. -/
theorem EightMaximum.triple_nonsource_complete
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t : Agent} {x : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (ht : ¬ SeedSource v X t) : HasCompleteEFX v := by
  by_contra hNo
  obtain ⟨s, q, a, b, hg⟩ :=
    hm.pair_crossed_graph_of_triple_nonsource hn he hf hNo ht
  exact hNo (hm.complete_of_pair_crossed_graph hn he hf hg)

end Pro4AllShared

