import Pro4AllShared.EightSafeTwoFinalRouter
import Pro4AllShared.EightSafeTwoBareNonsourcePro
import Pro4AllShared.EightGraphSafeTwoCharge

/-!
# Exact two remaining bare nonsource price statements

The strict path to the original bare e is either the direct path or the
indirect path through the original Q holder. The direct path spends
a strictly preferred Q at A or an e-funded Q at B immediately. Its only
remaining incoming edge at D is then C→D, and the checked Pro reduction
returns one of two literal p-headed debts at C. The indirect path is
closed if A starts e-deficient or Q funds B. No other case is assumed.
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

private theorem bare_static_pair_value (v : Valuation) (i : Agent) {a b : Good}
    (h : a ≠ b) : value v i ({a,b} : Finset Good) = v i a + v i b := by
  simp [value, h]

theorem EightMaximum.complete_safe_two_bare_direct_if_q_transfer
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x p q a : Good}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f) (hm : EightMaximum v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t) (hDr : D ≠ r) (hDt : D ≠ t) (hBD : B ≠ D)
    (hP : X B = {p,q}) (hpq : p ≠ q)
    (ha : a ∈ X t)
    (hpair : MarkDebt v X x B r p) (hpath : StrictWholeEnvy v X t r)
    (hdebt : value v D (X D) < v D q + v D a)
    (htransfer : StrictWholeEnvy v X t D ∨ v B e ≤ value v B (X D)) :
    HasCompleteEFX v := by
  classical
  obtain ⟨d,hd⟩ := (EightFrame.ofLocal hm.state).nonempty D
  obtain ⟨ρ, γ, ρ0, ρ1, ρ2, ρ3, γ0, γ1, γ4, γ6, γ8, hAlloc⟩ :=
    exists_safe_two_pro_labels hm.state hBr hBt hDr hDt hBD ha hpair.2.1 hd
  have hq : q ∈ X B := by simp [hP]
  have hqNew : γ.symm q ∈ relabelAllocation ρ γ X 1 := by
    change γ.symm q ∈ (X (ρ 1)).image γ.symm
    exact Finset.mem_image.mpr ⟨q, by simpa only [ρ1] using hq, rfl⟩
  have hqPair : γ.symm q = 4 ∨ γ.symm q = 5 := by
    simpa [hAlloc, safeOld] using hqNew
  have γ5 : γ 5 = q := by
    rcases hqPair with hh | hh
    · have hh' := congrArg γ hh
      have hqp : q = p := by simpa only [Equiv.apply_symm_apply, γ4] using hh'
      exact False.elim (hpq hqp.symm)
    · have hh' := congrArg γ hh
      have hq5 : q = γ 5 := by simpa only [Equiv.apply_symm_apply] using hh'
      exact hq5.symm
  have γe : γ.symm e = 0 := by rw [← γ0]; simp
  have γx : γ.symm x = 8 := by rw [← γ8]; simp
  have ρr : ρ.symm r = 2 := by rw [← ρ2]; simp
  have ρt : ρ.symm t = 0 := by rw [← ρ0]; simp
  let w := relabelValuation ρ γ v
  have hn' : Nonnegative w := relabel_nonnegative ρ γ hn
  have he' : ∀ i, Favorite w i (0 : Good) := by
    simpa only [γe] using relabel_common_favorite ρ γ he
  have hf' : IsLocalFloor w 0 (fun i => f (ρ i)) := by
    simpa only [γe] using relabel_local_floor ρ γ hf
  have hm' : EightMaximum w 0 (fun i => f (ρ i)) safeOld 2 0 8 := by
    simpa only [γe, γx, ρr, ρt, hAlloc] using hm.relabel ρ γ
  have packet (i j : Agent) :
      value w i (safeOld j) = value v (ρ i) (X (ρ j)) := by
    rw [← hAlloc]
    exact value_relabel_bundle ρ γ v i (X (ρ j))
  have hA : value w 0 (safeOld 0) < w 0 0 := by
    rw [packet]
    simpa [w, relabelValuation, ρ0, γ0, StrictWholeEnvy, hm.state.bare, value] using hpath
  have hC : w 2 0 < w 2 4 + w 2 8 := by
    simpa [w, relabelValuation, ρ2, γ0, γ4, γ8, hm.state.bare, value] using hpair.2.2
  have hD : value w 3 (safeOld 3) < value w 3 ({5,1} : Finset Good) := by
    rw [packet, bare_static_pair_value w 3 (by decide : (5 : Good) ≠ 1)]
    simpa [w, relabelValuation, ρ3, γ5, γ1] using hdebt
  have hQ : value w 0 (safeOld 0) < value w 0 (safeOld 3) ∨
      w 1 0 ≤ value w 1 (safeOld 3) := by
    rcases htransfer with h | h
    · left
      rw [packet, packet]
      simpa [ρ0, ρ3, StrictWholeEnvy] using h
    · right
      rw [packet]
      simpa [w, relabelValuation, ρ1, ρ3, γ0] using h
  exact unrelabel_complete_efx ρ γ
    (complete_safe_two_direct_outside_charge hn' he' hf' hm' (by decide) hA hC hD hQ)

def SafeTwoBareDirectInvoiceTarget : Prop :=
  ∀ {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x p q m : Good},
    Nonnegative v → (∀ i, Favorite v i e) → IsLocalFloor v e f →
    EightMaximum v e f X r t x → SeedSource v X t →
    B ≠ r → B ≠ t → SeedSource v X B →
    D ≠ r → D ≠ t → B ≠ D →
    X B = {p,q} → p ≠ q → v B x ≤ v B q →
    (∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i)) →
    m ∈ X t →
    value v B (X B) < value v B (insert x ((X t).erase m)) →
    MarkDebt v X x B r p →
    StrictWholeEnvy v X t r → StrictWholeEnvy v X r D →
    ¬ StrictWholeEnvy v X t D → value v B (X D) < v B e →
    ∀ a b, a ∈ (X t).erase m → b ∈ (X t).erase m → a ≠ b →
    (X t).erase m = {a,b} →
    value v D (X D) < v D a + v D q →
    (value v r (X D) < v r p + v r x ∨
     value v r (X D) < v r p + v r b) → HasCompleteEFX v

def SafeTwoBareIndirectPriceTarget : Prop :=
  ∀ {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x p q m : Good},
    Nonnegative v → (∀ i, Favorite v i e) → IsLocalFloor v e f →
    EightMaximum v e f X r t x → SeedSource v X t →
    B ≠ r → B ≠ t → SeedSource v X B →
    D ≠ r → D ≠ t → B ≠ D →
    X B = {p,q} → p ≠ q → v B x ≤ v B q →
    (∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i)) →
    m ∈ X t →
    value v B (X B) < value v B (insert x ((X t).erase m)) →
    MarkDebt v X x B r p →
    StrictWholeEnvy v X t D → StrictWholeEnvy v X D r →
    v t e ≤ value v t (X t) → value v B (X D) < v B e →
    ∀ a ∈ (X t).erase m, value v t (X D) < v t q + v t a →
      HasCompleteEFX v

private theorem actual_refund_head_witness
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B : Agent} {x q m a : Good} {i : Agent} {z : ℝ}
    (hm : EightMaximum v e f X r t x)
    (hBt : B ≠ t) (hq : q ∈ X B) (hmT : m ∈ X t)
    (ha : a ∈ (X t).erase m) (hdebt : z < v i q + v i a) :
    ¬ HeadBound v i (insert q ((X t).erase m)) z := by
  intro hhead
  have hTcard : (X t).card = 3 := by simpa using hm.state.sizes t hm.state.triple_ne
  have hHcard : ((X t).erase m).card = 2 := by
    rw [Finset.card_erase_of_mem hmT, hTcard]
  obtain ⟨b, hab, hF⟩ := Seven.pair_repr ((X t).erase m) hHcard ha
  have hbF : b ∈ (X t).erase m := by simp [hF]
  have hb : b ∈ insert q ((X t).erase m) := Finset.mem_insert_of_mem hbF
  have hqT : q ∉ X t := by
    intro hh
    exact hBt (hm.state.inventory.owner_unique hq hh)
  have hqa : q ≠ a := by
    intro hh
    exact hqT (hh.symm ▸ Finset.mem_of_mem_erase ha)
  have hqb : q ≠ b := by
    intro hh
    exact hqT (hh.symm ▸ Finset.mem_of_mem_erase hbF)
  have hset : (insert q ((X t).erase m)).erase b = ({q,a} : Finset Good) := by
    rw [Finset.erase_insert_of_ne hqb, hF]
    ext c <;> simp [hab] <;> aesop
  have hh := hhead b hb
  rw [hset, bare_static_pair_value v i hqa] at hh
  exact (not_lt_of_ge hh) hdebt

theorem safeTwoBareNonsource_of_two_price_leaves
    (directFinish : SafeTwoBareDirectInvoiceTarget)
    (indirectFinish : SafeTwoBareIndirectPriceTarget) :
    SafeTwoBareNonsourceTarget := by
  intro v e f X r t B x p q m hn he hf hm hT hBr hBt hB
    hP hpq hstrict hmixed hmT hcrop hpair hpath
    σ hσr hσB hmove i hiB hir hiBare hNonsource a ha hdebt
  let D := σ i
  have hDt : D ≠ t := by
    intro hh
    exact hir (σ.injective (hh.trans hσr.symm))
  have hDr : D ≠ r := by
    intro hh
    apply hiBare
    apply σ.injective
    simpa using hh
  have hDB : D ≠ B := by
    intro hh
    exact hiB (σ.injective (hh.trans hσB.symm))
  have hroles := four_agent_roles_exhaust t B r D hBt.symm hm.state.triple_ne
    hDt.symm hBr hDB.symm hDr.symm
  have hq : q ∈ X B := by simp [hP]
  have hBF : v B e ≤ value v B (X B) :=
    SafeTwoBareNonsourcePro.pair_owner_funded_of_bare_debt hn hf hm hBr hBt hpair
  rcases hroles i with hAi | hBi | hCi | hDi
  · have hσt : σ t = D := congrArg σ hAi.symm
    have hσD : σ D = r := by
      rcases hroles (σ D) with hh | hh | hh | hh
      · exact False.elim (hDr (σ.injective (hh.trans hσr.symm)))
      · exact False.elim (hDB (σ.injective (hh.trans hσB.symm)))
      · exact hh
      · exact False.elim (hDt (σ.injective (hh.trans hσt.symm)))
    have hAD : StrictWholeEnvy v X t D := by
      simpa only [hσt] using hmove t hm.state.triple_ne
        (by rw [hσt]; exact hDt)
    have hDC : StrictWholeEnvy v X D r := by
      simpa only [hσD] using hmove D hDr (by rw [hσD]; exact hDr.symm)
    have hdebt' : value v t (X D) < v t q + v t a := by
      change value v i (X D) < v i q + v i a at hdebt
      simpa only [hAi] using hdebt
    by_cases hscope : value v t (X t) < v t e ∨ v B e ≤ value v B (X D)
    · exact hm.complete_of_safe_two_bare_via_pair_q_veto_scoped
        hn he hf hT hBr hBt hB hmixed hmT hcrop hpair hpath
        hDr hDt hDB.symm hAD hDC hP hpq
        (actual_refund_head_witness hm hBt hq hmT ha hdebt') hscope
    exact indirectFinish hn he hf hm hT hBr hBt hB hDr hDt hDB.symm
      hP hpq hstrict hmixed hmT hcrop hpair hAD hDC
      (le_of_not_gt (fun h => hscope (Or.inl h)))
      (lt_of_not_ge (fun h => hscope (Or.inr h))) a ha hdebt'
  · exact False.elim (hiB hBi)
  · exact False.elim (hir hCi)
  · have hσi : σ i = i := hDi.symm
    have hσD : σ D = D := by rwa [← hDi]
    have hσt : σ t = r := by
      have htfix : σ t ≠ t := by
        intro hh
        exact hm.state.triple_ne (σ.injective (hh.trans hσr.symm))
      rcases hroles (σ t) with hh | hh | hh | hh
      · exact False.elim (htfix hh)
      · exact False.elim (hBt (σ.injective (hh.trans hσB.symm)).symm)
      · exact hh
      · exact False.elim (hDt (σ.injective (hh.trans hσD.symm)).symm)
    have hAC : StrictWholeEnvy v X t r := by
      simpa only [hσt] using hmove t hm.state.triple_ne
        (by rw [hσt]; exact hm.state.triple_ne.symm)
    have hdebt' : value v D (X D) < v D q + v D a := by
      change value v i (X D) < v i q + v i a at hdebt
      simpa only [hDi] using hdebt
    by_cases hscope : StrictWholeEnvy v X t D ∨ v B e ≤ value v B (X D)
    · exact hm.complete_safe_two_bare_direct_if_q_transfer hn he hf
        hBr hBt hDr hDt hDB.symm hP hpq (Finset.mem_of_mem_erase ha)
        hpair hAC hdebt' hscope
    have hCD : StrictWholeEnvy v X r D := by
      by_contra! hh
      apply hNonsource
      intro j hj
      rcases hroles j with hjt | hjB | hjr | hjD
      · subst j
        exact hscope (Or.inl hj)
      · subst j
        exact hscope (Or.inr (hBF.trans hj.le))
      · subst j
        exact hh hj
      · subst j
        exact lt_irrefl _ hj
    rcases hm.safe_two_bare_direct_q_veto_reduction hn he hf hT hBr hBt hB
        hmixed hmT hcrop hpair hpath hDr hDt hDB.symm hAC hCD hP hpq
        (actual_refund_head_witness hm hBt hq hmT ha hdebt') with hfull | hprice
    · exact hfull
    obtain ⟨a',b',ha',hb',hab',hF,hD',hC'⟩ := hprice
    exact directFinish hn he hf hm hT hBr hBt hB hDr hDt hDB.symm hP hpq
      hstrict hmixed hmT hcrop hpair hAC hCD
      (fun h => hscope (Or.inl h)) (lt_of_not_ge (fun h => hscope (Or.inr h)))
      a' b' ha' hb' hab' hF hD' hC'

#print axioms EightMaximum.complete_safe_two_bare_direct_if_q_transfer
#print axioms safeTwoBareNonsource_of_two_price_leaves

end Pro4AllShared
