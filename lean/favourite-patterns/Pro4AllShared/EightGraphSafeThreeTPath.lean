import Pro4AllShared.EightGraphPairs
import Pro4AllShared.EightRelabel
import Pro4AllShared.EightSafeGeometry
import Pro4AllShared.EightGraphSafeOne

/-! The globally safe three-source T-path circuit in the local-eight
completion. Refund prices are tested at the actual other row, rather
than assumed to stay below the free good under every valuation. -/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

set_option maxRecDepth 2500
set_option maxHeartbeats 2500000

/- The physical naming proof is the local specialization of EightGraphLabels.
Keeping it private avoids importing the unrelated nonsource cash chapters.
-/
private theorem tPath_strictWholeEnvy_relabel_iff
    (ρ : Equiv.Perm Agent) (γ : Equiv.Perm Good)
    (v : Valuation) (X : Agent → Finset Good) (i j : Agent) :
    StrictWholeEnvy (relabelValuation ρ γ v) (relabelAllocation ρ γ X) i j ↔
      StrictWholeEnvy v X (ρ i) (ρ j) := by
  unfold StrictWholeEnvy relabelAllocation
  rw [value_relabel_bundle, value_relabel_bundle]

private theorem tPath_seedSource_relabel_iff
    (ρ : Equiv.Perm Agent) (γ : Equiv.Perm Good)
    (v : Valuation) (X : Agent → Finset Good) (s : Agent) :
    SeedSource (relabelValuation ρ γ v) (relabelAllocation ρ γ X) s ↔
      SeedSource v X (ρ s) := by
  constructor
  · intro hs i hi
    exact hs (ρ.symm i) ((tPath_strictWholeEnvy_relabel_iff ρ γ v X (ρ.symm i) s).mpr
      (by simpa using hi))
  · intro hs i hi
    exact hs (ρ i) ((tPath_strictWholeEnvy_relabel_iff ρ γ v X i s).mp hi)

private theorem tPath_physical_triple_repr_at
    (T : Finset Good) (hT : T.card = 3) {m : Good} (hm : m ∈ T) :
    ∃ k z, m ≠ k ∧ m ≠ z ∧ k ≠ z ∧ T = {m,k,z} := by
  classical
  have hrem : (T.erase m).card = 2 := by rw [Finset.card_erase_of_mem hm, hT]
  obtain ⟨k, hk⟩ := Finset.card_pos.mp (show 0 < (T.erase m).card by rw [hrem]; omega)
  obtain ⟨z, hkz, hpair⟩ := Seven.pair_repr (T.erase m) hrem hk
  have hz : z ∈ T.erase m := by simp [hpair]
  refine ⟨k, z, (Finset.mem_erase.mp hk).1.symm,
    (Finset.mem_erase.mp hz).1.symm, hkz, ?_⟩
  calc
    T = insert m (T.erase m) := (Finset.insert_erase hm).symm
    _ = {m,k,z} := by rw [hpair]

private theorem tPath_exists_triple_pair_labeling
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x m p a : Good}
    (h8 : LocalEight v e f X r t x)
    (hBr : B ≠ r) (hBt : B ≠ t) (hDr : D ≠ r) (hDt : D ≠ t) (hBD : B ≠ D)
    (hmT : m ∈ X t) (hpB : p ∈ X B) (haD : a ∈ X D) :
    ∃ ρ : Equiv.Perm Agent, ∃ γ : Equiv.Perm Good,
      ρ 0 = t ∧ ρ 1 = B ∧ ρ 2 = r ∧ ρ 3 = D ∧
      γ 0 = e ∧ γ 1 = m ∧ γ 4 = p ∧ γ 6 = a ∧ γ 8 = x ∧
      relabelAllocation ρ γ X = safeOld := by
  classical
  have hBCard : (X B).card = 2 := by simpa [hBt] using h8.sizes B hBr
  have hDCard : (X D).card = 2 := by simpa [hDt] using h8.sizes D hDr
  have hTCard : (X t).card = 3 := by simpa using h8.sizes t h8.triple_ne
  obtain ⟨q, hpq, hP⟩ := Seven.pair_repr (X B) hBCard hpB
  obtain ⟨b, hab, hQ⟩ := Seven.pair_repr (X D) hDCard haD
  obtain ⟨k, z, hmk, hmz, hkz, hT⟩ := tPath_physical_triple_repr_at (X t) hTCard hmT
  have heX : e ∈ X r := by simp [h8.bare]
  have hk : k ∈ X t := by simp [hT]
  have hz : z ∈ X t := by simp [hT]
  have hq : q ∈ X B := by simp [hP]
  have hb : b ∈ X D := by simp [hQ]
  have hroles := four_agent_roles_exhaust t B r D hBt.symm h8.triple_ne hDt.symm
    hBr hBD hDr.symm
  let rowMap : Agent → Agent := ![t,B,r,D]
  have rowInj : Function.Injective rowMap := by
    intro i j hij
    have htr : t ≠ r := h8.triple_ne
    have hrt : r ≠ t := htr.symm
    fin_cases i <;> fin_cases j <;> simp_all [rowMap, ne_comm]
  have rowSurj : Function.Surjective rowMap := by
    intro i
    rcases hroles i with hh | hh | hh | hh
    · exact ⟨0, by simpa [rowMap] using hh.symm⟩
    · exact ⟨1, by simpa [rowMap] using hh.symm⟩
    · exact ⟨2, by simpa [rowMap] using hh.symm⟩
    · exact ⟨3, by simpa [rowMap] using hh.symm⟩
  let ρ : Equiv.Perm Agent := Equiv.ofBijective rowMap ⟨rowInj, rowSurj⟩
  have ρ0 : ρ 0 = t := rfl
  have ρ1 : ρ 1 = B := rfl
  have ρ2 : ρ 2 = r := rfl
  have ρ3 : ρ 3 = D := rfl
  have neq_0_1 : e ≠ m := by
    intro hh
    exact h8.triple_ne.symm
      (h8.inventory.owner_unique heX (hh.symm ▸ hmT))
  have neq_0_2 : e ≠ k := by
    intro hh
    exact h8.triple_ne.symm
      (h8.inventory.owner_unique heX (hh.symm ▸ hk))
  have neq_0_3 : e ≠ z := by
    intro hh
    exact h8.triple_ne.symm
      (h8.inventory.owner_unique heX (hh.symm ▸ hz))
  have neq_0_4 : e ≠ p := by
    intro hh
    exact hBr.symm
      (h8.inventory.owner_unique heX (hh.symm ▸ hpB))
  have neq_0_5 : e ≠ q := by
    intro hh
    exact hBr.symm
      (h8.inventory.owner_unique heX (hh.symm ▸ hq))
  have neq_0_6 : e ≠ a := by
    intro hh
    exact hDr.symm
      (h8.inventory.owner_unique heX (hh.symm ▸ haD))
  have neq_0_7 : e ≠ b := by
    intro hh
    exact hDr.symm
      (h8.inventory.owner_unique heX (hh.symm ▸ hb))
  have neq_0_8 : e ≠ x := by simpa using h8.inventory.not_free_of_mem heX
  have neq_1_2 : m ≠ k := hmk
  have neq_1_3 : m ≠ z := hmz
  have neq_1_4 : m ≠ p := by
    intro hh
    exact hBt.symm
      (h8.inventory.owner_unique hmT (hh.symm ▸ hpB))
  have neq_1_5 : m ≠ q := by
    intro hh
    exact hBt.symm
      (h8.inventory.owner_unique hmT (hh.symm ▸ hq))
  have neq_1_6 : m ≠ a := by
    intro hh
    exact hDt.symm
      (h8.inventory.owner_unique hmT (hh.symm ▸ haD))
  have neq_1_7 : m ≠ b := by
    intro hh
    exact hDt.symm
      (h8.inventory.owner_unique hmT (hh.symm ▸ hb))
  have neq_1_8 : m ≠ x := by simpa using h8.inventory.not_free_of_mem hmT
  have neq_2_3 : k ≠ z := hkz
  have neq_2_4 : k ≠ p := by
    intro hh
    exact hBt.symm
      (h8.inventory.owner_unique hk (hh.symm ▸ hpB))
  have neq_2_5 : k ≠ q := by
    intro hh
    exact hBt.symm
      (h8.inventory.owner_unique hk (hh.symm ▸ hq))
  have neq_2_6 : k ≠ a := by
    intro hh
    exact hDt.symm
      (h8.inventory.owner_unique hk (hh.symm ▸ haD))
  have neq_2_7 : k ≠ b := by
    intro hh
    exact hDt.symm
      (h8.inventory.owner_unique hk (hh.symm ▸ hb))
  have neq_2_8 : k ≠ x := by simpa using h8.inventory.not_free_of_mem hk
  have neq_3_4 : z ≠ p := by
    intro hh
    exact hBt.symm
      (h8.inventory.owner_unique hz (hh.symm ▸ hpB))
  have neq_3_5 : z ≠ q := by
    intro hh
    exact hBt.symm
      (h8.inventory.owner_unique hz (hh.symm ▸ hq))
  have neq_3_6 : z ≠ a := by
    intro hh
    exact hDt.symm
      (h8.inventory.owner_unique hz (hh.symm ▸ haD))
  have neq_3_7 : z ≠ b := by
    intro hh
    exact hDt.symm
      (h8.inventory.owner_unique hz (hh.symm ▸ hb))
  have neq_3_8 : z ≠ x := by simpa using h8.inventory.not_free_of_mem hz
  have neq_4_5 : p ≠ q := hpq
  have neq_4_6 : p ≠ a := by
    intro hh
    exact hBD
      (h8.inventory.owner_unique hpB (hh.symm ▸ haD))
  have neq_4_7 : p ≠ b := by
    intro hh
    exact hBD
      (h8.inventory.owner_unique hpB (hh.symm ▸ hb))
  have neq_4_8 : p ≠ x := by simpa using h8.inventory.not_free_of_mem hpB
  have neq_5_6 : q ≠ a := by
    intro hh
    exact hBD
      (h8.inventory.owner_unique hq (hh.symm ▸ haD))
  have neq_5_7 : q ≠ b := by
    intro hh
    exact hBD
      (h8.inventory.owner_unique hq (hh.symm ▸ hb))
  have neq_5_8 : q ≠ x := by simpa using h8.inventory.not_free_of_mem hq
  have neq_6_7 : a ≠ b := hab
  have neq_6_8 : a ≠ x := by simpa using h8.inventory.not_free_of_mem haD
  have neq_7_8 : b ≠ x := by simpa using h8.inventory.not_free_of_mem hb

  let goodMap : Good → Good := ![e,m,k,z,p,q,a,b,x]
  have goodInj : Function.Injective goodMap := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [goodMap]
  have goodSurj : Function.Surjective goodMap := by
    intro g
    by_cases hgx : g = x
    · exact ⟨8, by simpa [goodMap] using hgx.symm⟩
    · obtain ⟨i, hi, _⟩ := h8.inventory.owned g (by simpa using hgx)
      rcases hroles i with hh | hh | hh | hh
      · subst i
        have hmem : g = m ∨ g = k ∨ g = z := by simpa [hT] using hi
        rcases hmem with hg | hg | hg
        · exact ⟨1, by simpa [goodMap] using hg.symm⟩
        · exact ⟨2, by simpa [goodMap] using hg.symm⟩
        · exact ⟨3, by simpa [goodMap] using hg.symm⟩
      · subst i
        have hmem : g = p ∨ g = q := by simpa [hP] using hi
        rcases hmem with hg | hg
        · exact ⟨4, by simpa [goodMap] using hg.symm⟩
        · exact ⟨5, by simpa [goodMap] using hg.symm⟩
      · subst i
        have hg : g = e := by simpa [h8.bare] using hi
        exact ⟨0, by simpa [goodMap] using hg.symm⟩
      · subst i
        have hmem : g = a ∨ g = b := by simpa [hQ] using hi
        rcases hmem with hg | hg
        · exact ⟨6, by simpa [goodMap] using hg.symm⟩
        · exact ⟨7, by simpa [goodMap] using hg.symm⟩
  let γ : Equiv.Perm Good := Equiv.ofBijective goodMap ⟨goodInj, goodSurj⟩
  have γ0 : γ 0 = e := rfl
  have γ1 : γ 1 = m := rfl
  have γ2 : γ 2 = k := rfl
  have γ3 : γ 3 = z := rfl
  have γ4 : γ 4 = p := rfl
  have γ5 : γ 5 = q := rfl
  have γ6 : γ 6 = a := rfl
  have γ7 : γ 7 = b := rfl
  have γ8 : γ 8 = x := rfl
  have hmaps : ∀ i, (safeOld i).image γ = X (ρ i) := by
    intro i
    fin_cases i <;>
      simp [safeOld, ρ0, ρ1, ρ2, ρ3, γ0, γ1, γ2, γ3, γ4, γ5, γ6,
        γ7, hP, hQ, hT, h8.bare]
  have hAlloc : relabelAllocation ρ γ X = safeOld := by
    funext i
    ext g
    change g ∈ (X (ρ i)).image γ.symm ↔ g ∈ safeOld i
    rw [mem_image_symm_iff, ← hmaps i]
    constructor
    · intro hg
      obtain ⟨z, hz, hzg⟩ := Finset.mem_image.mp hg
      simpa only [γ.injective hzg] using hz
    · intro hg
      exact Finset.mem_image.mpr ⟨g, hg, rfl⟩
  exact ⟨ρ, γ, ρ0, ρ1, ρ2, ρ3, γ0, γ1, γ4, γ6, γ8, hAlloc⟩

private theorem tPath_recut_replacement_eight
    {v : Valuation} {f : Agent → ℝ}
    {Y : Agent → Finset Good} {r t : Agent} {m : Good}
    (hn : Nonnegative v) (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8) (hmix : SafeMixed v)
    (hmT : m ∈ ({1,2,3} : Finset Good))
    (hdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j))
    (hbare : Y r = {0}) (htr : t ≠ r)
    (hsizes : ∀ i, i ≠ r → (Y i).card = if i = t then 3 else 2)
    (hpacket : Y t = insert 8 (({1,2,3} : Finset Good).erase m))
    (hmono : ∀ i, value v i (safeOld i) ≤ value v i (Y i)) :
    ∃ x, LocalEight v 0 f Y r t x := by
  apply safe_eight_of_receipt_heads hn hf hdis hbare htr hsizes
    (fun i => (hm.state.floor i).trans (hmono i))
  intro i _
  rw [hpacket]
  exact headBound_mono_budget (safe_replacement_triple_heads hm hmix hmT i) (hmono i)

private theorem tPath_direct
    {v : Valuation} {X : Agent → Finset Good} {r t : Agent}
    (hs : ∀ i, i ≠ r → SeedSource v X i)
    (path : Relation.TransGen (StrictWholeEnvy v X) t r) :
    StrictWholeEnvy v X t r := by
  cases path with
  | single h => exact h
  | @tail j _ hp hl =>
    by_cases hj : j = r
    · subst j
      exact False.elim (lt_irrefl _ hl)
    · exact False.elim (seedSource_no_transGen (hs j hj) t hp)

private theorem tPath_relabel_crop
    (ρ : Equiv.Perm Agent) (γ : Equiv.Perm Good)
    (v : Valuation) (X : Agent → Finset Good) (i j : Agent) (g a : Good) :
    value (relabelValuation ρ γ v) i
        (insert g ((relabelAllocation ρ γ X j).erase a)) =
      value v (ρ i) (insert (γ g) ((X (ρ j)).erase (γ a))) := by
  have hset : insert g ((relabelAllocation ρ γ X j).erase a) =
      (insert (γ g) ((X (ρ j)).erase (γ a))).image γ.symm := by
    rw [Finset.image_insert, Equiv.symm_apply_apply]
    exact congrArg (insert g) (image_symm_erase γ (X (ρ j)) a)
  rw [hset, value_relabel_bundle]

theorem safe_three_t_path_normal
    {v : Valuation} {f : Agent → ℝ}
    (hn : Nonnegative v) (he : ∀ i, Favorite v i (0 : Good))
    (hf : IsLocalFloor v 0 f)
    (hm : EightMaximum v 0 f safeOld 2 0 8)
    (hD : SeedSource v safeOld 3)
    (hmixed : SafeMixed v)
    (hAC : StrictWholeEnvy v safeOld 0 2)
    (hDT : value v 3 ({6,7} : Finset Good) < value v 3 {2,3,8})
    (hDB : value v 1 ({4,5} : Finset Good) < v 1 6 + v 1 8)
    (hBC : v 2 0 < v 2 4 + v 2 8) : HasCompleteEFX v := by
  classical
  have a : v 0 1 + v 0 2 + v 0 3 < v 0 0 := by
    simpa [StrictWholeEnvy, safeOld, value, add_assoc] using hAC
  have b : v 1 4 + v 1 5 < v 1 6 + v 1 8 := by simpa [value] using hDB
  have d : v 3 6 + v 3 7 < v 3 2 + v 3 3 + v 3 8 := by
    simpa [value, add_assoc] using hDT
  have db : v 1 6 + v 1 7 ≤ v 1 4 + v 1 5 := by
    simpa [StrictWholeEnvy, safeOld, value] using le_of_not_gt (hD 1)
  have bd : v 1 7 < v 1 8 := by linarith
  have bRefund : v 1 8 ≤ v 1 5 :=
    hm.pair_free_price_le_atom hn hf (by decide : (1 : Agent) ≠ 2)
      (by decide : (1 : Agent) ≠ 0) (by decide : (5 : Good) ∈ safeOld 1)
  have dRefund : v 3 8 ≤ v 3 7 :=
    hm.pair_free_price_le_atom hn hf (by decide : (3 : Agent) ≠ 2)
      (by decide : (3 : Agent) ≠ 0) (by decide : (7 : Good) ∈ safeOld 3)
  have hBdebt : MarkDebt v safeOld 8 1 2 4 := by
    refine ⟨by decide, by decide, ?_⟩
    simpa [safeOld, value] using hBC
  have hBF : v 1 0 ≤ v 1 4 + v 1 5 := by
    by_contra! bad
    apply hm.no_pair_debt_along_reach hn hf
      (by decide : (1 : Agent) ≠ 2) (by decide : (1 : Agent) ≠ 0) hBdebt
    apply Relation.ReflTransGen.single
    simpa [StrictWholeEnvy, safeOld, value] using bad
  have hKeep (Y : Agent → Finset Good)
      (hmono : ∀ i, value v i (safeOld i) ≤ value v i (Y i))
      (hZero : Y 0 = {0}) (hY : ∃ y, LocalEight v 0 f Y 0 3 y) :
      HasCompleteEFX v := by
    obtain ⟨y, hy⟩ := hY
    exact False.elim (hm.no_funded_gain hy
      (fun i hi => hi.trans (hmono i))
      (s := 0) (by simpa [safeOld, value, add_assoc] using a)
      (by simp [hZero, value]))
  by_cases high : v 2 8 ≤ v 2 7
  · let Y : Agent → Finset Good := ![{0},{6,5},{4,7},{2,3,8}]
    have hmono (i : Agent) : value v i (safeOld i) ≤ value v i (Y i) := by
      fin_cases i <;> norm_num [Y, safeOld, value] <;> linarith
    apply hKeep Y hmono (by rfl)
    exact tPath_recut_replacement_eight hn hf hm hmixed (Y := Y) (r := 0) (t := 3)
      (m := 1) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) hmono
  · have cq : v 2 7 ≤ v 2 8 := (lt_of_not_ge high).le
    by_cases hA : HeadBound v 0 ({2,3,7} : Finset Good) (v 0 0)
    · let Y : Agent → Finset Good := ![{0},{6,5},{4,8},{2,3,7}]
      have hmono (i : Agent) : value v i (safeOld i) ≤ value v i (Y i) := by
        fin_cases i <;> norm_num [Y, safeOld, value] <;> linarith
      have hPay (i : Agent) (hi : i = 1 ∨ i = 2) :
          HeadBound v i ({2,3,7} : Finset Good) (value v i (safeOld i)) := by
        have h2 := hmixed i 2 (by decide)
        have h3 := hmixed i 3 (by decide)
        have h23 := hm.state.efx i 0 1 (by decide)
        have h78 : v i 7 ≤ v i 8 := by
          rcases hi with h | h
          · subst i; exact bd.le
          · subst i; exact cq
        have h23set : (safeOld 0).erase 1 = ({2,3} : Finset Good) := by decide
        rw [h23set] at h23
        intro g hg
        have hg' : g = 2 ∨ g = 3 ∨ g = 7 := by simpa using hg
        rcases hg' with h | h | h
        · subst g
          rw [show ({2,3,7} : Finset Good).erase 2 = {3,7} by decide]
          simpa [value] using (show v i 3 + v i 7 ≤ value v i (safeOld i) by linarith)
        · subst g
          rw [show ({2,3,7} : Finset Good).erase 3 = {2,7} by decide]
          simpa [value] using (show v i 2 + v i 7 ≤ value v i (safeOld i) by linarith)
        · subst g
          rw [show ({2,3,7} : Finset Good).erase 7 = {2,3} by decide]
          exact h23
      apply hKeep Y hmono (by rfl)
      apply safe_eight_of_receipt_heads hn hf (Y := Y) (r := 0) (t := 3)
        (by decide) (by decide) (by decide) (by decide)
        (fun i => (hm.state.floor i).trans (hmono i))
      intro i hi
      fin_cases i
      · simpa [Y, value] using hA
      · exact headBound_mono_budget (hPay 1 (Or.inl rfl)) (hmono 1)
      · exact headBound_mono_budget (hPay 2 (Or.inr rfl)) (hmono 2)
      · exact False.elim (hi rfl)
    · have hBad : ∃ g ∈ ({2,3,7} : Finset Good),
          v 0 0 < value v 0 (({2,3,7} : Finset Good).erase g) := by
        by_contra! h
        exact hA h
      obtain ⟨g, hg, hp⟩ := hBad
      let Y : Agent → Finset Good :=
        ![({2,3,7} : Finset Good).erase g,{6,5},{4,8},{0}]
      have hdis : ∀ i j : Agent, i ≠ j → Disjoint (Y i) (Y j) := by
        fin_cases g <;> norm_num at hg <;> decide
      have hsizes : ∀ i : Agent, i ≠ 3 → (Y i).card = 2 := by
        fin_cases g <;> norm_num at hg <;> decide
      apply safe_all_e_seven_of_disjoint hn he hf hdis (r := 3)
        (by rfl) hsizes
      intro i
      fin_cases i
      · exact hp.le
      · norm_num [Y, value]
        linarith
      · norm_num [Y, value]
        linarith
      · simp [Y, value]

/-- The exact former `SafeZeroOneCompletion.threeTPath` obligation,
proved by an actual refund switch or a literal funded seven-state. -/
theorem safe_zero_one_three_t_path
    {v : Valuation} {e : Good} {f : Agent → ℝ}
    {X : Agent → Finset Good} {r t B D : Agent} {x p q m : Good}
    (hn : Nonnegative v)
    (he : ∀ i, Favorite v i e)
    (hf : IsLocalFloor v e f)
    (hm : EightMaximum v e f X r t x)
    (hT : SeedSource v X t)
    (hBr : B ≠ r) (hBt : B ≠ t) (hDr : D ≠ r) (hDt : D ≠ t)
    (hBD : B ≠ D)
    (hB : SeedSource v X B) (hD : SeedSource v X D)
    (hmixed : ∀ i a, a ∈ X t → v i a + v i x ≤ value v i (X i))
    (hmT : m ∈ X t)
    (hcrop : value v D (X D) < value v D (insert x ((X t).erase m)))
    (hDB : MarkDebt v X x D B q)
    (hBrDebt : MarkDebt v X x B r p)
    (hpath : Relation.TransGen (StrictWholeEnvy v X) t r) :
    HasCompleteEFX v := by
  classical
  have hroles := four_agent_roles_exhaust t B r D hBt.symm hm.state.triple_ne
    hDt.symm hBr hBD hDr.symm
  have hsource : ∀ i, i ≠ r → SeedSource v X i := by
    intro i hir
    rcases hroles i with hh | hh | hh | hh
    · simpa only [hh] using hT
    · simpa only [hh] using hB
    · exact False.elim (hir hh)
    · simpa only [hh] using hD
  have hAC := tPath_direct hsource hpath
  obtain ⟨ρ, γ, ρ0, ρ1, ρ2, ρ3, γ0, γ1, γ4, γ6, γ8, hAlloc⟩ :=
    tPath_exists_triple_pair_labeling hm.state hBr hBt hDr hDt hBD hmT
      hBrDebt.2.1 hDB.2.1
  have hAlloc' : relabelAllocation ρ γ X = safeOld := hAlloc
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
    simpa only [γe, γx, ρr, ρt, hAlloc'] using hm.relabel ρ γ
  have hD' : SeedSource w safeOld 3 := by
    have hh := (tPath_seedSource_relabel_iff ρ γ v X 3).mpr (by simpa only [ρ3] using hD)
    simpa only [hAlloc'] using hh
  have receipt (i : Agent) : value w i (safeOld i) = value v (ρ i) (X (ρ i)) := by
    simpa only [hAlloc'] using value_relabel_receipt ρ γ v X i
  have crop (i : Agent) : value w i ({2,3,8} : Finset Good) =
      value v (ρ i) (insert x ((X t).erase m)) := by
    have hh := tPath_relabel_crop ρ γ v X i 0 8 1
    have hset : insert (8 : Good) ((safeOld 0).erase 1) = {2,3,8} := by decide
    rw [hAlloc', hset, γ8, γ1, ρ0] at hh
    exact hh
  have mixed' : SafeMixed w := by
    intro i g hg
    have hg' : g ∈ relabelAllocation ρ γ X 0 := by
      simpa [hAlloc', safeOld] using hg
    have hgT : γ g ∈ X t := by
      simpa only [ρ0] using (mem_image_symm_iff γ (X (ρ 0)) g).mp hg'
    change v (ρ i) (γ g) + v (ρ i) (γ 8) ≤ value w i (safeOld i)
    rw [receipt, γ8]
    exact hmixed (ρ i) (γ g) hgT
  have hAC' : StrictWholeEnvy w safeOld 0 2 := by
    have hh : StrictWholeEnvy v X (ρ 0) (ρ 2) := by simpa only [ρ0, ρ2] using hAC
    simpa only [hAlloc'] using (tPath_strictWholeEnvy_relabel_iff ρ γ v X 0 2).mpr hh
  have hDT' : value w 3 ({6,7} : Finset Good) < value w 3 {2,3,8} := by
    have hr : value w 3 ({6,7} : Finset Good) = value v D (X D) := by
      simpa [safeOld, ρ3] using receipt 3
    rw [hr, crop, ρ3]
    exact hcrop
  have hDB' : value w 1 ({4,5} : Finset Good) < w 1 6 + w 1 8 := by
    have hr : value w 1 ({4,5} : Finset Good) = value v B (X B) := by
      simpa [safeOld, ρ1] using receipt 1
    rw [hr]
    simpa [w, relabelValuation, ρ1, γ6, γ8] using hDB.2.2
  have hBC' : w 2 0 < w 2 4 + w 2 8 := by
    simpa [w, relabelValuation, ρ2, γ0, γ4, γ8, hm.state.bare, value]
      using hBrDebt.2.2
  exact unrelabel_complete_efx ρ γ
    (safe_three_t_path_normal hn' he' hf' hm' hD' mixed' hAC' hDT' hDB' hBC')

end Pro4AllShared
