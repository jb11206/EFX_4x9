import Pro4AllShared.Threshold
import Pro4AllShared.Basic

/-!
# Same-sponsor minimum-five: unique marked cutter and the unmarked-six portal

Pinned asymmetric-threshold-master route. All support sizes are physical;
equal sponsors are included in minimum-width tests.
UNCHECKED with Lean 4.36.0 / the required Mathlib pin.
-/

namespace Pro4AllShared
open EFXFourThird EFXThirdMethod.Foundation

def MarkedFive (v : Valuation) (f : Agent → ℝ) (L : Finset Good) (a : Agent) : Prop :=
  ∃ P Q, PaidBanks v f L a a P Q ∧ P.card + Q.card = 5

theorem markedFive_pair_triple
    {v : Valuation} {e h : Good} {o a : Agent} {f : Agent → ℝ}
    (ctx : AsymmetricContext v e h o f)
    (hm : MarkedFive v f (thresholdResidue e h) a) :
    ∃ P Q, PaidBanks v f (thresholdResidue e h) a a P Q ∧
      P.card = 2 ∧ Q.card = 3 := by
  obtain ⟨P, Q, hb, hw⟩ := hm
  have hP := strictPaid_card_at_least_two (threshold_floor_nonnegative ctx a)
    (fun g hg => ctx.atom_bound a g ((mem_thresholdResidue e h g).mp hg).1)
    hb.1 hb.2.2.2.1
  have hQ := strictPaid_card_at_least_two (threshold_floor_nonnegative ctx a)
    (fun g hg => ctx.atom_bound a g ((mem_thresholdResidue e h g).mp hg).1)
    hb.2.1 hb.2.2.2.2
  by_cases hp : P.card = 2
  · exact ⟨P, Q, hb, hp, by omega⟩
  · exact ⟨Q, P, paidBanks_swap hb, by omega, by omega⟩

/-- The actual overlapping-pair replacement in the minimum-five paragraph.
It uses original weak price comparison p <= q or q <= p; no perturbation. -/
theorem markedFive_pair_triple_unique
    {v : Valuation} {f : Agent → ℝ} {L P Q U V : Finset Good}
    {a b : Agent}
    (hmin : MinimumPaidWidth v f L 5)
    (hsame : ∀ i j S T, PaidBanks v f L i j S T →
      S.card + T.card = 5 → i = j)
    (ha : PaidBanks v f L a a P Q) (hP : P.card = 2) (hQ : Q.card = 3)
    (hb : PaidBanks v f L b b U V) (hU : U.card = 2) (hV : V.card = 3) :
    a = b := by
  classical
  by_contra hab
  have hPU : ¬ Disjoint P U := by
    intro hd
    have hm := hmin.2 a b P U
      ⟨ha.1, hb.1, hd, ha.2.2.2.1, hb.2.2.2.1⟩
    omega
  have hneq : P ≠ U := by
    intro heq
    have hd : Disjoint P V := by simpa [heq] using hb.2.2.1
    exact hab (hsame a b P V
      ⟨ha.1, hb.2.1, hd, ha.2.2.2.1, hb.2.2.2.2⟩ (by omega))
  have hex : ∃ r, r ∈ P ∧ r ∈ U := by
    by_contra he
    apply hPU
    apply Finset.disjoint_left.mpr
    intro r hrP hrU
    exact he ⟨r, hrP, hrU⟩
  obtain ⟨r, hrP, hrU⟩ := hex
  have hPe : (P.erase r).card = 1 := by rw [Finset.card_erase_of_mem hrP, hP]
  have hUe : (U.erase r).card = 1 := by rw [Finset.card_erase_of_mem hrU, hU]
  obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hPe
  obtain ⟨q, hq⟩ := Finset.card_eq_one.mp hUe
  have hpE : p ∈ P.erase r := by simp [hp]
  have hqE : q ∈ U.erase r := by simp [hq]
  have hpP : p ∈ P := Finset.mem_of_mem_erase hpE
  have hqU : q ∈ U := Finset.mem_of_mem_erase hqE
  have hpr : p ≠ r := (Finset.mem_erase.mp hpE).1
  have hqr : q ≠ r := (Finset.mem_erase.mp hqE).1
  have hPf : P = {r, p} := by
    calc
      P = insert r (P.erase r) := (Finset.insert_erase hrP).symm
      _ = {r, p} := by rw [hp]
  have hUf : U = {r, q} := by
    calc
      U = insert r (U.erase r) := (Finset.insert_erase hrU).symm
      _ = {r, q} := by rw [hq]
  have hpq : p ≠ q := by
    intro heq
    exact hneq (by rw [hPf, hUf, heq])
  have hrQ : r ∉ Q := Finset.disjoint_left.mp ha.2.2.1 hrP
  have hpQ : p ∉ Q := Finset.disjoint_left.mp ha.2.2.1 hpP
  have hqQ : q ∈ Q := by
    by_contra hqN
    have hd : Disjoint U Q := by
      apply Finset.disjoint_left.mpr
      intro z hz hzQ
      rw [hUf] at hz
      rcases Finset.mem_insert.mp hz with hzr | hzq
      · exact hrQ (hzr ▸ hzQ)
      · exact hqN ((Finset.mem_singleton.mp hzq) ▸ hzQ)
    have hba := hsame b a U Q
      ⟨hb.1, ha.2.1, hd, hb.2.2.2.1, ha.2.2.2.2⟩ (by omega)
    exact hab hba.symm
  by_cases hprice : v a q ≤ v a p
  · let Q' := insert p (Q.erase q)
    have hpN : p ∉ Q.erase q := fun hz => hpQ (Finset.mem_of_mem_erase hz)
    have hsub : Q' ⊆ L := by
      intro z hz
      rcases Finset.mem_insert.mp hz with hzp | hz
      · exact hzp.symm ▸ ha.1 hpP
      · exact ha.2.1 (Finset.mem_of_mem_erase hz)
    have hcard : Q'.card = 3 := by
      dsimp [Q']
      rw [Finset.card_insert_of_notMem hpN, Finset.card_erase_of_mem hqQ, hQ]
    have hpay : StrictPaid v f a Q' := by
      have hold : f a < value v a Q := ha.2.2.2.2
      have hsum := value_erase v a q Q hqQ
      have hnew : value v a Q' = v a p + value v a (Q.erase q) :=
        value_insert v a p (Q.erase q) hpN
      dsimp [StrictPaid]
      linarith
    have hdis : Disjoint Q' U := by
      apply Finset.disjoint_left.mpr
      intro z hz hzU
      rw [hUf] at hzU
      rcases Finset.mem_insert.mp hz with hzp | hzQ
      · subst z
        simp [hpr, hpq] at hzU
      · rcases Finset.mem_insert.mp hzU with hzr | hzq
        · exact hrQ (hzr ▸ Finset.mem_of_mem_erase hzQ)
        · exact (Finset.mem_erase.mp hzQ).1 (Finset.mem_singleton.mp hzq)
    exact hab (hsame a b Q' U
      ⟨hsub, hb.1, hdis, hpay, hb.2.2.2.1⟩ (by omega))
  · have hprice' : v a p < v a q := lt_of_not_ge hprice
    have hpay : StrictPaid v f a U := by
      have hold : f a < value v a P := ha.2.2.2.1
      have hvP : value v a P = v a r + v a p := by simp [hPf, value, hpr.symm]
      have hvU : value v a U = v a r + v a q := by simp [hUf, value, hqr.symm]
      dsimp [StrictPaid]
      linarith
    exact hab (hsame a b U V
      ⟨hb.1, hb.2.1, hb.2.2.1, hpay, hb.2.2.2.2⟩ (by omega))

theorem markedFive_unique
    {v : Valuation} {e h : Good} {o : Agent} {f : Agent → ℝ}
    (ctx : AsymmetricContext v e h o f)
    (hmin : MinimumPaidWidth v f (thresholdResidue e h) 5)
    (hsame : ∀ i j P Q, PaidBanks v f (thresholdResidue e h) i j P Q →
      P.card + Q.card = 5 → i = j)
    {a b : Agent} (ha : MarkedFive v f (thresholdResidue e h) a)
    (hb : MarkedFive v f (thresholdResidue e h) b) : a = b := by
  obtain ⟨P, Q, hPQ, hP, hQ⟩ := markedFive_pair_triple ctx ha
  obtain ⟨U, V, hUV, hU, hV⟩ := markedFive_pair_triple ctx hb
  exact markedFive_pair_triple_unique hmin hsame hPQ hP hQ hUV hU hV

/-- Two distinct unmarked sponsors of total width six pay every actual
head. A charged head would make a distinct width-five system or mark
the other sponsor at width five. -/
theorem unmarked_six_heads
    {v : Valuation} {f : Agent → ℝ} {L P Q : Finset Good}
    (hsame : ∀ i j S T, PaidBanks v f L i j S T →
      S.card + T.card = 5 → i = j)
    {a b : Agent} (hb : PaidBanks v f L a b P Q)
    (hw : P.card + Q.card = 6)
    (ha : ¬ MarkedFive v f L a) (hbN : ¬ MarkedFive v f L b) :
    (∀ i, HeadBound v i P (f i)) ∧ (∀ i, HeadBound v i Q (f i)) := by
  have first {a b : Agent} {P Q : Finset Good}
      (hb : PaidBanks v f L a b P Q) (hw : P.card + Q.card = 6)
      (hbN : ¬ MarkedFive v f L b) : ∀ i, HeadBound v i P (f i) := by
    intro i x hx
    by_contra hcap
    have hpaid : StrictPaid v f i (P.erase x) := lt_of_not_ge hcap
    have hsub : P.erase x ⊆ L := fun z hz => hb.1 (Finset.mem_of_mem_erase hz)
    have hdis : Disjoint (P.erase x) Q := by
      apply Finset.disjoint_left.mpr
      intro z hz hzQ
      exact Finset.disjoint_left.mp hb.2.2.1 (Finset.mem_of_mem_erase hz) hzQ
    have hc : (P.erase x).card + Q.card = 5 := by
      rw [Finset.card_erase_of_mem hx]
      have hp := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    have hnew : PaidBanks v f L i b (P.erase x) Q :=
      ⟨hsub, hb.2.1, hdis, hpaid, hb.2.2.2.2⟩
    have hib : i = b := hsame i b (P.erase x) Q hnew hc
    subst i
    exact hbN ⟨P.erase x, Q, hnew, hc⟩
  exact ⟨first hb hw hbN, first (paidBanks_swap hb) (by omega) ha⟩

theorem unmarked_six_complete
    {v : Valuation} {e h : Good} {o : Agent} {f : Agent → ℝ}
    (ctx : AsymmetricContext v e h o f)
    (hsame : ∀ i j S T, PaidBanks v f (thresholdResidue e h) i j S T →
      S.card + T.card = 5 → i = j)
    {a b : Agent} {P Q : Finset Good}
    (hb : PaidBanks v f (thresholdResidue e h) a b P Q)
    (hw : P.card + Q.card = 6) (hab : a ≠ b)
    (ha : ¬ MarkedFive v f (thresholdResidue e h) a)
    (hbN : ¬ MarkedFive v f (thresholdResidue e h) b) :
    HasCompleteEFX v := by
  obtain ⟨hP, hQ⟩ := unmarked_six_heads hsame hb hw ha hbN
  exact complete_of_distinct_large_banks ctx hb hab (by omega) hP hQ

end Pro4AllShared
