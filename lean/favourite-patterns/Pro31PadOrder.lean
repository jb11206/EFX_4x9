import Pro31TripleCaps

/-!
# Minority pad choices in balanced custody

Same-route source: the two pad-choice sections of the pinned custody
reduction. Physical cheapest omissions may coincide until the proved
strict minority order separates them.

STATUS: UNCHECKED; exact source checkpoint with no proof placeholders.
-/

namespace Pro31ThreeAgainstOne
open EFXThirdMethod.Foundation EFXFourThird
set_option maxHeartbeats 8000000
set_option maxRecDepth 3000

private theorem pad_value_mono {v : Valuation} (hn : Nonnegative v)
    (i : Agent) {S T : Finset Good} (hST : S ⊆ T) :
    value v i S ≤ value v i T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST (fun g _ _ => hn i g)

private theorem pad_complete_disjoint {X : Agent → Finset Good}
    (hc : Complete X) {i j : Agent} (hij : i ≠ j) :
    Disjoint (X i) (X j) := by
  apply Finset.disjoint_left.mpr
  intro g hi hj
  obtain ⟨k, _, hu⟩ := hc g
  exact hij ((hu i hi).trans (hu j hj).symm)

private theorem pad_small_head_bound {v : Valuation} (hn : Nonnegative v)
    (i : Agent) (S : Finset Good) (hS : S.card ≤ 2) (M : ℝ) (hM : 0 ≤ M)
    (hatom : ∀ g ∈ S, v i g ≤ M) (g : Good) (hg : g ∈ S) :
    value v i (S.erase g) ≤ M := by
  have hcNat : (S.erase g).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hg]
    omega
  have hcReal : ((S.erase g).card : ℝ) ≤ 1 := by exact_mod_cast hcNat
  calc
    value v i (S.erase g) ≤ ∑ _t ∈ S.erase g, M :=
      Finset.sum_le_sum (fun t ht => hatom t (Finset.mem_of_mem_erase ht))
    _ = ((S.erase g).card : ℝ) * M := by simp [nsmul_eq_mul]
    _ ≤ M := by nlinarith

/-- Increase the sole inserted atom. Every literal deletion head remains
bounded, including the deletion of that inserted atom itself. -/
theorem pad_head_cap_mono {v : Valuation} (i : Agent) (P : Finset Good)
    (a b : Good) (ha : a ∉ P) (hb : b ∉ P) (hab : v i a ≤ v i b)
    (M : ℝ) (hcap : ∀ g ∈ insert b P,
      value v i ((insert b P).erase g) ≤ M) :
    ∀ g ∈ insert a P, value v i ((insert a P).erase g) ≤ M := by
  intro g hg
  by_cases hga : g = a
  · subst g
    have hh := hcap b (Finset.mem_insert_self _ _)
    simpa [ha, hb] using hh
  · have hgP : g ∈ P := (Finset.mem_insert.mp hg).resolve_left hga
    have hbg : b ≠ g := by intro he; exact hb (he.symm ▸ hgP)
    have hh := hcap g (Finset.mem_insert_of_mem hgP)
    rw [Finset.erase_insert_of_ne (Ne.symm hga)]
    rw [Finset.erase_insert_of_ne hbg] at hh
    rw [value_insert _ _ _ _ (fun hm => ha (Finset.mem_of_mem_erase hm))]
    rw [value_insert _ _ _ _ (fun hm => hb (Finset.mem_of_mem_erase hm))] at hh
    exact (add_le_add_left hab _).trans hh

/-- Move the chosen source omission into P and permute whole packets. -/
theorem pad_trial_complete {Y P Q : Finset Good} {x r : Good}
    (hc : Complete (![Y,P,Q,({x} : Finset Good)] : Agent → Finset Good))
    (hr : r ∈ Q) :
    Complete (![Q.erase r,insert r P,({x} : Finset Good),Y] :
      Agent → Finset Good) := by
  have h1 := width_move_complete hc (by decide : (1 : Agent) ≠ 2) hr
  have heq : widthMove (![Y,P,Q,({x} : Finset Good)] : Agent → Finset Good)
      1 2 r = (![Y,insert r P,Q.erase r,({x} : Finset Good)] :
        Agent → Finset Good) := by
    funext i
    fin_cases i <;> simp [widthMove]
  rw [heq] at h1
  exact width_vector_relabel h1
    (by decide : Function.Bijective (![2,1,3,0] : Agent → Agent))

/-- Exchange the old minority pad with an actual source good. This is a
physical partition identity, before any valuation comparison. -/
theorem pad_exchange_complete {P Q : Finset Good} {x y s q : Good}
    (hc : Complete (![({y,s} : Finset Good),P,Q,({x} : Finset Good)] :
      Agent → Finset Good))
    (hys : y ≠ s) (hq : q ∈ Q) (hqs : q ≠ s) :
    Complete (![({y,q} : Finset Good),P,insert s (Q.erase q),
      ({x} : Finset Good)] : Agent → Finset Good) := by
  have h1 := width_move_complete hc (by decide : (0 : Agent) ≠ 2) hq
  have he1 : widthMove
      (![({y,s} : Finset Good),P,Q,({x} : Finset Good)] : Agent → Finset Good)
      0 2 q =
      (![insert q ({y,s} : Finset Good),P,Q.erase q,({x} : Finset Good)] :
        Agent → Finset Good) := by
    funext i
    fin_cases i <;> simp [widthMove]
  rw [he1] at h1
  have hs : s ∈
      (![insert q ({y,s} : Finset Good),P,Q.erase q,({x} : Finset Good)] :
        Agent → Finset Good) 0 := by simp
  have h2 := width_move_complete h1 (by decide : (2 : Agent) ≠ 0) hs
  have he2 : widthMove
      (![insert q ({y,s} : Finset Good),P,Q.erase q,({x} : Finset Good)] :
        Agent → Finset Good) 2 0 s =
      (![({y,q} : Finset Good),P,insert s (Q.erase q),({x} : Finset Good)] :
        Agent → Finset Good) := by
    funext i
    fin_cases i <;>
      simp [widthMove, hys, hqs, Ne.symm hys, Ne.symm hqs, Finset.pair_comm]
    ext g
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · tauto
    · intro h
      rcases h with h | h
      · exact ⟨h.trans_ne hqs, Or.inl h⟩
      · exact ⟨h.trans_ne hys, Or.inr (Or.inr h)⟩
  rwa [he2] at h2

/-- A native-pair guard R, a quartet T, bare x, and a minority pair Z.
If completion is impossible, the only surviving objection is an actual
A-head of T above A's entire R receipt. A C-objection is spent as its
actual triple; the minority buys its heads from the whole-T budget. -/
theorem pad_trial_forces_A_veto
    {v : Valuation} (hn : Nonnegative v) (x y : Good)
    (hf : ∀ i : Agent, Favorite v i (if i = 3 then y else x))
    (hno : ¬ HasCompleteEFX v)
    (R T Z : Finset Good)
    (hc : Complete (![R,T,({x} : Finset Good),Z] : Agent → Finset Good))
    (hR : R.card = 2) (hT : T.card = 4) (hZ : Z.card = 2)
    (hRA : v 0 x ≤ value v 0 R) (hyZ : y ∈ Z)
    (hB : ∀ g ∈ R ∪ Z, v 1 g ≤ value v 1 T)
    (hpair : ∀ i : Agent, i ≠ 3 → ∀ W : Finset Good,
      W ⊆ T → W.card = 2 → value v i W ≤ v i x)
    (hD : value v 3 T ≤ value v 3 Z) :
    ∃ t ∈ T, value v 0 R < value v 0 (T.erase t) := by
  classical
  have hZD : v 3 y ≤ value v 3 Z := triple_atom_le_value hn 3 hyZ
  have hC : ∀ t ∈ T, value v 2 (T.erase t) ≤ v 2 x := by
    intro t ht
    by_contra hbad
    have hU : v 2 x < value v 2 (T.erase t) := not_le.mp hbad
    have hmove := width_move_complete hc (by decide : (2 : Agent) ≠ 1) ht
    have heq : widthMove
        (![R,T,({x} : Finset Good),Z] : Agent → Finset Good) 2 1 t =
        (![R,T.erase t,({x,t} : Finset Good),Z] : Agent → Finset Good) := by
      funext i
      fin_cases i <;> simp [widthMove, Finset.pair_comm]
    rw [heq] at hmove
    have hcNew := width_vector_relabel hmove
      (by decide : Function.Bijective (![0,2,1,3] : Agent → Agent))
    let X : Agent → Finset Good := ![R,{x,t},T.erase t,Z]
    apply hno
    refine ⟨X, hcNew, ?_⟩
    apply triple_native_one_wide hn x y hf X 2
    · intro i
      fin_cases i
      · exact hRA
      · exact triple_atom_le_value hn 1 (Finset.mem_insert_self _ _)
      · exact hU.le
      · exact hZD
    · intro j hj
      fin_cases j
      · exact hR.le
      · exact Finset.card_le_two
      · exact (hj rfl).elim
      · exact hZ.le
    · intro i hi g hg
      change g ∈ T.erase t at hg
      have hWsub : (T.erase t).erase g ⊆ T :=
        (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hWcard : ((T.erase t).erase g).card = 2 := by
        rw [Finset.card_erase_of_mem hg, Finset.card_erase_of_mem ht, hT]
      fin_cases i
      · exact (hpair 0 (by decide) _ hWsub hWcard).trans hRA
      · exact (hpair 1 (by decide) _ hWsub hWcard).trans
          (triple_atom_le_value hn 1 (Finset.mem_insert_self _ _))
      · exact (hi rfl).elim
      · exact (pad_value_mono hn 3 hWsub).trans hD
  by_contra hbad
  push_neg at hbad
  let X : Agent → Finset Good := ![R,T,{x},Z]
  have hnative : ∀ i : Agent, i ≠ 1 →
      v i (if i = 3 then y else x) ≤ value v i (X i) := by
    intro i hi
    fin_cases i
    · exact hRA
    · exact (hi rfl).elim
    · simp [X, value]
    · exact hZD
  apply hno
  refine ⟨X, hc, ?_⟩
  intro i j g hg
  by_cases hij : i = j
  · subst j
    exact value_erase_le v hn i (X i) g hg
  by_cases hj1 : j = 1
  · subst j
    change g ∈ T at hg
    fin_cases i
    · exact hbad g hg
    · exact (hij rfl).elim
    · simpa [X, value] using hC g hg
    · exact (value_erase_le v hn 3 T g hg).trans hD
  by_cases hi1 : i = 1
  · subst i
    fin_cases j
    · exact pad_small_head_bound hn 1 R hR.le _ (value_nonnegative v hn 1 T)
        (fun t ht => hB t (Finset.mem_union_left _ ht)) g hg
    · exact (hj1 rfl).elim
    · change g ∈ ({x} : Finset Good) at hg
      have hgx : g = x := Finset.mem_singleton.mp hg
      subst g
      simpa [X] using value_nonnegative v hn 1 T
    · exact pad_small_head_bound hn 1 Z hZ.le _ (value_nonnegative v hn 1 T)
        (fun t ht => hB t (Finset.mem_union_right _ ht)) g hg
  exact (small_bundle_head_le_favorite v hn i (if i = 3 then y else x)
    (hf i) (X j) (by fin_cases j <;> simp_all [X, hR, hZ]) g hg).trans
      (hnative i hi1)

/-- A pair in P+s is disjoint from BOTH native source pairs, so choose
one whose sponsor differs from its own sponsor. -/
theorem old_pad_pair_caps
    {v : Valuation} (hn : Nonnegative v) (x y s : Good) (hxy : x ≠ y)
    (hf : ∀ i : Agent, Favorite v i (if i = 3 then y else x))
    (hno : ¬ HasCompleteEFX v) (P Q : Finset Good)
    (hPQ : Disjoint P Q) (hsQ : s ∉ Q)
    (hx : x ∉ insert s P ∪ Q) (hy : y ∉ insert s P ∪ Q)
    (hQ : Q.card = 3) (r q : Good) (hr : r ∈ Q) (hq : q ∈ Q)
    (hRA : v 0 x ≤ value v 0 (Q.erase r))
    (hRC : v 2 x ≤ value v 2 (Q.erase q)) :
    ∀ i : Agent, i ≠ 3 → ∀ U : Finset Good,
      U ⊆ insert s P → U.card = 2 → value v i U ≤ v i x := by
  classical
  have hd : Disjoint (insert s P) Q := by
    apply Finset.disjoint_left.mpr
    intro t ht hQ'
    rcases Finset.mem_insert.mp ht with he | hp
    · exact hsQ (he ▸ hQ')
    · exact Finset.disjoint_left.mp hPQ hp hQ'
  intro i hi U hUT hU
  by_contra hbad
  have hfund : v i x ≤ value v i U := (not_le.mp hbad).le
  have hQr : (Q.erase r).card = 2 := by rw [Finset.card_erase_of_mem hr,hQ]
  have hQq : (Q.erase q).card = 2 := by rw [Finset.card_erase_of_mem hq,hQ]
  have hanchors (z t : Good) (hz : z ∉ insert s P ∪ Q) :
      z ∉ U ∪ Q.erase t := by
    intro hz'
    rcases Finset.mem_union.mp hz' with hU' | hQ'
    · exact hz (Finset.mem_union_left _ (hUT hU'))
    · exact hz (Finset.mem_union_right _ (Finset.mem_of_mem_erase hQ'))
  by_cases hi0 : i = 0
  · subst i
    exact hno (complete_two_native_majority_pairs hn x y hxy hf 0 2
      (by decide) (by decide) (by decide) U (Q.erase q) hU hQq
      ((hd.mono_left hUT).mono_right (Finset.erase_subset _ _))
      (hanchors x q hx) (hanchors y q hy) hfund hRC)
  · exact hno (complete_two_native_majority_pairs hn x y hxy hf i 0
      hi (by decide) hi0 U (Q.erase r) hU hQr
      ((hd.mono_left hUT).mono_right (Finset.erase_subset _ _))
      (hanchors x r hx) (hanchors y r hy) hfund hRA)

/-- The two actual minority pad choices force q_D < s_D < r_D and
q_A < s_A. The omissions r and q are not assumed distinct. The hypotheses
are exactly the already derived pair caps, source triple cap, original
B atom guards, and native source receipts. -/
theorem minority_pad_order
    {v : Valuation} (hn : Nonnegative v) (x y s : Good)
    (hf : ∀ i : Agent, Favorite v i (if i = 3 then y else x))
    (hno : ¬ HasCompleteEFX v)
    (P Q : Finset Good)
    (hc : Complete (![({y,s} : Finset Good),P,Q,({x} : Finset Good)] :
      Agent → Finset Good))
    (hys : y ≠ s) (hP : P.card = 3) (hQ : Q.card = 3)
    (r q : Good) (hr : r ∈ Q) (hq : q ∈ Q)
    (hrqA : v 0 r ≤ v 0 q)
    (hRA : v 0 x < value v 0 (Q.erase r))
    (hRC : v 2 x < value v 2 (Q.erase q))
    (hPD : value v 3 P < v 3 y)
    (hB : ∀ g ∈ ({y,s} : Finset Good) ∪ Q, v 1 g ≤ value v 1 P)
    (hpairR : ∀ i : Agent, i ≠ 3 → ∀ W : Finset Good,
      W ⊆ insert r P → W.card = 2 → value v i W ≤ v i x)
    (hpairS : ∀ i : Agent, i ≠ 3 → ∀ W : Finset Good,
      W ⊆ insert s P → W.card = 2 → value v i W ≤ v i x)
    (hcapQ : ∀ t ∈ insert q P,
      value v 0 ((insert q P).erase t) ≤ v 0 x) :
    v 3 q < v 3 s ∧ v 3 s < v 3 r ∧ v 0 q < v 0 s := by
  classical
  have dYP : Disjoint ({y,s} : Finset Good) P :=
    pad_complete_disjoint hc (by decide : (0 : Agent) ≠ 1)
  have dYQ : Disjoint ({y,s} : Finset Good) Q :=
    pad_complete_disjoint hc (by decide : (0 : Agent) ≠ 2)
  have dPQ : Disjoint P Q :=
    pad_complete_disjoint hc (by decide : (1 : Agent) ≠ 2)
  have hsP : s ∉ P := fun hm => Finset.disjoint_left.mp dYP (by simp) hm
  have hsQ : s ∉ Q := fun hm => Finset.disjoint_left.mp dYQ (by simp) hm
  have hrP : r ∉ P := fun hm => Finset.disjoint_left.mp dPQ hm hr
  have hqP : q ∉ P := fun hm => Finset.disjoint_left.mp dPQ hm hq
  have hQy (a : Good) (ha : a ∈ Q) : y ≠ a := by
    intro he
    exact Finset.disjoint_left.mp dYQ (by simp [← he]) ha
  have hQs (a : Good) (ha : a ∈ Q) : a ≠ s := by
    intro he
    exact hsQ (he ▸ ha)
  have hsRA : s ∉ Q.erase r := fun hm => hsQ (Finset.mem_of_mem_erase hm)
  have hsRC : s ∉ Q.erase q := fun hm => hsQ (Finset.mem_of_mem_erase hm)
  have hRcard : (Q.erase r).card = 2 := by rw [Finset.card_erase_of_mem hr,hQ]
  have hCcard : (Q.erase q).card = 2 := by rw [Finset.card_erase_of_mem hq,hQ]
  have hTrcard : (insert r P).card = 4 := by simp [hrP,hP]
  have hTscard : (insert s P).card = 4 := by simp [hsP,hP]
  have hYcard : ({y,s} : Finset Good).card = 2 := by simp [hys]
  have hYrCard : ({y,r} : Finset Good).card = 2 := by simp [hQy r hr]
  have hYqCard : ({y,q} : Finset Good).card = 2 := by simp [hQy q hq]
  have hBnew (a b : Good) (hb : b ∈ ({y,s} : Finset Good) ∪ Q) :
      ∀ g ∈ (Q.erase r) ∪ ({y,b} : Finset Good),
        v 1 g ≤ value v 1 (insert a P) := by
    intro g hg
    have hgOld : g ∈ ({y,s} : Finset Good) ∪ Q := by
      rcases Finset.mem_union.mp hg with hgR | hgZ
      · exact Finset.mem_union_right _ (Finset.mem_of_mem_erase hgR)
      · rcases Finset.mem_insert.mp hgZ with he | he
        · subst g
          simp
        · have he' := Finset.mem_singleton.mp he
          simpa [he'] using hb
    exact (hB g hgOld).trans (pad_value_mono hn 1 (Finset.subset_insert a P))
  have hbudget (a b : Good) (haP : a ∉ P) (hyb : y ≠ b)
      (hab : v 3 a ≤ v 3 b) :
      value v 3 (insert a P) ≤ value v 3 ({y,b} : Finset Good) := by
    rw [value_insert v 3 a P haP,
      value_insert v 3 y {b} (by simpa using hyb)]
    rw [show value v 3 ({b} : Finset Good) = v 3 b by simp [value]]
    linarith
  have hcapR := pad_head_cap_mono 0 P r q hrP hqP hrqA (v 0 x) hcapQ
  have hsr : v 3 s < v 3 r := by
    by_contra hbad
    have hrs : v 3 r ≤ v 3 s := not_lt.mp hbad
    obtain ⟨t, ht, hveto⟩ := pad_trial_forces_A_veto hn x y hf hno
      (Q.erase r) (insert r P) ({y,s} : Finset Good)
      (pad_trial_complete hc hr) hRcard hTrcard hYcard hRA.le (by simp)
      (hBnew r s (by simp)) hpairR (hbudget r s hrP hys hrs)
    exact (not_lt_of_ge ((hcapR t ht).trans hRA.le)) hveto
  have hbaseR := pad_exchange_complete hc hys hr (hQs r hr)
  have hcS :
      Complete (![Q.erase r,insert s P,({x} : Finset Good),({y,r} : Finset Good)] :
        Agent → Finset Good) := by
    have hh := pad_trial_complete hbaseR (Finset.mem_insert_self s (Q.erase r))
    simpa [hsRA] using hh
  obtain ⟨t, ht, hveto⟩ := pad_trial_forces_A_veto hn x y hf hno
    (Q.erase r) (insert s P) ({y,r} : Finset Good)
    hcS hRcard hTscard hYrCard hRA.le (by simp)
    (hBnew s r (Finset.mem_union_right _ hr)) hpairS
    (hbudget s r hsP (hQy r hr) hsr.le)
  have hqsA : v 0 q < v 0 s := by
    by_contra hbad
    have hsq : v 0 s ≤ v 0 q := not_lt.mp hbad
    have hcapS := pad_head_cap_mono 0 P s q hsP hqP hsq (v 0 x) hcapQ
    exact (not_lt_of_ge ((hcapS t ht).trans hRA.le)) hveto
  have hqsD : v 3 q < v 3 s := by
    by_contra hbad
    have hsq : v 3 s ≤ v 3 q := not_lt.mp hbad
    have hbaseQ := pad_exchange_complete hc hys hq (hQs q hq)
    have hcNew :
        Complete (![(insert s P).erase t,({x,t} : Finset Good),
          Q.erase q,({y,q} : Finset Good)] : Agent → Finset Good) := by
      have hh := (width_recut_partitions hbaseQ
        (Finset.mem_insert_self s (Q.erase q)) ht).1
      simpa [hsRC] using hh
    let X : Agent → Finset Good :=
      ![(insert s P).erase t,{x,t},Q.erase q,{y,q}]
    have hFcard : ((insert s P).erase t).card = 3 := by
      rw [Finset.card_erase_of_mem ht,hTscard]
    have hfloorA : v 0 x ≤ value v 0 ((insert s P).erase t) :=
      hRA.le.trans hveto.le
    have hDwhole := hbudget s q hsP (hQy q hq) hsq
    have hfloorD : v 3 y ≤ value v 3 ({y,q} : Finset Good) :=
      triple_atom_le_value hn 3 (Finset.mem_insert_self _ _)
    apply hno
    refine ⟨X,hcNew,?_⟩
    apply triple_native_one_wide hn x y hf X 0
    · intro i
      fin_cases i
      · exact hfloorA
      · exact triple_atom_le_value hn 1 (Finset.mem_insert_self _ _)
      · exact hRC.le
      · exact hfloorD
    · intro j hj
      fin_cases j
      · exact (hj rfl).elim
      · exact Finset.card_le_two
      · exact hCcard.le
      · exact hYqCard.le
    · intro i hi g hg
      change g ∈ (insert s P).erase t at hg
      have hsub : ((insert s P).erase t).erase g ⊆ insert s P :=
        (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hcard : (((insert s P).erase t).erase g).card = 2 := by
        rw [Finset.card_erase_of_mem hg,hFcard]
      fin_cases i
      · exact (hi rfl).elim
      · exact (hpairS 1 (by decide) _ hsub hcard).trans
          (triple_atom_le_value hn 1 (Finset.mem_insert_self _ _))
      · exact (hpairS 2 (by decide) _ hsub hcard).trans hRC.le
      · exact (pad_value_mono hn 3 hsub).trans hDwhole
  exact ⟨hqsD,hsr,hqsA⟩

end Pro31ThreeAgainstOne
