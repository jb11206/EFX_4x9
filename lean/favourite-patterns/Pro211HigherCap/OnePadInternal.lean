import Pro211HigherCap.OnePadScalar

/-!
# The internal C scalar gap with the exact one-pad D reserve

Source: the one-pad portion of three-anchors-internal-c-gap-complete.md
at the pinned hand-proof commit. The weaker-D internal recuts are not
needed here. Heads are tested by physical deletion even at price zero.
-/

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

private def internalHead (v : Valuation) (i : Agent) (T : Finset Good) (q : ℝ) : Prop :=
  ∀ k ∈ T, value v i (T.erase k) ≤ q

private theorem internal_triplet {v : Valuation} (i : Agent) (q : ℝ)
    {a b c : Good} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (pairBC : v i b + v i c ≤ q) (pairAB : v i a + v i b ≤ q)
    (pairAC : v i a + v i c ≤ q) :
    internalHead v i ({a,b,c}:Finset Good) q := by
  apply literal_insert_pair_heads i ({b,c}:Finset Good) a q
  · simp [bc]
  · simp [ab,ac]
  · rwa [value_physical_pair v i bc]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact pairAB
    · exact pairAC

/-- Keep x and the C pair fixed. B chooses the greater of the two whole
prospective triples; the other goes to D. All remaining pair-atom bills
are covered, with B using y rather than a possibly unaffordable x. -/
private theorem internal_choice_placement {v : Valuation} (h : NativeNumeric v)
    (U V : Finset Good) (cover : Complete (![({0}:Finset Good),U,{1,6},V] : Agent→Finset Good))
    (cU : internalHead v 2 U (value v 2 ({1,6}:Finset Good)))
    (cV : internalHead v 2 V (value v 2 ({1,6}:Finset Good)))
    (aU : internalHead v 0 U (v 0 0)) (aV : internalHead v 0 V (v 0 0))
    (dU : internalHead v 3 U (value v 3 V))
    (dV : v 3 2 ≤ value v 3 V)
    (bU : v 1 1 ≤ value v 1 U) (bV : value v 1 V ≤ value v 1 U) :
    HasCompleteEFX v := by
  let X : Agent → Finset Good := ![{0},U,{1,6},V]
  have AV : value v 0 (X 0)=v 0 0 := by simp [X,value]
  have Cfloor : v 2 1≤value v 2 ({1,6}:Finset Good) := by
    rw [value_physical_pair v 2 (show (1:Good)≠6 by decide)]
    exact le_add_of_nonneg_right (h.nonnegative 2 6)
  have floor (i : Agent) : v i (threeAnchors 0 1 2 i)≤value v i (X i) ∨ i=1 := by
    fin_cases i
    · exact Or.inl AV.ge
    · exact Or.inr rfl
    · exact Or.inl Cfloor
    · exact Or.inl dV
  refine ⟨X,cover,?_⟩
  intro i j k hk
  by_cases ij : i=j
  · subst j
    exact value_erase_le v h.nonnegative i (X i) k hk
  fin_cases j
  · change k∈({0}:Finset Good) at hk
    simp only [Finset.mem_singleton] at hk
    subst k
    change value v i (({0}:Finset Good).erase 0) ≤ value v i (X i)
    have nn : 0 ≤ value v i (X i) := Finset.sum_nonneg (fun g _ => h.nonnegative i g)
    simpa [value] using nn
  · fin_cases i
    · exact (aU k hk).trans AV.ge
    · exact (ij rfl).elim
    · exact cU k hk
    · exact dU k hk
  · rcases floor i with great | row
    · exact (small_bundle_head_le_favorite v h.nonnegative i _ (h.favorites i)
        (X 2) (by change ({1,6}:Finset Good).card≤2; decide) k hk).trans great
    subst i
    change k∈({1,6}:Finset Good) at hk
    change value v 1 (({1,6}:Finset Good).erase k)≤value v 1 U
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl | rfl
    · have e : ({1,6}:Finset Good).erase 1={6} := by decide
      simpa [e,value] using (h.b_pure 6 (by decide)).trans bU
    · have e : ({1,6}:Finset Good).erase 6={1} := by decide
      simpa [e,value] using bU
  · fin_cases i
    · exact (aV k hk).trans AV.ge
    · exact (value_erase_le v h.nonnegative 1 V k hk).trans bV
    · exact cV k hk
    · exact (ij rfl).elim

private theorem internal_six_tail_ne {u k : Good} (hu : 5≤u.val) (hk : k.val<5) : k≠u := by
  intro E
  subst u
  omega

private theorem internal_marked {v : Valuation} (h : NativeNumeric v) (one : NativeOnePad v)
    {t u w : Good} (tt : 5≤t.val) (ut : 5≤u.val) (wt : 5≤w.val)
    (tu : t≠u)
    (guardt : v 2 2+v 2 t≤v 2 1+v 2 6)
    (guardu : v 2 2+v 2 u≤v 2 1+v 2 6)
    (bPaid : v 1 1≤v 1 3+v 1 4)
    (dPaid : v 3 3+v 3 4-v 3 2<v 3 t+v 3 u)
    (coverP : Complete (![({0}:Finset Good),{3,4,w},{1,6},{2,t,u}] : Agent→Finset Good))
    (coverM : Complete (![({0}:Finset Good),{2,t,u},{1,6},{3,4,w}] : Agent→Finset Good)) :
    HasCompleteEFX v := by
  let P : Finset Good := {3,4,w}
  let M : Finset Good := {2,t,u}
  have t2 : (2:Good)≠t := internal_six_tail_ne tt (by decide)
  have u2 : (2:Good)≠u := internal_six_tail_ne ut (by decide)
  have w3 : (3:Good)≠w := internal_six_tail_ne wt (by decide)
  have w4 : (4:Good)≠w := internal_six_tail_ne wt (by decide)
  have p34 : (3:Good)≠4 := by decide
  have sumM (i : Agent) : value v i M = v i 2+v i t+v i u := by
    have n : 2∉({t,u}:Finset Good) := by simp [t2,u2]
    unfold M value
    rw [Finset.sum_insert n]
    change v i 2+value v i ({t,u}:Finset Good)=_
    rw [value_physical_pair v i tu,add_assoc]
  have sumP (i : Agent) : value v i P = v i 3+v i 4+v i w := by
    have n : 3∉({4,w}:Finset Good) := by simp [p34,w3]
    unfold P value
    rw [Finset.sum_insert n]
    change v i 3+value v i ({4,w}:Finset Good)=_
    rw [value_physical_pair v i w4,add_assoc]
  have cQ : value v 2 ({1,6}:Finset Good)=v 2 1+v 2 6 := value_physical_pair v 2 (by decide)
  have cFloor : v 2 1≤value v 2 ({1,6}:Finset Good) := by
    rw [cQ]
    exact le_add_of_nonneg_right (h.nonnegative 2 6)
  have aP : internalHead v 0 P (v 0 0) :=
    internal_triplet 0 _ p34 w3 w4
      (h.shared_pure 0 (Or.inl rfl) 4 w (by decide) (by omega) w4)
      (h.shared_pure 0 (Or.inl rfl) 3 4 (by decide) (by decide) p34)
      (h.shared_pure 0 (Or.inl rfl) 3 w (by decide) (by omega) w3)
  have aM : internalHead v 0 M (v 0 0) :=
    internal_triplet 0 _ t2 u2 tu
      (h.shared_pure 0 (Or.inl rfl) t u (by omega) (by omega) tu)
      (h.shared_outside 0 (Or.inl rfl) t tt)
      (h.shared_outside 0 (Or.inl rfl) u ut)
  have cP : internalHead v 2 P (value v 2 ({1,6}:Finset Good)) :=
    internal_triplet 2 _ p34 w3 w4
      ((h.c_pure 4 w (by decide) (by omega) w4).trans cFloor)
      ((h.c_pure 3 4 (by decide) (by decide) p34).trans cFloor)
      ((h.c_pure 3 w (by decide) (by omega) w3).trans cFloor)
  have cM : internalHead v 2 M (value v 2 ({1,6}:Finset Good)) := by
    rw [cQ]
    apply internal_triplet 2 _ t2 u2 tu
    · exact (h.c_pure t u (by omega) (by omega) tu).trans (by rwa [cQ] at cFloor)
    · exact guardt
    · exact guardu
  have dPM : internalHead v 3 P (value v 3 M) := by
    rw [sumM]
    apply internal_triplet 3 _ p34 w3 w4
    · linarith only [dPaid,(h.d_native w wt).1]
    · linarith only [dPaid]
    · linarith only [dPaid,(h.d_native w wt).2]
  have dMP : internalHead v 3 M (value v 3 P) := by
    rw [sumP]
    apply internal_triplet 3 _ t2 u2 tu
    · linarith only [h.d_top t u (by omega) (by omega) tu,h.nonnegative 3 w]
    · linarith only [one t tt,h.nonnegative 3 w]
    · linarith only [one u ut,h.nonnegative 3 w]
  have dP : v 3 2≤value v 3 P := by
    rw [sumP]
    linarith only [h.d_paid,h.nonnegative 3 w]
  have dM : v 3 2≤value v 3 M := by
    rw [sumM]
    linarith only [h.nonnegative 3 t,h.nonnegative 3 u]
  have bP : v 1 1≤value v 1 P := by
    rw [sumP]
    linarith only [bPaid,h.nonnegative 1 w]
  by_cases choose : value v 1 M≤value v 1 P
  · exact internal_choice_placement h P M coverP cP cM aP aM dPM dM bP choose
  · have choose' : value v 1 P≤value v 1 M := le_of_lt (lt_of_not_ge choose)
    exact internal_choice_placement h M P coverM cM cP aM aP dMP dP
      (bP.trans choose') choose'

private def internalWide : Finset Good := {2,5,7,8}
private def internalCpair : Finset Good := {1,6}
private def internalDpair : Finset Good := {3,4}

private theorem internal_wide_values {v : Valuation} (i : Agent) (q : ℝ)
    (p2 : v i 5+v i 7+v i 8≤q)
    (p5 : v i 2+v i 7+v i 8≤q)
    (p7 : v i 2+v i 5+v i 8≤q)
    (p8 : v i 2+v i 5+v i 7≤q) :
    internalHead v i internalWide q := by
  intro k hk
  simp only [internalWide,Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl
  · have e : internalWide.erase 2=({5,7,8}:Finset Good) := by decide
    simpa [e,value,add_assoc] using p2
  · have e : internalWide.erase 5=({2,7,8}:Finset Good) := by decide
    simpa [e,value,add_assoc] using p5
  · have e : internalWide.erase 7=({2,5,8}:Finset Good) := by decide
    simpa [e,value,add_assoc] using p7
  · have e : internalWide.erase 8=({2,5,7}:Finset Good) := by decide
    simpa [e,value,add_assoc] using p8

private theorem internal_paid_one_large {v : Valuation} (h : NativeNumeric v)
    (X : Agent→Finset Good) (comp : Complete X) (j : Agent)
    (small : ∀ a, a≠j → (X a).card≤2)
    (floor : ∀ i, v i (threeAnchors 0 1 2 i)≤value v i (X i))
    (ticket : ∀ i, i≠j → internalHead v i (X j) (value v i (X i))) :
    HasCompleteEFX v := by
  refine ⟨X,comp,?_⟩
  intro i a g hg
  by_cases ia : i=a
  · subst a
    exact value_erase_le v h.nonnegative i (X i) g hg
  by_cases aj : a=j
  · subst a
    exact ticket i ia g hg
  exact (small_bundle_head_le_favorite v h.nonnegative i _ (h.favorites i)
    (X a) (small a aj) g hg).trans (floor i)

private theorem internal_wide_spend {v : Valuation} (h : NativeNumeric v) (one : NativeOnePad v)
    (cTicket : internalHead v 2 internalWide (value v 2 internalCpair))
    {t : Good} (ht : t∈internalWide) (paid : v 0 0<value v 0 (internalWide.erase t)) :
    HasCompleteEFX v := by
  let T := internalWide.erase t
  let X : Agent→Finset Good := ![T,{0,t},internalCpair,internalDpair]
  have cPrice : value v 2 internalCpair=v 2 1+v 2 6 := value_physical_pair v 2 (by decide)
  have dPrice : value v 3 internalDpair=v 3 3+v 3 4 := value_physical_pair v 3 (by decide)
  have n0 : ∀ k∈internalWide, k≠(0:Good) := by decide
  have t0 : (0:Good)≠t := Ne.symm (n0 t ht)
  have stock : Complete X := by
    change Complete (![internalWide.erase t,{0,t},internalCpair,internalDpair] : Agent→Finset Good)
    simp only [internalWide,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> unfold Complete ExistsUnique <;> decide
  have floors (i : Agent) : v i (threeAnchors 0 1 2 i)≤value v i (X i) := by
    fin_cases i
    · exact paid.le
    · change v 1 0≤value v 1 ({0,t}:Finset Good)
      rw [value_physical_pair v 1 t0]
      exact le_add_of_nonneg_right (h.nonnegative 1 t)
    · change v 2 1≤value v 2 internalCpair
      rw [cPrice]
      exact le_add_of_nonneg_right (h.nonnegative 2 6)
    · change v 3 2≤value v 3 internalDpair
      rw [dPrice]
      exact h.d_paid.le
  refine internal_paid_one_large h X stock 0 ?_ floors ?_
  · intro a neq
    fin_cases a
    · exact (neq rfl).elim
    · change ({0,t}:Finset Good).card≤2
      simp [t0]
    · change internalCpair.card≤2
      decide
    · change internalDpair.card≤2
      decide
  · intro i neq k hk
    change k∈T at hk
    have two : (T.erase k).card=2 := by
      change ((internalWide.erase t).erase k).card=2
      rw [Finset.card_erase_of_mem hk,Finset.card_erase_of_mem ht,
        show internalWide.card=4 by decide]
    obtain ⟨a,b,ab,e⟩ := Finset.card_eq_two.mp two
    have aw : a∈internalWide := by
      have tmp : a∈T.erase k := by rw [e]; simp
      exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase tmp)
    have bw : b∈internalWide := by
      have tmp : b∈T.erase k := by rw [e]; simp
      exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase tmp)
    have cl : ∀ q∈internalWide, q=(2:Good) ∨ 5≤q.val := by decide
    have pay (s : Agent) (hi : s=0∨s=1) :
        v s a+v s b≤v s 0 := by
      rcases cl a aw with ha|ha
      · subst a
        exact h.shared_outside s hi b ((cl b bw).resolve_left (Ne.symm ab))
      rcases cl b bw with hb|hb
      · subst b
        simpa only [add_comm] using h.shared_outside s hi a ha
      exact h.shared_pure s hi a b (by omega) (by omega) ab
    fin_cases i
    · exact (neq rfl).elim
    · change value v 1 (T.erase k)≤value v 1 ({0,t}:Finset Good)
      rw [e,value_physical_pair v 1 ab]
      exact (pay 1 (Or.inr rfl)).trans (floors 1)
    · change value v 2 (T.erase k)≤value v 2 internalCpair
      exact (value_erase_le v h.nonnegative 2 T k hk).trans (cTicket t ht)
    · change value v 3 (T.erase k)≤value v 3 internalDpair
      rw [e,value_physical_pair v 3 ab,dPrice]
      rcases cl a aw with a2|at'
      · subst a
        have h' := one b ((cl b bw).resolve_left (Ne.symm ab))
        linarith only [h']
      rcases cl b bw with b2|bt
      · subst b
        linarith only [one a at']
      exact h.d_top a b (by omega) (by omega) ab

private theorem internal_wide_keep {v : Valuation} (h : NativeNumeric v)
    (B C : Finset Good) (cover : Complete (![({0}:Finset Good),B,C,internalDpair] : Agent→Finset Good))
    (Bo : (B=internalWide ∧ C=internalCpair) ∨ (B=internalCpair ∧ C=internalWide))
    (aCut : internalHead v 0 internalWide (v 0 0))
    (cCut : internalHead v 2 internalWide (value v 2 C))
    (dCut : internalHead v 3 internalWide (value v 3 internalDpair))
    (cFloor : v 2 1≤value v 2 C)
    (bFloor : v 1 1≤value v 1 B)
    (bChoice : value v 1 C≤value v 1 B) :
    HasCompleteEFX v := by
  let X : Agent→Finset Good := ![{0},B,C,internalDpair]
  have AX : value v 0 (X 0)=v 0 0 := by simp [X,value]
  have Dsum : value v 3 internalDpair=v 3 3+v 3 4 := value_physical_pair v 3 (by decide)
  have floors (i : Agent) (notB : i≠1) :
      v i (threeAnchors 0 1 2 i)≤value v i (X i) := by
    fin_cases i
    · exact AX.ge
    · exact (notB rfl).elim
    · exact cFloor
    · change v 3 2≤value v 3 internalDpair
      rw [Dsum]
      exact h.d_paid.le
  refine ⟨X,cover,?_⟩
  intro i j g hg
  by_cases ij : i=j
  · subst j
    exact value_erase_le v h.nonnegative i (X i) g hg
  by_cases iB : i=1
  · subst i
    fin_cases j
    · change g∈({0}:Finset Good) at hg
      simp only [Finset.mem_singleton] at hg
      subst g
      change value v 1 (({0}:Finset Good).erase 0)≤value v 1 B
      simpa [value] using (h.nonnegative 1 1).trans bFloor
    · exact (ij rfl).elim
    · exact (value_erase_le v h.nonnegative 1 C g hg).trans bChoice
    · change g∈internalDpair at hg
      change value v 1 (internalDpair.erase g)≤value v 1 B
      simp only [internalDpair,Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl|rfl
      · have e : internalDpair.erase 3=({4}:Finset Good) := by decide
        simpa [e,value] using (h.b_pure 4 (by decide)).trans bFloor
      · have e : internalDpair.erase 4=({3}:Finset Good) := by decide
        simpa [e,value] using (h.b_pure 3 (by decide)).trans bFloor
  have compose (S : Finset Good) (G : S=internalWide ∨ S=internalCpair) (k : Good) (hk : k∈S) :
      value v i (S.erase k)≤value v i (X i) := by
    rcases G with rfl|rfl
    · fin_cases i
      · exact (aCut k hk).trans AX.ge
      · exact (iB rfl).elim
      · exact cCut k hk
      · exact dCut k hk
    · exact (small_bundle_head_le_favorite v h.nonnegative i _ (h.favorites i)
        internalCpair (by decide) k hk).trans (floors i iB)
  fin_cases j
  · exact (small_bundle_head_le_favorite v h.nonnegative i _ (h.favorites i)
      ({0}:Finset Good) (by decide) g hg).trans (floors i iB)
  · exact compose B (Bo.elim (fun e => Or.inl e.1) (fun e => Or.inr e.1)) g hg
  · exact compose C (Bo.elim (fun e => Or.inr e.2) (fun e => Or.inl e.2)) g hg
  · exact (small_bundle_head_le_favorite v h.nonnegative i _ (h.favorites i)
      internalDpair (by decide) g hg).trans (floors i iB)

private theorem internal_unmarked {v : Valuation} (h : NativeNumeric v) (one : NativeOnePad v)
    (r57 : v 2 7≤v 2 5) (r78 : v 2 8≤v 2 7) (r68 : v 2 8≤v 2 6)
    (leftGap : v 2 5+v 2 7-v 2 6<v 2 1-v 2 2)
    (rightGap : v 2 1-v 2 2<v 2 5-v 2 7-v 2 8)
    (d57 : v 3 5+v 3 7≤v 3 3+v 3 4-v 3 2)
    (d58 : v 3 5+v 3 8≤v 3 3+v 3 4-v 3 2)
    (d78 : v 3 7+v 3 8≤v 3 3+v 3 4-v 3 2) :
    HasCompleteEFX v := by
  have CP (i : Agent) : value v i internalCpair=v i 1+v i 6 := value_physical_pair v i (by decide)
  have DP : value v 3 internalDpair=v 3 3+v 3 4 := value_physical_pair v 3 (by decide)
  have vWc : v 2 1≤value v 2 internalWide := by
    simp [internalWide,value]
    linarith only [rightGap,h.nonnegative 2 7,h.nonnegative 2 8]
  have yC : v 2 1≤value v 2 internalCpair := by
    rw [CP]
    exact le_add_of_nonneg_right (h.nonnegative 2 6)
  have yB : v 1 1≤value v 1 internalCpair := by
    rw [CP]
    exact le_add_of_nonneg_right (h.nonnegative 1 6)
  have cCut : internalHead v 2 internalWide (value v 2 internalCpair) := by
    rw [CP]
    apply internal_wide_values 2 _
    · linarith only [h.c_pure 5 7 (by decide) (by decide) (by decide),r68]
    · linarith only [leftGap,r57,r78]
    · linarith only [leftGap,r78]
    · linarith only [leftGap]
  have dCut : internalHead v 3 internalWide (value v 3 internalDpair) := by
    rw [DP]
    apply internal_wide_values 3 _
    · linarith only [d57,show v 3 8≤v 3 2 from h.favorites 3 8]
    · linarith only [d78]
    · linarith only [d58]
    · linarith only [d57]
  by_cases aCut : internalHead v 0 internalWide (v 0 0)
  · by_cases order : value v 1 internalWide≤value v 1 internalCpair
    · exact internal_wide_keep h _ _ (by unfold Complete ExistsUnique; decide)
        (Or.inr ⟨rfl,rfl⟩) aCut
        (fun k hk => value_erase_le v h.nonnegative 2 internalWide k hk)
        dCut vWc yB order
    · have order' : value v 1 internalCpair≤value v 1 internalWide := le_of_lt (lt_of_not_ge order)
      exact internal_wide_keep h _ _ (by unfold Complete ExistsUnique; decide)
        (Or.inl ⟨rfl,rfl⟩) aCut cCut dCut yC (yB.trans order') order'
  · have bad : ∃ t∈internalWide, v 0 0<value v 0 (internalWide.erase t) := by
      by_contra! hs
      exact aCut hs
    obtain ⟨t,ht,paid⟩ := bad
    exact internal_wide_spend h one cCut ht paid

private def internalLowC : Finset Good := {2,5}
private def internalLowY : Finset Good := {1,7,8}
private def internalLowD : Finset Good := {3,4,6}

private theorem internal_head_small_bound {v : Valuation} (h : NativeNumeric v)
    (S : Finset Good) (hc : S.card≤2)
    (bound : ∀ t∈S, v 1 t≤v 1 1) : internalHead v 1 S (v 1 1) := by
  intro k hk
  have one : (S.erase k).card≤1 := by
    have eqc := Finset.card_erase_of_mem hk
    omega
  have one' : ((S.erase k).card:ℝ)≤1 := by exact_mod_cast one
  calc
    value v 1 (S.erase k) ≤ ∑ _a ∈ S.erase k, v 1 1 :=
      Finset.sum_le_sum (fun a ha => bound a (Finset.mem_of_mem_erase ha))
    _ = ((S.erase k).card:ℝ)*v 1 1 := by simp [nsmul_eq_mul]
    _ ≤ v 1 1 := by simpa using mul_le_mul_of_nonneg_right one' (h.nonnegative 1 1)

private theorem internal_paid_template {v : Valuation} (h : NativeNumeric v)
    (X : Agent→Finset Good) (hc : Complete X)
    (fav : ∀ i, i≠1 → v i (threeAnchors 0 1 2 i)≤value v i (X i))
    (bY : v 1 1≤value v 1 (X 1))
    (smallB : ∀ j, j≠1 → (X j).card≤2 → internalHead v 1 (X j) (v 1 1))
    (large : ∀ i j, i≠j → 2<(X j).card → internalHead v i (X j) (value v i (X i))) :
    HasCompleteEFX v := by
  refine ⟨X,hc,?_⟩
  intro i j g hg
  by_cases ij : i=j
  · subst j
    exact value_erase_le v h.nonnegative i (X i) g hg
  by_cases card : (X j).card≤2
  · by_cases ib : i=1
    · subst i
      exact (smallB j (Ne.symm ij) card g hg).trans bY
    exact (small_bundle_head_le_favorite v h.nonnegative i _ (h.favorites i)
      (X j) card g hg).trans (fav i ib)
  exact large i j ij (lt_of_not_ge card) g hg

private theorem internal_small_B_x {v : Valuation} (h : NativeNumeric v) :
    internalHead v 1 ({0}:Finset Good) (v 1 1) := by
  intro k hk
  simp only [Finset.mem_singleton] at hk
  subst k
  simpa [value] using h.nonnegative 1 1

private theorem internal_low_b_ticket {v : Valuation} (h : NativeNumeric v) :
    internalHead v 1 internalLowC (v 1 1) := by
  apply internal_head_small_bound h _ (by decide)
  intro k hk
  simp only [internalLowC,Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl
  · exact h.b_order
  · exact h.b_pure 5 (by decide)

private theorem internal_low_D_shared {v : Valuation} (h : NativeNumeric v) (i : Agent)
    (hi : i=0∨i=1) : internalHead v i internalLowD (v i 0) := by
  apply internal_triplet i _
    (show (3:Good)≠4 by decide) (show (3:Good)≠6 by decide) (show (4:Good)≠6 by decide)
  · exact h.shared_pure i hi 4 6 (by decide) (by decide) (by decide)
  · exact h.shared_pure i hi 3 4 (by decide) (by decide) (by decide)
  · exact h.shared_pure i hi 3 6 (by decide) (by decide) (by decide)

private theorem internal_low_D_C {v : Valuation} (h : NativeNumeric v)
    (c : v 2 1≤value v 2 internalLowC) :
    internalHead v 2 internalLowD (value v 2 internalLowC) := by
  apply internal_triplet 2 _
    (show (3:Good)≠4 by decide) (show (3:Good)≠6 by decide) (show (4:Good)≠6 by decide)
  · exact (h.c_pure 4 6 (by decide) (by decide) (by decide)).trans c
  · exact (h.c_pure 3 4 (by decide) (by decide) (by decide)).trans c
  · exact (h.c_pure 3 6 (by decide) (by decide) (by decide)).trans c

private theorem internal_low_D_floor {v : Valuation} (h : NativeNumeric v) :
    v 3 2≤value v 3 internalLowD := by
  simp [internalLowD,value]
  linarith only [h.d_paid,h.nonnegative 3 6]

private theorem internal_low_veto {v : Valuation} (h : NativeNumeric v)
    {a b : Good} (a1 : (1:Good)≠a) (b0 : (0:Good)≠b)
    (comp : Complete (![({1,a}:Finset Good),{0,b},internalLowC,internalLowD] :
      Agent→Finset Good))
    (c : v 2 1≤value v 2 internalLowC)
    (strict : v 0 0 < v 0 1+v 0 a) :
    HasCompleteEFX v := by
  let X : Agent→Finset Good := ![{1,a},{0,b},internalLowC,internalLowD]
  have f (i : Agent) : v i (threeAnchors 0 1 2 i)≤value v i (X i) := by
    fin_cases i
    · change v 0 0≤value v 0 ({1,a}:Finset Good)
      rw [value_physical_pair v 0 a1]
      exact strict.le
    · change v 1 0≤value v 1 ({0,b}:Finset Good)
      rw [value_physical_pair v 1 b0]
      exact le_add_of_nonneg_right (h.nonnegative 1 b)
    · exact c
    · exact internal_low_D_floor h
  refine internal_paid_one_large h X comp 3 ?_ f ?_
  · intro j notD
    fin_cases j
    · change ({1,a}:Finset Good).card≤2
      simp [a1]
    · change ({0,b}:Finset Good).card≤2
      simp [b0]
    · change internalLowC.card≤2
      decide
    · exact (notD rfl).elim
  · intro i notD g hg
    fin_cases i
    · exact (internal_low_D_shared h 0 (Or.inl rfl) g hg).trans (f 0)
    · exact (internal_low_D_shared h 1 (Or.inr rfl) g hg).trans (f 1)
    · exact internal_low_D_C h c g hg
    · exact (notD rfl).elim

private theorem internal_low_keep {v : Valuation} (h : NativeNumeric v) (one : NativeOnePad v)
    (aY : internalHead v 0 internalLowY (v 0 0))
    (cFloor : v 2 1≤value v 2 internalLowC)
    (cWhole : value v 2 internalLowY≤value v 2 internalLowC)
    (raw : v 1 3+v 1 4≤v 1 1)
    (b3 : v 1 3+v 1 6≤v 1 1+v 1 7+v 1 8)
    (b4 : v 1 4+v 1 6≤v 1 1+v 1 7+v 1 8) :
    HasCompleteEFX v := by
  let X : Agent→Finset Good := ![{0},internalLowY,internalLowC,internalLowD]
  have comp : Complete X := by unfold X Complete ExistsUnique; decide
  have AX : value v 0 (X 0)=v 0 0 := by simp [X,value]
  have valY : value v 1 internalLowY=v 1 1+v 1 7+v 1 8 := by simp [internalLowY,value,add_assoc]
  have byFloor : v 1 1≤value v 1 (X 1) := by
    change v 1 1≤value v 1 internalLowY
    rw [valY]
    linarith only [h.nonnegative 1 7,h.nonnegative 1 8]
  have Bcap : internalHead v 1 internalLowD (value v 1 internalLowY) := by
    rw [valY]
    apply internal_triplet 1 _
      (show (3:Good)≠4 by decide) (show (3:Good)≠6 by decide) (show (4:Good)≠6 by decide)
    · exact b4
    · exact raw.trans (by linarith only [h.nonnegative 1 7,h.nonnegative 1 8])
    · exact b3
  have Dcap : internalHead v 3 internalLowY (value v 3 internalLowD) := by
    have sumD : value v 3 internalLowD=v 3 3+v 3 4+v 3 6 := by simp [internalLowD,value,add_assoc]
    rw [sumD]
    have yD : v 3 1≤v 3 2 := h.favorites 3 1
    apply internal_triplet 3 _
      (show (1:Good)≠7 by decide) (show (1:Good)≠8 by decide) (show (7:Good)≠8 by decide)
    · linarith only [h.d_top 7 8 (by decide) (by decide) (by decide),h.nonnegative 3 6]
    · linarith only [one 7 (by decide),yD,h.nonnegative 3 6]
    · linarith only [one 8 (by decide),yD,h.nonnegative 3 6]
  refine internal_paid_template h X comp ?_ byFloor ?_ ?_
  · intro i ib
    fin_cases i
    · exact AX.ge
    · exact (ib rfl).elim
    · exact cFloor
    · exact internal_low_D_floor h
  · intro j jb jSmall
    fin_cases j
    · exact internal_small_B_x h
    · exact (jb rfl).elim
    · exact internal_low_b_ticket h
    · change internalLowD.card≤2 at jSmall
      exact ((by decide : ¬ (internalLowD.card≤2)) jSmall).elim
  · intro i j ij big
    fin_cases j
    · change 2<({0}:Finset Good).card at big
      exact ((by decide : ¬ (2<({0}:Finset Good).card)) big).elim
    · intro g hg
      fin_cases i
      · exact (aY g hg).trans AX.ge
      · exact (ij rfl).elim
      · exact (value_erase_le v h.nonnegative 2 internalLowY g hg).trans cWhole
      · exact Dcap g hg
    · change 2<internalLowC.card at big
      exact ((by decide : ¬ (2<internalLowC.card)) big).elim
    · intro g hg
      fin_cases i
      · exact (internal_low_D_shared h 0 (Or.inl rfl) g hg).trans AX.ge
      · exact Bcap g hg
      · exact internal_low_D_C h cFloor g hg
      · exact (ij rfl).elim

private theorem internal_low_cash {v : Valuation} (h : NativeNumeric v)
    {m n : Good} (mNative : 3≤m.val) (nNative : 3≤n.val)
    (mp5 : m≠(5:Good)) (mp6 : m≠(6:Good)) (n2 : (2:Good)≠n)
    (d5 : v 3 5≤v 3 n) (d6 : v 3 6≤v 3 n)
    (d7 : v 3 7≤v 3 n) (d8 : v 3 8≤v 3 n)
    (veto : v 1 1+v 1 7+v 1 8 < v 1 m + v 1 6)
    (aY : internalHead v 0 internalLowY (v 0 0))
    (stock : Complete (![({0}:Finset Good),{m,5,6},internalLowY,{2,n}] : Agent→Finset Good)) :
    HasCompleteEFX v := by
  let W : Finset Good := {m,5,6}
  let Z : Finset Good := {2,n}
  let X : Agent → Finset Good := ![{0},W,internalLowY,Z]
  have AX : value v 0 (X 0)=v 0 0 := by simp [X,value]
  have Dsum : value v 3 Z=v 3 2+v 3 n := value_physical_pair v 3 n2
  have fromY (i : Agent) : value v i internalLowY=v i 1+v i 7+v i 8 := by
    simp [internalLowY,value,add_assoc]
  have fromW : value v 1 W=v 1 m+v 1 5+v 1 6 := by
    have nm : m∉({5,6}:Finset Good) := by simp [mp5,mp6]
    unfold W value
    rw [Finset.sum_insert nm]
    change v 1 m+value v 1 ({5,6}:Finset Good)=_
    rw [value_physical_pair v 1 (by decide),add_assoc]
  have bWhole : value v 1 internalLowY≤value v 1 W := by
    rw [fromY,fromW]
    linarith only [veto,h.nonnegative 1 5]
  have bFloor : v 1 1≤value v 1 W := by
    apply LE.le.trans _ bWhole
    rw [fromY]
    linarith only [h.nonnegative 1 7,h.nonnegative 1 8]
  have cFloor : v 2 1≤value v 2 internalLowY := by
    rw [fromY]
    linarith only [h.nonnegative 2 7,h.nonnegative 2 8]
  have dFloor : v 3 2≤value v 3 Z := by
    rw [Dsum]
    exact le_add_of_nonneg_right (h.nonnegative 3 n)
  have aW : internalHead v 0 W (v 0 0) := by
    apply internal_triplet 0 _ mp5 mp6 (show (5:Good)≠6 by decide)
    · exact h.shared_pure 0 (Or.inl rfl) 5 6 (by decide) (by decide) (by decide)
    · exact h.shared_pure 0 (Or.inl rfl) m 5 mNative (by decide) mp5
    · exact h.shared_pure 0 (Or.inl rfl) m 6 mNative (by decide) mp6
  have cW : internalHead v 2 W (v 2 1) := by
    apply internal_triplet 2 _ mp5 mp6 (show (5:Good)≠6 by decide)
    · exact h.c_pure 5 6 (by decide) (by decide) (by decide)
    · exact h.c_pure m 5 mNative (by decide) mp5
    · exact h.c_pure m 6 mNative (by decide) mp6
  have dW : internalHead v 3 W (value v 3 Z) := by
    rw [Dsum]
    apply internal_triplet 3 _ mp5 mp6 (show (5:Good)≠6 by decide)
    · linarith only [show v 3 5≤v 3 2 from h.favorites 3 5,d6]
    · linarith only [show v 3 m≤v 3 2 from h.favorites 3 m,d5]
    · linarith only [show v 3 m≤v 3 2 from h.favorites 3 m,d6]
  have dY : internalHead v 3 internalLowY (value v 3 Z) := by
    rw [Dsum]
    apply internal_triplet 3 _
      (show (1:Good)≠7 by decide) (show (1:Good)≠8 by decide) (show (7:Good)≠8 by decide)
    · linarith only [show v 3 7≤v 3 2 from h.favorites 3 7,d8]
    · linarith only [show v 3 1≤v 3 2 from h.favorites 3 1,d7]
    · linarith only [show v 3 1≤v 3 2 from h.favorites 3 1,d8]
  refine internal_paid_template h X stock ?_ bFloor ?_ ?_
  · intro i ib
    fin_cases i
    · exact AX.ge
    · exact (ib rfl).elim
    · exact cFloor
    · exact dFloor
  · intro j jb jSmall
    fin_cases j
    · exact internal_small_B_x h
    · exact (jb rfl).elim
    · change internalLowY.card≤2 at jSmall
      exact ((by decide : ¬ (internalLowY.card≤2)) jSmall).elim
    · change internalHead v 1 Z (v 1 1)
      apply internal_head_small_bound h Z jSmall
      intro k hk
      change k∈({2,n}:Finset Good) at hk
      simp only [Finset.mem_insert,Finset.mem_singleton] at hk
      rcases hk with rfl|rfl
      · exact h.b_order
      · exact h.b_pure _ nNative
  · intro i j ij big
    fin_cases j
    · change 2<({0}:Finset Good).card at big
      exact ((by decide : ¬ (2<({0}:Finset Good).card)) big).elim
    · intro g hg
      fin_cases i
      · exact (aW g hg).trans AX.ge
      · exact (ij rfl).elim
      · exact (cW g hg).trans cFloor
      · exact dW g hg
    · intro g hg
      fin_cases i
      · exact (aY g hg).trans AX.ge
      · exact (value_erase_le v h.nonnegative 1 internalLowY g hg).trans bWhole
      · exact (ij rfl).elim
      · exact dY g hg
    · change 2<({2,n}:Finset Good).card at big
      simp [n2] at big

/-- Spend an actual A mixed head first; otherwise the only new B bills are
the two native/added-pad heads. An actual shortfall buys its own cash-in. -/
theorem one_pad_internal_low_B
    {v : Valuation} (h : NativeNumeric v) (one : NativeOnePad v)
    (_rank : COutsideRank v)
    (strong : v 2 1 + v 2 7 + v 2 8 < v 2 2 + v 2 5)
    (rawLow : v 1 3 + v 1 4 ≤ v 1 1) :
    HasCompleteEFX v := by
  have cWhole : value v 2 internalLowY≤value v 2 internalLowC := by
    simpa [internalLowY,internalLowC,value,add_assoc] using strong.le
  have cFloor : v 2 1≤value v 2 internalLowC := by
    simp [internalLowC,value]
    linarith only [strong,h.nonnegative 2 7,h.nonnegative 2 8]
  by_cases a7 : v 0 1+v 0 7≤v 0 0
  · by_cases a8 : v 0 1+v 0 8≤v 0 0
    · have aY : internalHead v 0 internalLowY (v 0 0) :=
        internal_triplet 0 _
          (show (1:Good)≠7 by decide) (show (1:Good)≠8 by decide)
          (show (7:Good)≠8 by decide)
          (h.shared_pure 0 (Or.inl rfl) 7 8 (by decide) (by decide) (by decide)) a7 a8
      by_cases b3 : v 1 3+v 1 6≤v 1 1+v 1 7+v 1 8
      · by_cases b4 : v 1 4+v 1 6≤v 1 1+v 1 7+v 1 8
        · exact internal_low_keep h one aY cFloor cWhole rawLow b3 b4
        · exact internal_low_cash h (m := 4) (n := 3)
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (h.d_native 5 (by decide)).1 (h.d_native 6 (by decide)).1
            (h.d_native 7 (by decide)).1 (h.d_native 8 (by decide)).1
            (lt_of_not_ge b4) aY (by unfold Complete ExistsUnique; decide)
      · exact internal_low_cash h (m := 3) (n := 4)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (h.d_native 5 (by decide)).2 (h.d_native 6 (by decide)).2
          (h.d_native 7 (by decide)).2 (h.d_native 8 (by decide)).2
          (lt_of_not_ge b3) aY (by unfold Complete ExistsUnique; decide)
    · exact internal_low_veto h (a := 8) (b := 7) (by decide) (by decide)
        (by unfold Complete ExistsUnique; decide) cFloor (lt_of_not_ge a8)
  · exact internal_low_veto h (a := 7) (b := 8) (by decide) (by decide)
      (by unfold Complete ExistsUnique; decide) cFloor (lt_of_not_ge a7)
theorem one_pad_internal_complete
    {v : Valuation} (h : NativeNumeric v) (one : NativeOnePad v)
    (rank : COutsideRank v)
    (leftGap : v 2 5 + v 2 7 - v 2 6 < v 2 1 - v 2 2)
    (rightGap : v 2 1 - v 2 2 < v 2 5 - v 2 7 - v 2 8) :
    HasCompleteEFX v := by
  have rank' := rank
  rcases rank with ⟨r56,r67,r78⟩
  have nn7 := h.nonnegative 2 7
  by_cases rawLow : v 1 3 + v 1 4 ≤ v 1 1
  · exact one_pad_internal_low_B h one rank' (by linarith) rawLow
  by_cases d57 : v 3 3 + v 3 4 - v 3 2 < v 3 5 + v 3 7
  · exact internal_marked h one (t := 5) (u := 7) (w := 8)
      (by decide) (by decide) (by decide) (by decide)
      (by linarith) (by linarith) (le_of_lt (lt_of_not_ge rawLow)) d57
      (by unfold Complete ExistsUnique; decide) (by unfold Complete ExistsUnique; decide)
  by_cases d58 : v 3 3 + v 3 4 - v 3 2 < v 3 5 + v 3 8
  · exact internal_marked h one (t := 5) (u := 8) (w := 7)
      (by decide) (by decide) (by decide) (by decide)
      (by linarith) (by linarith) (le_of_lt (lt_of_not_ge rawLow)) d58
      (by unfold Complete ExistsUnique; decide) (by unfold Complete ExistsUnique; decide)
  by_cases d78 : v 3 3 + v 3 4 - v 3 2 < v 3 7 + v 3 8
  · exact internal_marked h one (t := 7) (u := 8) (w := 5)
      (by decide) (by decide) (by decide) (by decide)
      (by linarith) (by linarith) (le_of_lt (lt_of_not_ge rawLow)) d78
      (by unfold Complete ExistsUnique; decide) (by unfold Complete ExistsUnique; decide)
  exact internal_unmarked h one (by linarith) r78 (by linarith)
    leftGap rightGap (le_of_not_gt d57) (le_of_not_gt d58) (le_of_not_gt d78)

end Pro211HigherCap
