import Pro211HigherCap.NativeNumeric

/-!
# The C scalar market and its lower spike

Pinned route: three-anchors-c-scalar-without-b-purchase.md.
Every branch gives an explicit complete physical allocation. Numerical
renaming is discharged by NativeNumeric's bijective goods transport.
All inequalities apply to the actual physical deletion heads.
-/

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

def NativeOnePad (v : Valuation) : Prop :=
  ∀ t : Good, 5 ≤ t.val → v 3 t ≤ v 3 3 + v 3 4 - v 3 2

def COutsideRank (v : Valuation) : Prop :=
  v 2 6 ≤ v 2 5 ∧ v 2 7 ≤ v 2 6 ∧ v 2 8 ≤ v 2 7


private def scalarHead (v : Valuation) (i : Agent) (T : Finset Good) (q : ℝ) : Prop :=
  ∀ g ∈ T, value v i (T.erase g) ≤ q

private theorem scalar_head_mono {v : Valuation} {i : Agent} {T : Finset Good} 
    {r s : ℝ} (head : scalarHead v i T r) (le : r ≤ s) : scalarHead v i T s :=
  fun g hg => (head g hg).trans le

private theorem scalar_head_whole {v : Valuation} (h : NativeNumeric v) (i : Agent)
    (T : Finset Good) (q : ℝ) (le : value v i T ≤ q) : scalarHead v i T q :=
  fun g hg => (value_erase_le v h.nonnegative i T g hg).trans le

private theorem scalar_head_triple {v : Valuation} (i : Agent) (q : ℝ)
    {a b c : Good} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (pairBC : v i b + v i c ≤ q)
    (pairAB : v i a + v i b ≤ q)
    (pairAC : v i a + v i c ≤ q) :
    scalarHead v i ({a,b,c}:Finset Good) q := by
  apply literal_insert_pair_heads i ({b,c}:Finset Good) a q
  · simp [bc]
  · simp [ab,ac]
  · rwa [value_physical_pair v i bc]
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact pairAB
    · exact pairAC

/-- A direct local router: for each owner only bundles designated large need
literal invoices. All other bundles have their actual size checked and are
funded from the observer's favorite, even if an erased label has value zero. -/
private theorem scalar_close {v : Valuation} (h : NativeNumeric v)
    (X : Agent → Finset Good) (cover : Complete X)
    (floor : ∀ i : Agent, v i (threeAnchors 0 1 2 i) ≤ value v i (X i))
    (large : ∀ i j : Agent, i ≠ j → 2 < (X j).card → scalarHead v i (X j) (value v i (X i))) :
    HasCompleteEFX v := by
  refine ⟨X,cover,?_⟩
  intro i j g hg
  by_cases ij : i=j
  · subst j
    exact value_erase_le v h.nonnegative i (X i) g hg
  by_cases card : (X j).card≤2
  · exact (small_bundle_head_le_favorite v h.nonnegative i _ (h.favorites i) (X j) card g hg).trans
      (floor i)
  exact large i j ij (lt_of_not_ge card) g hg

private theorem scalar_close_custom {v : Valuation} (h : NativeNumeric v)
    (X : Agent → Finset Good) (cover : Complete X)
    (small : ∀ i j : Agent, i ≠ j → (X j).card ≤ 2 → scalarHead v i (X j) (value v i (X i)))
    (large : ∀ i j : Agent, i ≠ j → 2 < (X j).card → scalarHead v i (X j) (value v i (X i))) :
    HasCompleteEFX v := by
  refine ⟨X,cover,?_⟩
  intro i j g hg
  by_cases ij : i=j
  · subst j
    exact value_erase_le v h.nonnegative i (X i) g hg
  by_cases card : (X j).card≤2
  · exact small i j ij card g hg
  exact large i j ij (lt_of_not_ge card) g hg


private theorem scalar_A_veto {v : Valuation} (h : NativeNumeric v)
    {r u : Good} (uTail : 6≤u.val)
    (safe : v 2 1≤value v 2 ({2,5,r}:Finset Good))
    (capA : scalarHead v 0 ({2,5,r}:Finset Good) (v 0 0))
    (capB : scalarHead v 1 ({2,5,r}:Finset Good) (v 1 0))
    (capD : scalarHead v 3 ({2,5,r}:Finset Good) (v 3 3+v 3 4))
    {w : Good} (wTail : 6≤w.val)
    (veto : v 0 0 < v 0 1+v 0 u)
    (cover : Complete (![({1,u}:Finset Good),{0,w},{2,5,r},{3,4}] :
      Agent → Finset Good)) :
    HasCompleteEFX v := by
  let X : Agent → Finset Good := ![{1,u},{0,w},{2,5,r},{3,4}]
  have u1 : (1:Good)≠u := by intro eq; subst u; exact (by decide : ¬ 6 ≤ (1:Good).val) uTail
  have w0 : (0:Good)≠w := by intro eq; subst w; exact (by decide : ¬ 6 ≤ (0:Good).val) wTail
  have Dsum := value_physical_pair v 3 (show (3:Good)≠4 by decide)
  have receipt : ∀ i : Agent, v i (threeAnchors 0 1 2 i) ≤ value v i (X i) := by
    intro i
    fin_cases i
    · change v 0 0≤value v 0 ({1,u}:Finset Good)
      rw [value_physical_pair v 0 u1]
      exact veto.le
    · change v 1 0≤value v 1 ({0,w}:Finset Good)
      rw [value_physical_pair v 1 w0]
      exact le_add_of_nonneg_right (h.nonnegative 1 w)
    · exact safe
    · change v 3 2≤value v 3 ({3,4}:Finset Good)
      rw [Dsum]
      exact h.d_paid.le
  refine scalar_close h X cover receipt ?_
  intro i j hij hj
  fin_cases j
  · change 2<({1,u}:Finset Good).card at hj
    simp [u1] at hj
  · change 2<({0,w}:Finset Good).card at hj
    simp [w0] at hj
  · fin_cases i
    · exact scalar_head_mono capA (receipt 0)
    · exact scalar_head_mono capB (receipt 1)
    · exact (hij rfl).elim
    · change scalarHead v 3 ({2,5,r}:Finset Good) (value v 3 ({3,4}:Finset Good))
      rwa [Dsum]
  · change 2<({3,4}:Finset Good).card at hj
    exact ((by decide : ¬ (2 < ({3,4}:Finset Good).card)) hj).elim

private theorem scalar_keep_choice {v : Valuation} (h : NativeNumeric v)
    (B C : Finset Good) (_Bc : B.card=3) (Cc : C.card=3)
    (cover : Complete (![({0}:Finset Good),B,C,{3,4}] : Agent → Finset Good))
    (Cfloor : v 2 1 ≤ value v 2 C)
    (Bfloor : v 1 1 ≤ value v 1 B)
    (Bchoose : value v 1 C ≤ value v 1 B)
    (AB : scalarHead v 0 B (v 0 0))
    (AC : scalarHead v 0 C (v 0 0))
    (CB : scalarHead v 2 B (value v 2 C))
    (DB : scalarHead v 3 B (v 3 3+v 3 4))
    (DC : scalarHead v 3 C (v 3 3+v 3 4)) :
    HasCompleteEFX v := by
  let X : Agent → Finset Good := ![{0},B,C,{3,4}]
  have VP : value v 3 ({3,4}:Finset Good)=v 3 3+v 3 4 :=
    value_physical_pair v 3 (by decide)
  have AX : value v 0 (X 0)=v 0 0 := by simp [X,value]
  have third2 : v 2 (threeAnchors 0 1 2 2) ≤ value v 2 (X 2) := Cfloor
  have third3 : v 3 (threeAnchors 0 1 2 3) ≤ value v 3 (X 3) := by
    change v 3 2≤value v 3 ({3,4}:Finset Good)
    rw [VP]
    exact h.d_paid.le
  refine scalar_close_custom h X cover ?_ ?_
  · intro i j ij hj
    have favorite_paid (hi : i≠1) : v i (threeAnchors 0 1 2 i) ≤ value v i (X i) := by
      fin_cases i
      · exact AX.ge
      · exact (hi rfl).elim
      · exact third2
      · exact third3
    by_cases iB : i=1
    · subst i
      fin_cases j
      · intro g hg
        change g∈({0}:Finset Good) at hg
        simp only [Finset.mem_singleton] at hg
        subst g
        change value v 1 (({0}:Finset Good).erase 0) ≤ value v 1 B
        simpa [value] using (h.nonnegative 1 1).trans Bfloor
      · exact (ij rfl).elim
      · change C.card≤2 at hj
        omega
      · change scalarHead v 1 ({3,4}:Finset Good) (value v 1 B)
        intro g hg
        have b3 := h.b_pure 3 (by decide)
        have b4 := h.b_pure 4 (by decide)
        simp only [Finset.mem_insert,Finset.mem_singleton] at hg
        rcases hg with rfl | rfl
        · have e : ({3,4}:Finset Good).erase 3={4} := by decide
          simpa [e,value] using b4.trans Bfloor
        · have e : ({3,4}:Finset Good).erase 4={3} := by decide
          simpa [e,value] using b3.trans Bfloor
    · intro g hg
      exact (small_bundle_head_le_favorite v h.nonnegative i _ (h.favorites i) (X j) hj g hg).trans
        (favorite_paid iB)
  · intro i j ij hj
    fin_cases j
    · change 2<({0}:Finset Good).card at hj
      exact ((by decide : ¬ (2 < ({0}:Finset Good).card)) hj).elim
    · fin_cases i
      · change scalarHead v 0 B (value v 0 (X 0))
        rwa [AX]
      · exact (ij rfl).elim
      · exact CB
      · change scalarHead v 3 B (value v 3 ({3,4}:Finset Good))
        rwa [VP]
    · fin_cases i
      · change scalarHead v 0 C (value v 0 (X 0))
        rwa [AX]
      · exact scalar_head_whole h 1 C _ Bchoose
      · exact (ij rfl).elim
      · change scalarHead v 3 C (value v 3 ({3,4}:Finset Good))
        rwa [VP]
    · change 2<({3,4}:Finset Good).card at hj
      exact ((by decide : ¬ (2 < ({3,4}:Finset Good).card)) hj).elim

private theorem scalar_tail_ne {g k : Good} (hg : 6≤g.val) (hk : k.val<6) : k≠g := by
  intro E
  subst g
  omega

private theorem scalar_pair_market {v : Valuation} (h : NativeNumeric v) (one : NativeOnePad v)
    {d u w : Good} (dt : 6≤d.val) (ut : 6≤u.val) (wt : 6≤w.val) (uw : u≠w)
    (dp : v 2 d≤v 2 5) (wu : v 2 w≤v 2 u)
    (forward : v 2 1+v 2 u≤v 2 2+v 2 5+v 2 d)
    (reverse : v 2 2+v 2 5≤v 2 1+v 2 u+v 2 w)
    (coverK : Complete (![({0}:Finset Good),{1,u,w},{2,5,d},{3,4}] : Agent→Finset Good))
    (coverS : Complete (![({0}:Finset Good),{2,5,d},{1,u,w},{3,4}] : Agent→Finset Good))
    (coverU : Complete (![({1,u}:Finset Good),{0,w},{2,5,d},{3,4}] : Agent→Finset Good))
    (coverW : Complete (![({1,w}:Finset Good),{0,u},{2,5,d},{3,4}] : Agent→Finset Good)) :
    HasCompleteEFX v := by
  let T : Finset Good := {2,5,d}
  let Y : Finset Good := {1,u,w}
  have u1 : (1:Good)≠u := scalar_tail_ne ut (by decide)
  have w1 : (1:Good)≠w := scalar_tail_ne wt (by decide)
  have d2 : (2:Good)≠d := scalar_tail_ne dt (by decide)
  have dp' : (5:Good)≠d := scalar_tail_ne dt (by decide)
  have z5 : (2:Good)≠5 := by decide
  have tCard : T.card=3 := by simp [T,z5,d2,dp']
  have yCard : Y.card=3 := by simp [Y,u1,w1,uw]
  have Vt (i : Agent) : value v i T=v i 2+v i 5+v i d := by
    have n : 2∉({5,d}:Finset Good) := by simp [z5,d2]
    unfold T value
    rw [Finset.sum_insert n]
    change v i 2 + value v i ({5,d}:Finset Good) = _
    rw [value_physical_pair v i dp',add_assoc]
  have Vy (i : Agent) : value v i Y=v i 1+v i u+v i w := by
    have n : 1∉({u,w}:Finset Good) := by simp [u1,w1]
    unfold Y value
    rw [Finset.sum_insert n]
    change v i 1 + value v i ({u,w}:Finset Good) = _
    rw [value_physical_pair v i uw,add_assoc]
  have dt' : 5≤d.val := by omega
  have ut' : 5≤u.val := by omega
  have wt' : 5≤w.val := by omega
  have hTshared (i : Agent) (hi : i=0 ∨ i=1) : scalarHead v i T (v i 0) :=
    scalar_head_triple i _ z5 d2 dp'
      (h.shared_pure i hi 5 d (by decide) (by omega) dp')
      (h.shared_outside i hi 5 (by decide)) (h.shared_outside i hi d dt')
  have hTD : scalarHead v 3 T (v 3 3+v 3 4) := by
    apply scalar_head_triple 3 _ z5 d2 dp'
    · exact h.d_top 5 d (by decide) (by omega) dp'
    · linarith only [one 5 (by decide)]
    · linarith only [one d dt']
  have hYD : scalarHead v 3 Y (v 3 3+v 3 4) := by
    have yD : v 3 1≤v 3 2 := h.favorites 3 1
    apply scalar_head_triple 3 _ u1 w1 uw
    · exact h.d_top u w (by omega) (by omega) uw
    · linarith only [one u ut',yD]
    · linarith only [one w wt',yD]
  have cT : v 2 1≤value v 2 T := by
    rw [Vt]
    linarith only [forward,h.nonnegative 2 u]
  by_cases aU : v 0 1+v 0 u≤v 0 0
  · by_cases aW : v 0 1+v 0 w≤v 0 0
    · have hYA : scalarHead v 0 Y (v 0 0) :=
        scalar_head_triple 0 _ u1 w1 uw
          (h.shared_pure 0 (Or.inl rfl) u w (by omega) (by omega) uw) aU aW
      have cY : v 2 1≤value v 2 Y := by
        rw [Vy]
        linarith only [h.nonnegative 2 u,h.nonnegative 2 w]
      have bY : v 1 1≤value v 1 Y := by
        rw [Vy]
        linarith only [h.nonnegative 1 u,h.nonnegative 1 w]
      by_cases bPref : value v 1 T≤value v 1 Y
      · refine scalar_keep_choice h Y T yCard tCard coverK cT bY bPref hYA
          (hTshared 0 (Or.inl rfl)) ?_ hYD hTD
        rw [Vt]
        apply scalar_head_triple 2 _ u1 w1 uw
        · exact (h.c_pure u w (by omega) (by omega) uw).trans (by rwa [Vt] at cT)
        · exact forward
        · linarith only [wu,forward]
      · have bPref' : value v 1 Y≤value v 1 T := le_of_lt (lt_of_not_ge bPref)
        refine scalar_keep_choice h T Y tCard yCard coverS cY (bY.trans bPref') bPref'
          (hTshared 0 (Or.inl rfl)) hYA ?_ hTD hYD
        rw [Vy]
        apply scalar_head_triple 2 _ z5 d2 dp'
        · exact (h.c_pure 5 d (by decide) (by omega) dp').trans (by rwa [Vy] at cY)
        · exact reverse
        · linarith only [dp,reverse]
    · exact scalar_A_veto h wt cT (hTshared 0 (Or.inl rfl)) (hTshared 1 (Or.inr rfl))
        hTD ut (lt_of_not_ge aW) coverW
  · exact scalar_A_veto h ut cT (hTshared 0 (Or.inl rfl)) (hTshared 1 (Or.inr rfl))
      hTD wt (lt_of_not_ge aU) coverU


theorem one_pad_scalar_ab
    {v : Valuation} (h : NativeNumeric v) (one : NativeOnePad v)
    (rank : COutsideRank v)
    (forward : v 2 1 + v 2 7 ≤ v 2 2 + v 2 5 + v 2 6)
    (reverse : v 2 2 + v 2 5 ≤ v 2 1 + v 2 7 + v 2 8) :
    HasCompleteEFX v := by
  rcases rank with ⟨r56,r67,r78⟩
  exact scalar_pair_market h one (d := 6) (u := 7) (w := 8)
    (by decide) (by decide) (by decide) (by decide)
    (by linarith) (by linarith) forward reverse
    (by unfold Complete ExistsUnique; decide)
    (by unfold Complete ExistsUnique; decide)
    (by unfold Complete ExistsUnique; decide)
    (by unfold Complete ExistsUnique; decide)

theorem one_pad_scalar_ac
    {v : Valuation} (h : NativeNumeric v) (one : NativeOnePad v)
    (rank : COutsideRank v)
    (forward : v 2 1 + v 2 6 ≤ v 2 2 + v 2 5 + v 2 7)
    (reverse : v 2 2 + v 2 5 ≤ v 2 1 + v 2 6 + v 2 8) :
    HasCompleteEFX v := by
  rcases rank with ⟨r56,r67,r78⟩
  exact scalar_pair_market h one (d := 7) (u := 6) (w := 8)
    (by decide) (by decide) (by decide) (by decide)
    (by linarith) (by linarith) forward reverse
    (by unfold Complete ExistsUnique; decide)
    (by unfold Complete ExistsUnique; decide)
    (by unfold Complete ExistsUnique; decide)
    (by unfold Complete ExistsUnique; decide)

theorem one_pad_scalar_ad
    {v : Valuation} (h : NativeNumeric v) (one : NativeOnePad v)
    (rank : COutsideRank v)
    (forward : v 2 1 + v 2 6 ≤ v 2 2 + v 2 5 + v 2 8)
    (reverse : v 2 2 + v 2 5 ≤ v 2 1 + v 2 6 + v 2 7) :
    HasCompleteEFX v := by
  rcases rank with ⟨r56,r67,r78⟩
  exact scalar_pair_market h one (d := 8) (u := 6) (w := 7)
    (by decide) (by decide) (by decide) (by decide)
    (by linarith) (by linarith) forward reverse
    (by unfold Complete ExistsUnique; decide)
    (by unfold Complete ExistsUnique; decide)
    (by unfold Complete ExistsUnique; decide)
    (by unfold Complete ExistsUnique; decide)



private def scalarWideStock : Finset Good := {1,6,7,8}
private def scalarCpair : Finset Good := {2,5}
private def scalarDpair : Finset Good := {3,4}

private theorem scalar_wide_ticket {v : Valuation} (i : Agent) (q : ℝ)
    (p0 : v i 6+v i 7+v i 8≤q)
    (p6 : v i 1+v i 7+v i 8≤q)
    (p7 : v i 1+v i 6+v i 8≤q)
    (p8 : v i 1+v i 6+v i 7≤q) :
    scalarHead v i scalarWideStock q := by
  intro g hg
  simp only [scalarWideStock,Finset.mem_insert,Finset.mem_singleton] at hg
  rcases hg with rfl|rfl|rfl|rfl
  · have e : scalarWideStock.erase 1=({6,7,8}:Finset Good) := by decide
    simpa [e,value,add_assoc] using p0
  · have e : scalarWideStock.erase 6=({1,7,8}:Finset Good) := by decide
    simpa [e,value,add_assoc] using p6
  · have e : scalarWideStock.erase 7=({1,6,8}:Finset Good) := by decide
    simpa [e,value,add_assoc] using p7
  · have e : scalarWideStock.erase 8=({1,6,7}:Finset Good) := by decide
    simpa [e,value,add_assoc] using p8

private theorem scalar_B_small {v : Valuation} (h : NativeNumeric v)
    {T : Finset Good} (c : T.card≤2)
    (atoms : ∀ t∈T, v 1 t≤v 1 1) : scalarHead v 1 T (v 1 1) := by
  intro k hk
  have cc : (T.erase k).card≤1 := by
    have h' := Finset.card_erase_of_mem hk
    omega
  have hx : ((T.erase k).card:ℝ)≤1 := by exact_mod_cast cc
  calc
    value v 1 (T.erase k) ≤ ∑ _a ∈ T.erase k, v 1 1 :=
      Finset.sum_le_sum (fun t ht => atoms t (Finset.mem_of_mem_erase ht))
    _ = ((T.erase k).card:ℝ)*v 1 1 := by simp [nsmul_eq_mul]
    _ ≤ v 1 1 := by simpa using mul_le_mul_of_nonneg_right hx (h.nonnegative 1 1)

private theorem scalar_B_Csmall {v : Valuation} (h : NativeNumeric v) :
    scalarHead v 1 scalarCpair (v 1 1) := by
  apply scalar_B_small h (by decide)
  intro t ht
  simp only [scalarCpair, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · exact h.b_order
  · exact h.b_pure 5 (by decide)

private theorem scalar_B_Dsmall {v : Valuation} (h : NativeNumeric v) :
    scalarHead v 1 scalarDpair (v 1 1) := by
  apply scalar_B_small h (by decide)
  intro t ht
  simp only [scalarDpair, Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl <;> exact h.b_pure _ (by decide)

private theorem scalar_wide_singletonB {v : Valuation} (h : NativeNumeric v) :
    scalarHead v 1 ({0}:Finset Good) (v 1 1) := by
  intro k hk
  simp only [Finset.mem_singleton] at hk
  subst k
  simpa [value] using h.nonnegative 1 1

private theorem scalar_wide_hold {v : Valuation} (h : NativeNumeric v)
    (B D : Finset Good) (cover : Complete (![({0}:Finset Good),B,scalarCpair,D] : Agent→Finset Good))
    (orient : (B=scalarWideStock ∧ D=scalarDpair) ∨ (B=scalarDpair ∧ D=scalarWideStock))
    (cFloor : v 2 1≤value v 2 scalarCpair)
    (bFloor : v 1 1≤value v 1 B)
    (dFloor : v 3 2≤value v 3 D)
    (aCut : scalarHead v 0 scalarWideStock (v 0 0))
    (cCut : scalarHead v 2 scalarWideStock (value v 2 scalarCpair))
    (bCut : scalarHead v 1 scalarWideStock (value v 1 B))
    (dCut : scalarHead v 3 scalarWideStock (value v 3 D)) :
    HasCompleteEFX v := by
  let X : Agent → Finset Good := ![{0},B,scalarCpair,D]
  have V0 : value v 0 (X 0)=v 0 0 := by simp [X,value]
  have isLarge {S : Finset Good} (hS : S=scalarWideStock ∨ S=scalarDpair) (hc : 2<S.card) :
      S=scalarWideStock := by
    rcases hS with hS|rfl
    · exact hS
    · exact ((by decide : ¬ (2<scalarDpair.card)) hc).elim
  have isSmall {S : Finset Good} (hS : S=scalarWideStock ∨ S=scalarDpair) (hc : S.card≤2) :
      S=scalarDpair := by
    rcases hS with rfl|hS
    · exact ((by decide : ¬ (scalarWideStock.card≤2)) hc).elim
    · exact hS
  have Bo : B=scalarWideStock ∨ B=scalarDpair := orient.elim (fun e => Or.inl e.1)
    (fun e => Or.inr e.1)
  have Do : D=scalarWideStock ∨ D=scalarDpair := orient.elim (fun e => Or.inr e.2)
    (fun e => Or.inl e.2)
  refine scalar_close_custom h X cover ?_ ?_
  · intro i j ij hj
    have ff (hi : i≠1) : v i (threeAnchors 0 1 2 i)≤value v i (X i) := by
      fin_cases i
      · exact V0.ge
      · exact (hi rfl).elim
      · exact cFloor
      · exact dFloor
    by_cases isB : i=1
    · subst i
      fin_cases j
      · exact scalar_head_mono (scalar_wide_singletonB h) bFloor
      · exact (ij rfl).elim
      · exact scalar_head_mono (scalar_B_Csmall h) bFloor
      · change D.card≤2 at hj
        change scalarHead v 1 D (value v 1 B)
        rw [isSmall Do hj]
        exact scalar_head_mono (scalar_B_Dsmall h) bFloor
    intro k hk
    exact (small_bundle_head_le_favorite v h.nonnegative i _ (h.favorites i) (X j) hj k hk).trans
      (ff isB)
  · intro i j ij hj
    have Dall (S : Finset Good) (e : S=scalarWideStock) :
        scalarHead v i S (value v i (X i)) := by
      subst S
      fin_cases i
      · exact scalar_head_mono aCut V0.ge
      · exact bCut
      · exact cCut
      · exact dCut
    fin_cases j
    · change 2<({0}:Finset Good).card at hj
      exact ((by decide : ¬ (2<({0}:Finset Good).card)) hj).elim
    · change 2<B.card at hj
      exact Dall B (isLarge Bo hj)
    · change 2<scalarCpair.card at hj
      exact ((by decide : ¬ (2<scalarCpair.card)) hj).elim
    · change 2<D.card at hj
      exact Dall D (isLarge Do hj)

private theorem scalar_wide_spent_stock (t : Good) (ht : t∈scalarWideStock) :
    Complete (![scalarWideStock.erase t, {0,t}, scalarCpair, scalarDpair] : Agent→Finset Good) := by
  simp only [scalarWideStock,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl <;> unfold Complete ExistsUnique <;> decide

private theorem scalar_wide_spend_A {v : Valuation} (h : NativeNumeric v) (one : NativeOnePad v)
    {t : Good} (ht : t∈scalarWideStock)
    (paid : v 0 0<value v 0 (scalarWideStock.erase t))
    (cFloor : v 2 1≤value v 2 scalarCpair)
    (bCut : scalarHead v 1 scalarWideStock (value v 1 scalarDpair))
    (cCut : scalarHead v 2 scalarWideStock (value v 2 scalarCpair)) :
    HasCompleteEFX v := by
  let T := scalarWideStock.erase t
  let X : Agent→Finset Good := ![T,{0,t},scalarCpair,scalarDpair]
  have dPrice : value v 3 scalarDpair = v 3 3+v 3 4 :=
    value_physical_pair v 3 (by decide)
  have bOld : value v 1 scalarDpair≤v 1 0 := by
    change value v 1 ({3,4}:Finset Good)≤v 1 0
    rw [value_physical_pair v 1 (by decide)]
    exact h.shared_pure 1 (Or.inr rfl) 3 4 (by decide) (by decide) (by decide)
  have n0 : ∀ k∈scalarWideStock, k≠(0:Good) := by decide
  have bSize : ({0,t}:Finset Good).card=2 := by simp [Ne.symm (n0 t ht)]
  have ff (i : Agent) : v i (threeAnchors 0 1 2 i)≤value v i (X i) := by
    fin_cases i
    · exact paid.le
    · change v 1 0≤value v 1 ({0,t}:Finset Good)
      rw [value_physical_pair v 1 (Ne.symm (n0 t ht))]
      exact le_add_of_nonneg_right (h.nonnegative 1 t)
    · exact cFloor
    · change v 3 2≤value v 3 scalarDpair
      rw [dPrice]
      exact h.d_paid.le
  refine scalar_close h X (scalar_wide_spent_stock t ht) ff ?_
  intro i j ij hj
  fin_cases j
  · change scalarHead v i T (value v i (X i))
    fin_cases i
    · exact (ij rfl).elim
    · exact scalar_head_whole h 1 T _ ((bCut t ht).trans (bOld.trans (ff 1)))
    · exact scalar_head_whole h 2 T _ (cCut t ht)
    · change scalarHead v 3 T (value v 3 scalarDpair)
      rw [dPrice]
      intro k hk
      have c : (T.erase k).card=2 := by
        change (scalarWideStock.erase t |>.erase k).card=2
        rw [Finset.card_erase_of_mem hk,Finset.card_erase_of_mem ht,
          show scalarWideStock.card=4 by decide]
      obtain ⟨a,b,ab,e⟩ := Finset.card_eq_two.mp c
      have aw : a∈scalarWideStock := by
        have a' : a∈T.erase k := by rw [e]; simp
        exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase a')
      have bw : b∈scalarWideStock := by
        have b' : b∈T.erase k := by rw [e]; simp
        exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase b')
      have class' : ∀ g∈scalarWideStock, g=(1:Good) ∨ 5≤g.val := by decide
      rw [e,value_physical_pair v 3 ab]
      have yD : v 3 1≤v 3 2 := h.favorites 3 1
      rcases class' a aw with ae|at'
      · subst a
        have bge := (class' b bw).resolve_left (Ne.symm ab)
        linarith only [one b bge,yD]
      rcases class' b bw with be|bt
      · subst b
        linarith only [one a at',yD]
      exact h.d_top a b (by omega) (by omega) ab
  · change 2<({0,t}:Finset Good).card at hj
    omega
  · change 2<scalarCpair.card at hj
    exact ((by decide : ¬ (2<scalarCpair.card)) hj).elim
  · change 2<scalarDpair.card at hj
    exact ((by decide : ¬ (2<scalarDpair.card)) hj).elim

theorem one_pad_lower_wide
    {v : Valuation} (h : NativeNumeric v) (one : NativeOnePad v)
    (rank : COutsideRank v)
    (strong : v 2 1 + v 2 6 + v 2 7 ≤ v 2 2 + v 2 5)
    (b67 : v 1 1 + v 1 6 + v 1 7 < v 1 3 + v 1 4)
    (b68 : v 1 1 + v 1 6 + v 1 8 < v 1 3 + v 1 4)
    (b78 : v 1 1 + v 1 7 + v 1 8 < v 1 3 + v 1 4) :
    HasCompleteEFX v := by
  rcases rank with ⟨_,r67,r78⟩
  have dPrice (i : Agent) : value v i scalarDpair=v i 3+v i 4 :=
    value_physical_pair v i (by decide)
  have cPrice : value v 2 scalarCpair=v 2 2+v 2 5 := value_physical_pair v 2 (by decide)
  have cFloor : v 2 1≤value v 2 scalarCpair := by
    rw [cPrice]
    linarith only [strong,h.nonnegative 2 6,h.nonnegative 2 7]
  have cCut : scalarHead v 2 scalarWideStock (value v 2 scalarCpair) := by
    rw [cPrice]
    apply scalar_wide_ticket 2 _
    · linarith only [strong,show v 2 8≤v 2 1 from h.favorites 2 8]
    · linarith only [strong,r67,r78]
    · linarith only [strong,r78]
    · exact strong
  have bCut : scalarHead v 1 scalarWideStock (value v 1 scalarDpair) := by
    rw [dPrice]
    apply scalar_wide_ticket 1 _
    · linarith only [b67,h.b_pure 8 (by decide)]
    · exact b78.le
    · exact b68.le
    · exact b67.le
  by_cases aGuard : scalarHead v 0 scalarWideStock (v 0 0)
  · have aWB : v 1 1≤value v 1 scalarWideStock := by
      simp [scalarWideStock,value,add_assoc]
      linarith only [h.nonnegative 1 6,h.nonnegative 1 7,h.nonnegative 1 8]
    have aDB : v 1 1≤value v 1 scalarDpair := by
      rw [dPrice]
      linarith only [b67,h.nonnegative 1 6,h.nonnegative 1 7]
    have baseD : v 3 2≤value v 3 scalarDpair := by rw [dPrice]; exact h.d_paid.le
    by_cases dw : value v 3 scalarWideStock≤value v 3 scalarDpair
    · exact scalar_wide_hold h _ _ (by unfold Complete ExistsUnique; decide)
        (Or.inl ⟨rfl,rfl⟩) cFloor aWB baseD aGuard cCut
        (scalar_head_whole h 1 scalarWideStock _ le_rfl)
        (scalar_head_whole h 3 scalarWideStock _ dw)
    · exact scalar_wide_hold h _ _ (by unfold Complete ExistsUnique; decide)
        (Or.inr ⟨rfl,rfl⟩) cFloor aDB (baseD.trans (le_of_lt (lt_of_not_ge dw))) aGuard cCut bCut
        (scalar_head_whole h 3 scalarWideStock _ le_rfl)
  · have bad : ∃ t∈scalarWideStock, v 0 0<value v 0 (scalarWideStock.erase t) := by
      by_contra! hs
      exact aGuard hs
    obtain ⟨t,ht,paid⟩ := bad
    exact scalar_wide_spend_A h one ht paid cFloor bCut cCut

private theorem scalar_lower_paid {v : Valuation} (h : NativeNumeric v) (one : NativeOnePad v)
    {u w k : Good} (ut : 5≤u.val) (wt : 5≤w.val) (kt : 5≤k.val) (uw : u≠w)
    (minK : v 1 k≤v 1 u)
    (bBuy : v 1 3+v 1 4≤v 1 1+v 1 u+v 1 w)
    (cFloor : v 2 1≤value v 2 scalarCpair)
    (cV : value v 2 ({1,u,w}:Finset Good)≤value v 2 scalarCpair)
    (cover0 : Complete (![({0}:Finset Good),{1,u,w},scalarCpair,{3,4,k}] : Agent→Finset Good))
    (coverU : Complete (![({1,u}:Finset Good),{0,w},scalarCpair,{3,4,k}] : Agent→Finset Good))
    (coverW : Complete (![({1,w}:Finset Good),{0,u},scalarCpair,{3,4,k}] : Agent→Finset Good)) :
    HasCompleteEFX v := by
  let P : Finset Good := {3,4,k}
  let Y : Finset Good := {1,u,w}
  have oldNe (g : Good) (hg : 5≤g.val) (p : Good) (hp : p.val<5) : p≠g := by
    intro E
    subst g
    omega
  have u1 : (1:Good)≠u := oldNe u ut 1 (by decide)
  have w1 : (1:Good)≠w := oldNe w wt 1 (by decide)
  have k3 : (3:Good)≠k := oldNe k kt 3 (by decide)
  have k4 : (4:Good)≠k := oldNe k kt 4 (by decide)
  have pq : (3:Good)≠4 := by decide
  have sumP (i : Agent) : value v i P=v i 3+v i 4+v i k := by
    have n : 3∉({4,k}:Finset Good) := by simp [pq,k3]
    unfold P value
    rw [Finset.sum_insert n]
    change v i 3+value v i ({4,k}:Finset Good)=_
    rw [value_physical_pair v i k4,add_assoc]
  have sumY (i : Agent) : value v i Y=v i 1+v i u+v i w := by
    have n : 1∉({u,w}:Finset Good) := by simp [u1,w1]
    unfold Y value
    rw [Finset.sum_insert n]
    change v i 1+value v i ({u,w}:Finset Good)=_
    rw [value_physical_pair v i uw,add_assoc]
  have Pshared (i : Agent) (hi : i=0∨i=1) : scalarHead v i P (v i 0) :=
    scalar_head_triple i _ pq k3 k4
      (h.shared_pure i hi 4 k (by decide) (by omega) k4)
      (h.shared_pure i hi 3 4 (by decide) (by decide) pq)
      (h.shared_pure i hi 3 k (by decide) (by omega) k3)
  have PC : scalarHead v 2 P (value v 2 scalarCpair) :=
    scalar_head_mono (scalar_head_triple 2 (v 2 1) pq k3 k4
      (h.c_pure 4 k (by decide) (by omega) k4)
      (h.c_pure 3 4 (by decide) (by decide) pq)
      (h.c_pure 3 k (by decide) (by omega) k3)) cFloor
  have dP : v 3 2≤value v 3 P := by
    rw [sumP]
    linarith only [h.d_paid,h.nonnegative 3 k]
  have finish_veto {a b : Good} (bt : 5≤b.val) (at' : 5≤a.val)
      (c : Complete (![({1,a}:Finset Good),{0,b},scalarCpair,P] : Agent→Finset Good))
      (veto : v 0 0 < v 0 1+v 0 a) : HasCompleteEFX v := by
    let X : Agent→Finset Good := ![{1,a},{0,b},scalarCpair,P]
    have an : (1:Good)≠a := oldNe a at' 1 (by decide)
    have bn : (0:Good)≠b := oldNe b bt 0 (by decide)
    have floors (i : Agent) : v i (threeAnchors 0 1 2 i)≤value v i (X i) := by
      fin_cases i
      · change v 0 0≤value v 0 ({1,a}:Finset Good)
        rw [value_physical_pair v 0 an]
        exact veto.le
      · change v 1 0≤value v 1 ({0,b}:Finset Good)
        rw [value_physical_pair v 1 bn]
        exact le_add_of_nonneg_right (h.nonnegative 1 b)
      · exact cFloor
      · exact dP
    refine scalar_close h X c floors ?_
    intro i j ij hj
    fin_cases j
    · change 2<({1,a}:Finset Good).card at hj
      simp [an] at hj
    · change 2<({0,b}:Finset Good).card at hj
      simp [bn] at hj
    · change 2<scalarCpair.card at hj
      exact ((by decide : ¬ (2<scalarCpair.card)) hj).elim
    · fin_cases i
      · exact scalar_head_mono (Pshared 0 (Or.inl rfl)) (floors 0)
      · exact scalar_head_mono (Pshared 1 (Or.inr rfl)) (floors 1)
      · exact PC
      · exact (ij rfl).elim
  by_cases au : v 0 1+v 0 u≤v 0 0
  · by_cases aw : v 0 1+v 0 w≤v 0 0
    · let X : Agent→Finset Good := ![{0},Y,scalarCpair,P]
      have AX : value v 0 (X 0)=v 0 0 := by simp [X,value]
      have pc : P.card=3 := by simp [P,pq,k3,k4]
      have bY : v 1 1≤value v 1 Y := by
        rw [sumY]
        linarith only [h.nonnegative 1 u,h.nonnegative 1 w]
      have bP : scalarHead v 1 P (value v 1 Y) := by
        rw [sumY]
        apply scalar_head_triple 1 _ pq k3 k4
        · linarith only [h.b_pure 4 (by decide),minK,h.nonnegative 1 w]
        · exact bBuy
        · linarith only [h.b_pure 3 (by decide),minK,h.nonnegative 1 w]
      have dY : scalarHead v 3 Y (value v 3 P) := by
        rw [sumP]
        have yD : v 3 1≤v 3 2 := h.favorites 3 1
        apply scalar_head_triple 3 _ u1 w1 uw
        · linarith only [h.d_top u w (by omega) (by omega) uw,h.nonnegative 3 k]
        · linarith only [one u ut,yD,h.nonnegative 3 k]
        · linarith only [one w wt,yD,h.nonnegative 3 k]
      have aY := scalar_head_triple 0 _ u1 w1 uw
        (h.shared_pure 0 (Or.inl rfl) u w (by omega) (by omega) uw) au aw
      refine scalar_close_custom h X cover0 ?_ ?_
      · intro i j ij small
        have f (ne : i≠1) : v i (threeAnchors 0 1 2 i)≤value v i (X i) := by
          fin_cases i
          · exact AX.ge
          · exact (ne rfl).elim
          · exact cFloor
          · exact dP
        by_cases iB : i=1
        · subst i
          fin_cases j
          · exact scalar_head_mono (scalar_wide_singletonB h) bY
          · exact (ij rfl).elim
          · exact scalar_head_mono (scalar_B_Csmall h) bY
          · change P.card≤2 at small
            omega
        · intro g hg
          exact (small_bundle_head_le_favorite v h.nonnegative i _ (h.favorites i)
            (X j) small g hg).trans (f iB)
      · intro i j ij big
        fin_cases j
        · change 2<({0}:Finset Good).card at big
          exact ((by decide : ¬ (2<({0}:Finset Good).card)) big).elim
        · fin_cases i
          · exact scalar_head_mono aY AX.ge
          · exact (ij rfl).elim
          · exact scalar_head_whole h 2 Y _ cV
          · exact dY
        · change 2<scalarCpair.card at big
          exact ((by decide : ¬ (2<scalarCpair.card)) big).elim
        · fin_cases i
          · exact scalar_head_mono (Pshared 0 (Or.inl rfl)) AX.ge
          · exact bP
          · exact PC
          · exact (ij rfl).elim
    · exact finish_veto ut wt coverW (lt_of_not_ge aw)
  · exact finish_veto wt ut coverU (lt_of_not_ge au)

/-- Complete the lower C price spike without an additional B purchase
assumption. The B-cheapest physical good remains at D on paid calls. -/
theorem one_pad_lower_spike
    {v : Valuation} (h : NativeNumeric v) (one : NativeOnePad v)
    (rank : COutsideRank v)
    (strong : v 2 1 + v 2 6 + v 2 7 ≤ v 2 2 + v 2 5) :
    HasCompleteEFX v := by
  have rank' := rank
  rcases rank with ⟨_,r67,r78⟩
  have cPrice : value v 2 scalarCpair=v 2 2+v 2 5 := value_physical_pair v 2 (by decide)
  have cFloor : v 2 1≤value v 2 scalarCpair := by
    rw [cPrice]
    linarith only [strong,h.nonnegative 2 6,h.nonnegative 2 7]
  by_cases mn6 : v 1 6 ≤ v 1 7 ∧ v 1 6 ≤ v 1 8
  · rcases mn6 with ⟨m67,m68⟩
    by_cases bBuy : v 1 3+v 1 4≤v 1 1+v 1 7+v 1 8
    · refine scalar_lower_paid h one (u := 7) (w := 8) (k := 6)
        (by decide) (by decide) (by decide) (by decide)
        m67 bBuy cFloor ?_ (by unfold Complete ExistsUnique; decide)
          (by unfold Complete ExistsUnique; decide)
          (by unfold Complete ExistsUnique; decide)
      rw [cPrice]
      simp [value,add_assoc]
      linarith only [strong,r67,r78]
    · exact one_pad_lower_wide h one rank' strong (by linarith) (by linarith) (by linarith)
  by_cases mn7 : v 1 7 ≤ v 1 6 ∧ v 1 7 ≤ v 1 8
  · rcases mn7 with ⟨m76,m78⟩
    by_cases bBuy : v 1 3+v 1 4≤v 1 1+v 1 6+v 1 8
    · refine scalar_lower_paid h one (u := 6) (w := 8) (k := 7)
        (by decide) (by decide) (by decide) (by decide)
        m76 bBuy cFloor ?_ (by unfold Complete ExistsUnique; decide)
          (by unfold Complete ExistsUnique; decide)
          (by unfold Complete ExistsUnique; decide)
      rw [cPrice]
      simp [value,add_assoc]
      linarith only [strong,r67,r78]
    · exact one_pad_lower_wide h one rank' strong (by linarith) (by linarith) (by linarith)
  have m86 : v 1 8≤v 1 6 := by
    rcases (not_and_or.mp mn6) with f | f <;> rcases (not_and_or.mp mn7) with g | g <;> linarith
  have m87 : v 1 8≤v 1 7 := by
    rcases (not_and_or.mp mn6) with f | f <;> rcases (not_and_or.mp mn7) with g | g <;> linarith
  by_cases bBuy : v 1 3+v 1 4≤v 1 1+v 1 6+v 1 7
  · refine scalar_lower_paid h one (u := 6) (w := 7) (k := 8)
      (by decide) (by decide) (by decide) (by decide)
      m86 bBuy cFloor ?_ (by unfold Complete ExistsUnique; decide)
        (by unfold Complete ExistsUnique; decide)
        (by unfold Complete ExistsUnique; decide)
    rw [cPrice]
    simpa [value,add_assoc] using strong
  · exact one_pad_lower_wide h one rank' strong (by linarith) (by linarith) (by linarith)

end Pro211HigherCap
