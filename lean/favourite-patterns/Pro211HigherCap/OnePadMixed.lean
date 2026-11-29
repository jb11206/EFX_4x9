import Pro211HigherCap.UpperPaidTriplet
import Pro211HigherCap.NativePaddedRoute

/-!
# Upper-C simultaneous native mixed veto, physical-invoice proof
The hand route retains z or the paid pair P. All case splits are on the
same actual physical invoices; tail renaming uses a goods equivalence.
-/

namespace Pro211HigherCap
open EFXFourThird EFXThirdMethod.Foundation

private def mixedHead (v : Valuation) (i : Agent) (T : Finset Good) (q : ℝ) : Prop :=
  ∀ g ∈ T, value v i (T.erase g)≤q

private theorem mixed_head_mono {v : Valuation} {i : Agent} {T : Finset Good} {a b : ℝ}
    (H : mixedHead v i T a) (e : a≤b) : mixedHead v i T b :=
  fun g hg => (H g hg).trans e

private theorem mixed_head_sum {v : Valuation} (h : NativeNumeric v) (i : Agent)
    (T : Finset Good) (q : ℝ) (le : value v i T≤q) : mixedHead v i T q :=
  fun g hg => (value_erase_le v h.nonnegative i T g hg).trans le

private theorem mixed_value_three (v : Valuation) (i : Agent) {a b c : Good}
    (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    value v i ({a,b,c}:Finset Good)=v i a+v i b+v i c := by
  have n : a∉({b,c}:Finset Good) := by simp [ab,ac]
  unfold value
  rw [Finset.sum_insert n]
  change v i a+value v i ({b,c}:Finset Good)=_
  rw [value_physical_pair v i bc,add_assoc]

private theorem mixed_head_three {v : Valuation} (i : Agent) (q : ℝ)
    {a b c : Good} (ab : a≠b) (ac : a≠c) (bc : b≠c)
    (pbc : v i b+v i c≤q) (pab : v i a+v i b≤q) (pac : v i a+v i c≤q) :
    mixedHead v i ({a,b,c}:Finset Good) q := by
  apply literal_insert_pair_heads i ({b,c}:Finset Good) a q
  · simp [bc]
  · simp [ab,ac]
  · rwa [value_physical_pair v i bc]
  · intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl|rfl
    · exact pab
    · exact pac

private theorem mixed_price_for_nonx {v : Valuation} (h : NativeNumeric v)
    (g : Good) (ne : g≠0) : v 1 g≤v 1 1 := by
  have tri : g=1 ∨ g=2 ∨ 3≤g.val := by
    have classify : ∀ g : Good, g=0 ∨ g=1 ∨ g=2 ∨ 3≤g.val := by decide
    exact (classify g).resolve_left ne
  rcases tri with rfl|rfl|tail
  · exact le_rfl
  · exact h.b_order
  · exact h.b_pure _ tail

/-- x stays bare in every return in this local simultaneous-veto proof.
Consequently a B receipt that buys y pays every actual small-bundle
head: no other bundle contains x, and its own singleton head is empty. -/
private theorem mixed_finalize {v : Valuation} (h : NativeNumeric v)
    (B C D : Finset Good) (cover : Complete (![({0}:Finset Good),B,C,D] : Agent→Finset Good))
    (bFloor : v 1 1≤value v 1 B) (cFloor : v 2 1≤value v 2 C)
    (dFloor : v 3 2≤value v 3 D)
    (large : ∀ i j : Agent, i≠j →
      2<((![({0}:Finset Good),B,C,D] : Agent→Finset Good) j).card →
      mixedHead v i ((![({0}:Finset Good),B,C,D] : Agent→Finset Good) j)
        (value v i ((![({0}:Finset Good),B,C,D] : Agent→Finset Good) i))) :
    HasCompleteEFX v := by
  let X : Agent→Finset Good := ![{0},B,C,D]
  refine ⟨X,cover,?_⟩
  intro i j g hg
  by_cases ij : i=j
  · subst j
    exact value_erase_le v h.nonnegative i (X i) g hg
  by_cases card : (X j).card≤2
  · by_cases b : i=1
    · subst i
      by_cases j0 : j=0
      · subst j
        change g∈({0}:Finset Good) at hg
        simp only [Finset.mem_singleton] at hg
        subst g
        change value v 1 (({0}:Finset Good).erase 0)≤value v 1 B
        simpa [value] using (h.nonnegative 1 1).trans bFloor
      have noX : ∀ a∈X j, a≠0 := by
        intro a join e
        subst a
        obtain ⟨k,_,unique⟩ := cover 0
        have z : (0:Good)∈X 0 := by simp [X]
        exact j0 ((unique j join).trans (unique 0 z).symm)
      have num : (X j |>.erase g).card≤1 := by
        have rel := Finset.card_erase_of_mem hg
        omega
      have num' : ((X j |>.erase g).card:ℝ)≤1 := by exact_mod_cast num
      apply LE.le.trans _ bFloor
      calc
        value v 1 ((X j).erase g) ≤ ∑ _a ∈ (X j).erase g, v 1 1 :=
          Finset.sum_le_sum fun a ha => mixed_price_for_nonx h a (noX a (Finset.mem_of_mem_erase ha))
        _ = (((X j).erase g).card:ℝ) * v 1 1 := by simp [nsmul_eq_mul]
        _ ≤ v 1 1 := by simpa using mul_le_mul_of_nonneg_right num' (h.nonnegative 1 1)
    have fr : v i (threeAnchors 0 1 2 i)≤value v i (X i) := by
      fin_cases i
      · change v 0 0≤value v 0 ({0}:Finset Good)
        simp [value]
      · exact (b rfl).elim
      · exact cFloor
      · exact dFloor
    exact (small_bundle_head_le_favorite v h.nonnegative i _ (h.favorites i) (X j) card g hg).trans fr
  exact large i j ij (lt_of_not_ge card) g hg

private def mixedP : Finset Good := {3,4}

private theorem mixed_tail_lt {a k : Good} (ha : 5≤a.val) (hk : k.val<5) :
    k≠a := by
  intro E
  subst a
  omega

private theorem mixed_Qpair_invoice {v : Valuation} (h : NativeNumeric v)
    (one : NativeOnePad v)
    (ordinary : ∀ t : Good, 5≤t.val → v 2 2+v 2 t≤v 2 1)
    (i : Agent) {T : Finset Good} (sub : T⊆upperStock) (card : T.card=3) :
    mixedHead v i T (upperFloor v i) := by
  intro g hg
  have num : (T.erase g).card=2 := by rw [Finset.card_erase_of_mem hg,card]
  obtain ⟨a,b,ab,split⟩ := Finset.card_eq_two.mp num
  have am : a∈T.erase g := by rw [split]; simp
  have bm : b∈T.erase g := by rw [split]; simp
  rw [split,value_physical_pair v i ab]
  exact upper_pair_invoice h one ordinary i a b (sub (Finset.mem_of_mem_erase am))
    (sub (Finset.mem_of_mem_erase bm)) ab

private theorem mixed_carry_native {v : Valuation} (h : NativeNumeric v)
    (one : NativeOnePad v)
    (ordinary : ∀ t : Good, 5≤t.val → v 2 2+v 2 t≤v 2 1)
    (T : Finset Good) (sub : T⊆upperStock) (tc : T.card=3)
    {p r : Good} (hp : 5≤p.val) (r1 : (1:Good)≠r)
    (cp : Complete (![({0}:Finset Good),T,{1,r},{3,4,p}] : Agent→Finset Good))
    (bPaid : v 1 3+v 1 4≤value v 1 T)
    (bY : v 1 1≤v 1 3+v 1 4)
    (p3 : v 1 p≤v 1 3) (p4 : v 1 p≤v 1 4) :
    HasCompleteEFX v := by
  let C : Finset Good := {1,r}
  let D : Finset Good := {3,4,p}
  have p_ne3 : (3:Good)≠p := mixed_tail_lt hp (by decide)
  have p_ne4 : (4:Good)≠p := mixed_tail_lt hp (by decide)
  have ne34 : (3:Good)≠4 := by decide
  have dx : v 3 3+v 3 4≤value v 3 D := by
    rw [mixed_value_three v 3 ne34 p_ne3 p_ne4]
    exact le_add_of_nonneg_right (h.nonnegative 3 p)
  have cy : v 2 1≤value v 2 C := by
    rw [value_physical_pair v 2 r1]
    exact le_add_of_nonneg_right (h.nonnegative 2 r)
  have Ainv : mixedHead v 0 D (v 0 0) :=
    mixed_head_three 0 _ ne34 p_ne3 p_ne4
      (h.shared_pure 0 (Or.inl rfl) 4 p (by decide) (by omega) p_ne4)
      (h.shared_pure 0 (Or.inl rfl) 3 4 (by decide) (by decide) ne34)
      (h.shared_pure 0 (Or.inl rfl) 3 p (by decide) (by omega) p_ne3)
  have Cinv : mixedHead v 2 D (v 2 1) :=
    mixed_head_three 2 _ ne34 p_ne3 p_ne4
      (h.c_pure 4 p (by decide) (by omega) p_ne4)
      (h.c_pure 3 4 (by decide) (by decide) ne34)
      (h.c_pure 3 p (by decide) (by omega) p_ne3)
  have Binv : mixedHead v 1 D (value v 1 T) :=
    mixed_head_three 1 _ ne34 p_ne3 p_ne4
      (by linarith only [p3,bPaid]) bPaid (by linarith only [p4,bPaid])
  refine mixed_finalize h T C D cp (bY.trans bPaid) cy (h.d_paid.le.trans dx) ?_
  intro i j ij big
  fin_cases j
  · change 2<({0}:Finset Good).card at big
    exact ((by decide : ¬ (2<({0}:Finset Good).card)) big).elim
  · intro g hg
    fin_cases i
    · have hh := mixed_Qpair_invoice h one ordinary 0 sub tc g hg
      change value v 0 (T.erase g)≤v 0 0 at hh
      change value v 0 (T.erase g)≤value v 0 ({0}:Finset Good)
      simpa [value] using hh
    · exact (ij rfl).elim
    · have hh := mixed_Qpair_invoice h one ordinary 2 sub tc g hg
      exact hh.trans cy
    · have hh := mixed_Qpair_invoice h one ordinary 3 sub tc g hg
      exact hh.trans dx
  · change 2<({1,r}:Finset Good).card at big
    simp [r1] at big
  · intro g hg
    fin_cases i
    · change value v 0 (D.erase g)≤value v 0 ({0}:Finset Good)
      simpa [value] using Ainv g hg
    · exact Binv g hg
    · exact (Cinv g hg).trans cy
    · exact (ij rfl).elim

private theorem mixed_raw_wide_cap {v : Valuation} (i : Agent) {s : Good}
    (outside : s=5∨s=6) (q : ℝ)
    (p2 : v i 7+v i 8+v i s≤q)
    (p7 : v i 2+v i 8+v i s≤q)
    (p8 : v i 2+v i 7+v i s≤q)
    (ps : v i 2+v i 7+v i 8≤q) :
    mixedHead v i ({2,7,8,s}:Finset Good) q := by
  rcases outside with rfl|rfl
  · intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl|rfl|rfl|rfl
    · have er : ({2,7,8,5}:Finset Good).erase 2={7,8,5} := by decide
      simpa [er,value,add_assoc] using p2
    · have er : ({2,7,8,5}:Finset Good).erase 7={2,8,5} := by decide
      simpa [er,value,add_assoc] using p7
    · have er : ({2,7,8,5}:Finset Good).erase 8={2,7,5} := by decide
      simpa [er,value,add_assoc] using p8
    · have er : ({2,7,8,5}:Finset Good).erase 5={2,7,8} := by decide
      simpa [er,value,add_assoc] using ps
  · intro g hg
    simp only [Finset.mem_insert,Finset.mem_singleton] at hg
    rcases hg with rfl|rfl|rfl|rfl
    · have er : ({2,7,8,6}:Finset Good).erase 2={7,8,6} := by decide
      simpa [er,value,add_assoc] using p2
    · have er : ({2,7,8,6}:Finset Good).erase 7={2,8,6} := by decide
      simpa [er,value,add_assoc] using p7
    · have er : ({2,7,8,6}:Finset Good).erase 8={2,7,6} := by decide
      simpa [er,value,add_assoc] using p8
    · have er : ({2,7,8,6}:Finset Good).erase 6={2,7,8} := by decide
      simpa [er,value,add_assoc] using ps

private theorem mixed_raw_wide_return {v : Valuation} (h : NativeNumeric v)
    (aWide : NativeZThreeCap v 0) {r s : Good}
    (slot : s=5∨s=6) (rY : (1:Good)≠r)
    (comp : Complete (![({0}:Finset Good),mixedP,{1,r},{2,7,8,s}] : Agent→Finset Good))
    (cW : mixedHead v 2 ({2,7,8,s}:Finset Good) (v 2 1+v 2 r))
    (bW : mixedHead v 1 ({2,7,8,s}:Finset Good) (v 1 3+v 1 4))
    (bY : v 1 1≤v 1 3+v 1 4) :
    HasCompleteEFX v := by
  let C : Finset Good := {1,r}
  let W : Finset Good := {2,7,8,s}
  have bsum : value v 1 mixedP=v 1 3+v 1 4 := value_physical_pair v 1 (by decide)
  have csum : value v 2 C=v 2 1+v 2 r := value_physical_pair v 2 rY
  have cy : v 2 1≤value v 2 C := by
    rw [csum]
    exact le_add_of_nonneg_right (h.nonnegative 2 r)
  have wStock : W⊆upperStock := by rcases slot with rfl|rfl <;> decide
  have wCard : W.card=4 := by rcases slot with rfl|rfl <;> decide
  have dw : v 3 2≤value v 3 W := by
    have mem : 2∈W := by simp [W]
    have hof := value_erase v 3 2 W mem
    have non : 0≤value v 3 (W.erase 2) := Finset.sum_nonneg (fun g _ => h.nonnegative 3 g)
    linarith only [hof,non]
  refine mixed_finalize h mixedP C W comp (by rwa [bsum]) cy dw ?_
  intro i j ij big
  fin_cases j
  · change 2<({0}:Finset Good).card at big
    exact ((by decide : ¬ (2<({0}:Finset Good).card)) big).elim
  · change 2<mixedP.card at big
    exact ((by decide : ¬ (2<mixedP.card)) big).elim
  · change 2<C.card at big
    simp [C,rY] at big
  · intro g hg
    fin_cases i
    · change g∈W at hg
      have cd : (W.erase g).card=3 := by rw [Finset.card_erase_of_mem hg,wCard]
      have hh := aWide (W.erase g) ((Finset.erase_subset _ _).trans wStock) cd
      change value v 0 (W.erase g)≤value v 0 ({0}:Finset Good)
      simpa [value] using hh
    · change value v 1 (W.erase g)≤value v 1 mixedP
      rw [bsum]
      exact bW g hg
    · change value v 2 (W.erase g)≤value v 2 C
      rw [csum]
      exact cW g hg
    · exact (ij rfl).elim

private theorem mixed_marked_nonraw {v : Valuation} (h : NativeNumeric v) (one : NativeOnePad v)
    (ordinary : ∀ t : Good, 5≤t.val → v 2 2+v 2 t≤v 2 1)
    (cPaid : v 2 1<value v 2 ({2,7,8}:Finset Good))
    (bT : v 1 2+v 1 7+v 1 8 < v 1 1+v 1 5)
    (bBook : v 1 3+v 1 4 ≤ v 1 1+v 1 5)
    (bPad : v 1 6≤v 1 5) :
    HasCompleteEFX v := by
  let B : Finset Good := {1,5}
  let T : Finset Good := {2,7,8}
  let D : Finset Good := {3,4,6}
  have stock : Complete (![({0}:Finset Good),B,T,D] : Agent→Finset Good) := by
    unfold B T D Complete ExistsUnique
    decide
  have bS : value v 1 B=v 1 1+v 1 5 := value_physical_pair v 1 (by decide)
  have bFloor : v 1 1≤value v 1 B := by
    rw [bS]
    exact le_add_of_nonneg_right (h.nonnegative 1 5)
  have dS : v 3 3+v 3 4≤value v 3 D := by
    simp [D,value]
    linarith only [h.nonnegative 3 6]
  have sub : T⊆upperStock := by decide
  have tc : T.card=3 := by decide
  refine mixed_finalize h B T D stock bFloor cPaid.le (h.d_paid.le.trans dS) ?_
  intro i j ij big
  fin_cases j
  · change 2<({0}:Finset Good).card at big
    exact ((by decide : ¬ (2<({0}:Finset Good).card)) big).elim
  · change 2<B.card at big
    exact ((by decide : ¬ (2<B.card)) big).elim
  · intro g hg
    fin_cases i
    · have hh := mixed_Qpair_invoice h one ordinary 0 sub tc g hg
      change value v 0 (T.erase g)≤v 0 0 at hh
      change value v 0 (T.erase g)≤value v 0 ({0}:Finset Good)
      simpa [value] using hh
    · have tS : value v 1 T=v 1 2+v 1 7+v 1 8 := by simp [T,value,add_assoc]
      have fit : value v 1 T≤value v 1 B := by rw [tS,bS]; exact bT.le
      exact (value_erase_le v h.nonnegative 1 T g hg).trans fit
    · exact (ij rfl).elim
    · exact (mixed_Qpair_invoice h one ordinary 3 sub tc g hg).trans dS
  · intro g hg
    fin_cases i
    · have ha : mixedHead v 0 D (v 0 0) :=
        mixed_head_three 0 _ (by decide) (by decide) (by decide)
          (h.shared_pure 0 (Or.inl rfl) 4 6 (by decide) (by decide) (by decide))
          (h.shared_pure 0 (Or.inl rfl) 3 4 (by decide) (by decide) (by decide))
          (h.shared_pure 0 (Or.inl rfl) 3 6 (by decide) (by decide) (by decide))
      change value v 0 (D.erase g)≤value v 0 ({0}:Finset Good)
      simpa [value] using ha g hg
    · have hb : mixedHead v 1 D (value v 1 B) := by
        rw [bS]
        apply mixed_head_three 1 _ (by decide) (by decide) (by decide)
        · linarith only [bPad,h.b_pure 4 (by decide)]
        · exact bBook
        · linarith only [bPad,h.b_pure 3 (by decide)]
      exact hb g hg
    · have hc : mixedHead v 2 D (v 2 1) :=
        mixed_head_three 2 _ (by decide) (by decide) (by decide)
          (h.c_pure 4 6 (by decide) (by decide) (by decide))
          (h.c_pure 3 4 (by decide) (by decide) (by decide))
          (h.c_pure 3 6 (by decide) (by decide) (by decide))
      exact (hc g hg).trans cPaid.le
    · exact (ij rfl).elim

private theorem mixed_marked_raw {v : Valuation} (h : NativeNumeric v) (one : NativeOnePad v)
    (ordinary : ∀ t : Good, 5≤t.val → v 2 2+v 2 t≤v 2 1)
    (aw : NativeZThreeCap v 0)
    {r s : Good}
    (slots : (s=5∧r=6)∨(s=6∧r=5))
    (sC : v 2 s≤v 2 r)
    (cSpare : v 2 2+v 2 7+v 2 8≤v 2 1+v 2 r)
    (bY : v 1 1≤v 1 3+v 1 4)
    (bMark : v 1 2+v 1 7+v 1 8<v 1 3+v 1 4)
    (s3 : v 1 s≤v 1 3) (s4 : v 1 s≤v 1 4)
    (r3 : v 1 r≤v 1 3) (r4 : v 1 r≤v 1 4) :
    HasCompleteEFX v := by
  have sl : s=5∨s=6 := slots.elim (fun x => Or.inl x.1) (fun x => Or.inr x.1)
  have r1 : (1:Good)≠r := by rcases slots with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have st : 5≤s.val := by rcases sl with rfl|rfl <;> decide
  have rt : 5≤r.val := by rcases slots with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have Tsub (m : Good) (mth : m=7∨m=8) : ({2,m,s}:Finset Good)⊆upperStock := by
    rcases mth with rfl|rfl <;> rcases sl with rfl|rfl <;> decide
  have Tc (m : Good) (mth : m=7∨m=8) : ({2,m,s}:Finset Good).card=3 := by
    rcases mth with rfl|rfl <;> rcases sl with rfl|rfl <;> decide
  have sum7 : value v 1 ({2,7,s}:Finset Good)=v 1 2+v 1 7+v 1 s := by
    rcases sl with rfl|rfl <;> simp [value,add_assoc]
  have sum8 : value v 1 ({2,8,s}:Finset Good)=v 1 2+v 1 8+v 1 s := by
    rcases sl with rfl|rfl <;> simp [value,add_assoc]
  have sumPure : value v 1 ({7,8,s}:Finset Good)=v 1 7+v 1 8+v 1 s := by
    rcases sl with rfl|rfl <;> simp [value,add_assoc]
  have cW : mixedHead v 2 ({2,7,8,s}:Finset Good) (v 2 1+v 2 r) := by
    apply mixed_raw_wide_cap 2 sl
    · linarith only [h.c_pure 7 8 (by decide) (by decide) (by decide),sC]
    · linarith only [ordinary 8 (by decide),sC]
    · linarith only [ordinary 7 (by decide),sC]
    · exact cSpare
  have compQ : Complete (![({0}:Finset Good),mixedP,{1,r},{2,7,8,s}] : Agent→Finset Good) := by
    rcases slots with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold Complete ExistsUnique <;> decide
  have comp7 : Complete (![({0}:Finset Good),{2,7,s},{1,r},{3,4,8}] : Agent→Finset Good) := by
    rcases slots with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold Complete ExistsUnique <;> decide
  have comp8 : Complete (![({0}:Finset Good),{2,8,s},{1,r},{3,4,7}] : Agent→Finset Good) := by
    rcases slots with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold Complete ExistsUnique <;> decide
  have compP : Complete (![({0}:Finset Good),{7,8,s},{1,2},{3,4,r}] : Agent→Finset Good) := by
    rcases slots with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold Complete ExistsUnique <;> decide
  by_cases rawHead : v 1 7+v 1 8+v 1 s≤v 1 3+v 1 4
  · by_cases sHead : v 1 2+v 1 8+v 1 s≤v 1 3+v 1 4
    · by_cases tHead : v 1 2+v 1 7+v 1 s≤v 1 3+v 1 4
      · exact mixed_raw_wide_return h aw sl r1 compQ cW
          (mixed_raw_wide_cap 1 sl _ rawHead sHead tHead bMark.le) bY
      · have smaller : v 1 8≤v 1 s := by
          linarith only [bMark,lt_of_not_ge tHead]
        exact mixed_carry_native h one ordinary _ (Tsub 7 (Or.inl rfl)) (Tc 7 (Or.inl rfl))
          (by decide) r1 comp7 (by rw [sum7]; exact (lt_of_not_ge tHead).le) bY
          (smaller.trans s3) (smaller.trans s4)
    · have smaller : v 1 7≤v 1 s := by
        linarith only [bMark,lt_of_not_ge sHead]
      exact mixed_carry_native h one ordinary _ (Tsub 8 (Or.inr rfl)) (Tc 8 (Or.inr rfl))
        (by decide) r1 comp8 (by rw [sum8]; exact (lt_of_not_ge sHead).le) bY
        (smaller.trans s3) (smaller.trans s4)
  · have sub : ({7,8,s}:Finset Good)⊆upperStock := by rcases sl with rfl|rfl <;> decide
    have card : ({7,8,s}:Finset Good).card=3 := by rcases sl with rfl|rfl <;> decide
    exact mixed_carry_native h one ordinary _ sub card rt (by decide) compP
      (by rw [sumPure]; exact (lt_of_not_ge rawHead).le) bY r3 r4

private theorem mixed_marked_six {v : Valuation} (h : NativeNumeric v) (one : NativeOnePad v)
    (ordinary : ∀ t : Good, 5≤t.val → v 2 2+v 2 t≤v 2 1)
    (spare : NativeCSpare v) (aWide : NativeZThreeCap v 0)
    (cPaid : v 2 1<value v 2 ({2,7,8}:Finset Good))
    (bFail : max (value v 1 ({2,7,8}:Finset Good)) (v 1 1+v 1 6) <
      max (v 1 3+v 1 4) (max (v 1 3+v 1 5) (v 1 4+v 1 5))) :
    HasCompleteEFX v := by
  have bForm : value v 1 ({2,7,8}:Finset Good)=v 1 2+v 1 7+v 1 8 :=
    mixed_value_three v 1 (by decide) (by decide) (by decide)
  rw [bForm] at bFail
  by_cases raw : max (v 1 3+v 1 5) (v 1 4+v 1 5)≤v 1 3+v 1 4
  · have k3 := (le_max_right (v 1 3+v 1 5) (v 1 4+v 1 5)).trans raw
    have k4 := (le_max_left (v 1 3+v 1 5) (v 1 4+v 1 5)).trans raw
    rw [max_eq_left raw] at bFail
    have bT := (le_max_left (v 1 2+v 1 7+v 1 8) (v 1 1+v 1 6)).trans_lt bFail
    have bY := (le_max_right (v 1 2+v 1 7+v 1 8) (v 1 1+v 1 6)).trans_lt bFail
    have b3 := h.b_pure 3 (by decide)
    have b4 := h.b_pure 4 (by decide)
    have floor : v 1 1≤v 1 3+v 1 4 := by linarith only [bY,h.nonnegative 1 6]
    have cSpare := spare 7 8 5 6
      (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    by_cases swap : v 2 5≤v 2 6
    · rw [max_eq_right swap] at cSpare
      exact mixed_marked_raw h one ordinary aWide
        (s := 5) (r := 6) (Or.inl ⟨rfl,rfl⟩) swap (by linarith only [cSpare]) floor bT
        (by linarith only [k3]) (by linarith only [k4])
        (by linarith only [bY,b4]) (by linarith only [bY,b3])
    · have stay : v 2 6≤v 2 5 := (lt_of_not_ge swap).le
      rw [max_eq_left stay] at cSpare
      exact mixed_marked_raw h one ordinary aWide
        (s := 6) (r := 5) (Or.inr ⟨rfl,rfl⟩) stay (by linarith only [cSpare]) floor bT
        (by linarith only [bY,b4]) (by linarith only [bY,b3])
        (by linarith only [k3]) (by linarith only [k4])
  · have high : v 1 3+v 1 4≤max (v 1 3+v 1 5) (v 1 4+v 1 5) :=
      (lt_of_not_ge raw).le
    rw [max_eq_right high] at bFail
    have upper : max (v 1 3+v 1 5) (v 1 4+v 1 5)≤v 1 1+v 1 5 := by
      apply max_le <;> linarith only [h.b_pure 3 (by decide),h.b_pure 4 (by decide)]
    have combined := bFail.trans_le upper
    have bT := (le_max_left (v 1 2+v 1 7+v 1 8) (v 1 1+v 1 6)).trans_lt combined
    have bY := (le_max_right (v 1 2+v 1 7+v 1 8) (v 1 1+v 1 6)).trans_lt combined
    exact mixed_marked_nonraw h one ordinary cPaid bT (high.trans upper)
      (by linarith only [bY])

private theorem mixed_relabel_mark (t : Good) (ht : t∈({6,7,8}:Finset Good)) :
    ∃ e : Equiv.Perm Good, (∀ a : Good, a.val<5→e a=a) ∧ e 5=5 ∧ e 6=t ∧
      ({2,7,8}:Finset Good).image e=({2,6,7,8}:Finset Good).erase t := by
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact ⟨Equiv.refl Good,by decide,by decide,by decide,by decide⟩
  · exact ⟨Equiv.swap (6:Good) 7,by decide,by decide,by decide,by decide⟩
  · exact ⟨Equiv.swap (6:Good) 8,by decide,by decide,by decide,by decide⟩

theorem native_upper_mixed_veto
    {v : Valuation} (h : NativeNumeric v) (one : NativeOnePad v)
    (cOrd : ∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1)
    (spare : NativeCSpare v) (aWide : NativeZThreeCap v 0)
    (t : Good) (ht : t ∈ ({6,7,8} : Finset Good))
    (cPaid : v 2 1 < value v 2 (({2,6,7,8} : Finset Good).erase t))
    (bFail : max (value v 1 (({2,6,7,8} : Finset Good).erase t)) (v 1 1 + v 1 t) <
      max (v 1 3 + v 1 4) (max (v 1 3 + v 1 5) (v 1 4 + v 1 5))) :
    HasCompleteEFX v := by
  obtain ⟨e,fix,e5,e6,es⟩ := mixed_relabel_mark t ht
  have e1 := fix 1 (by decide)
  have e3 := fix 3 (by decide)
  have e4 := fix 4 (by decide)
  rw [← es,native_value_image] at cPaid bFail
  apply unpermute_goods_complete_efx e
  apply mixed_marked_six (h.permute e fix) (one.permute e fix)
    (native_ordinary_permute cOrd e fix) (spare.permute e fix) (aWide.permute e fix)
  · simpa only [e1] using cPaid
  · simpa only [e1,e3,e4,e5,e6] using bFail

/-- Supply the actual mixed-veto theorem to the common native scalar router. -/
theorem one_pad_padded_scalar_complete
    {v : Valuation} (h : NativeNumeric v) (one : NativeOnePad v)
    (cOrd : ∀ t : Good, 5 ≤ t.val → v 2 2 + v 2 t ≤ v 2 1)
    (spare : NativeCSpare v) (aWide : NativeZThreeCap v 0)
    (scalar : ScalarIsEFX v 3 ({3,4,5} : Finset Good) ({2,6,7,8} : Finset Good)) :
    HasCompleteEFX v := by
  apply native_padded_scalar_route h cOrd scalar
  intro t ht _aGuard _minimum paid failed _dLow
  exact native_upper_mixed_veto h one cOrd spare aWide t ht paid failed

end Pro211HigherCap
